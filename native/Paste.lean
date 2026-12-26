import LayoutProof

/-!
Snippet conversion and column re-alignment for `.nfjt` editors and CLI workflows.
`reindentTabs` shifts existing leading tab columns in `.nfjt` snippets so the
leftmost non-blank line lands at `col`, preserving post-tab spaces and comments.
`pasteTabs` accepts either ordinary `.nfj` or `.nfjt` input and emits free-layout
`.nfjt` aligned for target stratification column `col` with no tabs-only rows.
-/
namespace Native.Layout
open Bridge

private def splitLines (src : String) : List String :=
  ((src.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"

private structure RawLine where
  blank : Bool
  spaces : String
  chunks : List (String × String)
  comment : Option String

private def takeString : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\\' :: c :: cs, acc => takeString cs (c :: '\\' :: acc)
  | '"' :: cs, acc => (('"' :: acc).reverse, cs)
  | c :: cs, acc => takeString cs (c :: acc)

private def takeNumber : List Char → Bool → List Char → List Char × List Char
  | [], _, acc => (acc.reverse, [])
  | c :: cs, afterExp, acc =>
    if c.isDigit then
      takeNumber cs false (c :: acc)
    else if c == '.' && (cs.head?.map Char.isDigit |>.getD false) then
      takeNumber cs false (c :: acc)
    else if c == 'e' || c == 'E' then
      takeNumber cs true (c :: acc)
    else if afterExp && (c == '+' || c == '-') then
      takeNumber cs false (c :: acc)
    else
      (acc.reverse, c :: cs)

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private def scanChunks (fuel : Nat) (cs : List Char)
    (acc : List (String × String)) : List (String × String) × Option String :=
  match fuel with
  | 0 => (acc.reverse, none)
  | fuel + 1 =>
    let sp := cs.takeWhile (fun c => c == ' ' || c == '\t')
    let prefixSpaces := String.mk (sp.map (fun _ => ' '))
    let rest := cs.drop sp.length
    match rest with
    | [] => (acc.reverse, none)
    | '-' :: '-' :: more =>
      (acc.reverse, some (prefixSpaces ++ "--" ++ String.mk more))
    | '"' :: more =>
      let (lit, tail) := takeString more ['"']
      let tok := String.mk lit
      scanChunks fuel tail ((tok, prefixSpaces ++ tok) :: acc)
    | '=' :: '=' :: more =>
      scanChunks fuel more (("==", prefixSpaces ++ "==") :: acc)
    | '!' :: '=' :: more =>
      scanChunks fuel more (("!=", prefixSpaces ++ "!=") :: acc)
    | c :: more =>
      if "{}()<>[]:,;=+-*/.".contains c then
        let tok := String.mk [c]
        scanChunks fuel more ((tok, prefixSpaces ++ tok) :: acc)
      else if c.isDigit then
        let (numCs, tail) := takeNumber more false [c]
        let tok := String.mk numCs
        scanChunks fuel tail ((tok, prefixSpaces ++ tok) :: acc)
      else if isIdentChar c then
        let word := more.takeWhile isIdentChar
        let tail := more.drop word.length
        let tok := String.mk (c :: word)
        scanChunks fuel tail ((tok, prefixSpaces ++ tok) :: acc)
      else
        let tok := String.mk [c]
        scanChunks fuel more ((tok, prefixSpaces ++ tok) :: acc)

private def parseRawLine (line : String) : RawLine :=
  let cs := line.toList
  let lead := cs.takeWhile (fun c => c == ' ' || c == '\t')
  let rest := cs.drop lead.length
  if rest.isEmpty then
    ⟨true, "", [], none⟩
  else
    let spaces := String.join (lead.map (fun c => if c == '\t' then "  " else " "))
    let (chunks, comment) := scanChunks (rest.length + 1) rest []
    ⟨false, spaces, chunks, comment⟩

private def isPatternStart (tok : String) : Bool :=
  tok == "[" || Text.binderToken tok

private def startsLetConstruct : List String → Bool
  | "[" :: _ => true
  | x :: "=" :: _ => Text.binderToken x
  | _ => false

private def startsForConstruct : List String → Bool
  | t :: _ => isPatternStart t
  | [] => false

private def startsIfConstruct : List String → Bool
  | t :: _ => Text.exprStart t
  | [] => false

private structure PendingLine where
  tabCol : Nat
  spaces : String
  text : String
  comment : Option String
  localFrames : Nat

private def renderPending (p : PendingLine) : String :=
  let tabs := String.mk (List.replicate p.tabCol '\t')
  let body := tabs ++ p.spaces ++ p.text
  match p.comment with
  | none => body
  | some c => body ++ (if c.startsWith " " then c else " " ++ c)

private structure ConvertState where
  baseCol : Int
  stack : List (String × Int × Int) := []
  lets : Nat := 0
  slotStartsLet : Bool := false
  slotEmpty : Bool := true
  inForHeader : Bool := false
  justClosedLet : Bool := false
  lastTok : Option String := none
  pending : Option PendingLine := none
  outRev : List String := []

private def ConvertState.curCol (st : ConvertState) : Int :=
  match st.stack with
  | (_, _, ins) :: _ => ins
  | [] => st.baseCol

private def ConvertState.hasAngle (st : ConvertState) : Bool :=
  st.stack.any (fun (cl, _, _) => cl == ">")

private def ConvertState.flush (st : ConvertState) : ConvertState :=
  match st.pending with
  | none => st
  | some p => { st with pending := none, outRev := renderPending p :: st.outRev }

private def canBreak (st : ConvertState) (nextTok : Option String) : Bool :=
  if st.hasAngle || st.inForHeader || st.curCol < 0 then
    false
  else
    let afterOpenerOrSep := match st.lastTok with
      | some t => ["(", "[", "{", ",", ":", ";", "="].contains t
      | none => true
    let afterLetKw := st.lastTok == some "let" && st.slotStartsLet &&
      match nextTok with | some nt => isPatternStart nt | none => false
    let afterInKw := st.lastTok == some "in" && st.justClosedLet
    let beforeInKw := nextTok == some "in" && st.lets > 0
    let beforeCloser := match nextTok with
      | some nt => [")", "]", "}"].contains nt
      | none => false
    afterOpenerOrSep || afterLetKw || afterInKw || beforeInKw || beforeCloser

private def mergeComments : Option String → Option String → Option String
  | none, c => c
  | c, none => c
  | some a, some b => some (a ++ " " ++ b.trimLeft)

private def pushToken (st : ConvertState) (lineSpaces : String)
    (tok rawChunk : String) (lookahead : List String) : ConvertState :=
  let isCloser := [")", "]", "}", ">"].contains tok
  -- Split before trailing tokens if an earlier closer popped to a different column.
  let st := match st.pending with
    | none => st
    | some p =>
      let topSemi := tok == ";" && st.stack.isEmpty && st.lets == 0
      if !st.hasAngle && !st.inForHeader && !isCloser && !topSemi &&
          p.localFrames == 0 && st.curCol != (p.tabCol : Int) && st.curCol >= 0 then
        st.flush
      else
        st
  let (st, localFrames) := match st.pending with
    | none =>
      let tCol : Nat :=
        if isCloser then
          match st.stack with
          | (_, startCol, _) :: _ => Int.toNat (max 0 startCol)
          | [] => Int.toNat (max 0 st.baseCol)
        else
          Int.toNat (max 0 st.curCol)
      let p : PendingLine := ⟨tCol, lineSpaces, tok, none, 0⟩
      ({ st with pending := some p }, 0)
    | some p =>
      let p' := { p with text := p.text ++ rawChunk }
      ({ st with pending := some p' }, p.localFrames)
  -- Update contextual let/for/if/delimiter state.
  let isLetHere := st.slotEmpty && tok == "let" && startsLetConstruct lookahead
  let isForHere := st.slotEmpty && tok == "for" && startsForConstruct lookahead
  let isIfHere := (st.slotEmpty || st.lastTok == some "else") &&
    tok == "if" && startsIfConstruct lookahead
  let isElseHere := st.lastTok == some ")" && tok == "else"
  let inFor :=
    if isForHere || isIfHere || isElseHere then true
    else if tok == "(" && st.inForHeader then false
    else st.inForHeader
  let closingLet := tok == "in" && st.lets > 0
  let lets' :=
    if tok == "=" && st.slotStartsLet then st.lets + 1
    else if closingLet then st.lets - 1
    else st.lets
  let isSep := [",", ":", ";", "="].contains tok || closingLet
  let isOpener := ["(", "[", "{", "<"].contains tok
  let (stack', localFrames') :=
    if isOpener then
      let c := st.curCol
      let ins := if tok == "{" then c + 1 else if tok == "<" then c - 1 else c
      let cl := if tok == "(" then ")" else if tok == "[" then "]" else if tok == "{" then "}" else ">"
      ((cl, c, ins) :: st.stack, localFrames + 1)
    else if isCloser then
      match st.stack with
      | (cl, _, _) :: rest =>
        if cl == tok then (rest, localFrames - 1) else (st.stack, localFrames)
      | [] => ([], localFrames)
    else
      (st.stack, localFrames)
  let pending' := st.pending.map (fun p => { p with localFrames := localFrames' })
  let slotEmpty' := isOpener || isSep
  let slotStartsLet' :=
    if isLetHere then true
    else if isOpener || isSep then false
    else st.slotStartsLet
  { st with
    stack := stack'
    lets := lets'
    slotStartsLet := slotStartsLet'
    slotEmpty := slotEmpty'
    inForHeader := inFor
    justClosedLet := closingLet
    lastTok := some tok
    pending := pending' }

private def feedChunks (st : ConvertState) (spaces : String) :
    List (String × String) → List String → ConvertState
  | [], _ => st
  | (tok, raw) :: more, lookahead =>
    let tailToks := lookahead.drop 1
    let st' := pushToken st spaces tok raw tailToks
    feedChunks st' spaces more tailToks

/-- Convert ordinary `.nfj` source (or a partial `.nfj` snippet) to free-layout
    `.nfjt` rooted at stratification column `col`, preserving post-tab spaces
    and comments without emitting whitespace-only priming rows. -/
def nfjToTabs (col : Nat) (src : String) : Except String String := do
  let norm := (src.replace "\r\n" "\n").replace "\r" "\n"
  discard <| Text.lex norm
  let rawLines := (norm.splitOn "\n").map parseRawLine
  -- Collect all remaining code tokens for exact contextual `let` / `for` lookahead.
  let mut remainingToks : List String :=
    rawLines.foldr (fun r acc => r.chunks.map Prod.fst ++ acc) []
  let mut st : ConvertState := { baseCol := (col : Int) }
  for r in rawLines do
    if r.blank then
      if st.pending.isNone then
        st := { st with outRev := "" :: st.outRev }
      else if canBreak st none then
        st := st.flush
        st := { st with outRev := "" :: st.outRev }
    else if r.chunks.isEmpty then
      -- Comment-only line.
      let cText := r.comment.getD ""
      let cCol := Int.toNat (max 0 st.curCol)
      let cLine := String.mk (List.replicate cCol '\t') ++ r.spaces ++ cText.trimLeft
      if st.pending.isNone then
        st := { st with outRev := cLine :: st.outRev }
      else if canBreak st none then
        st := st.flush
        st := { st with outRev := cLine :: st.outRev }
      else
        -- Keep the comment on the line preceding the joined continuation.
        st := { st with outRev := cLine :: st.outRev }
    else
      let firstTok := r.chunks.head?.map Prod.fst
      if st.pending.isSome && canBreak st firstTok then
        st := st.flush
      let joining := st.pending.isSome
      let chunks := match r.chunks with
        | (t, _) :: rest =>
          if joining then (t, " " ++ t) :: rest else (t, t) :: rest
        | [] => []
      st := feedChunks st r.spaces chunks remainingToks
      remainingToks := remainingToks.drop r.chunks.length
      if let some c := r.comment then
        st := { st with pending := st.pending.map (fun p =>
          { p with comment := mergeComments p.comment (some c) }) }
  st := st.flush
  let out := String.intercalate "\n" st.outRev.reverse
  -- Self-verify full programs against the authoritative `.nfjt` reader.
  if let .ok (ds, e) := Text.parse norm then
    match readProgram out with
    | .error msg => throw s!"converted layout did not parse: {msg}"
    | .ok (_, ds', e') =>
      if accepts noNames ds e && !accepts noNames ds' e' then
        throw "converted layout did not preserve stratification scope"
  return out

private def minNonBlankTabs (rows : List String) : Option Nat :=
  rows.foldl (fun acc row =>
    let raw := row.toList
    let t := (raw.takeWhile (· == '\t')).length
    let rest := raw.drop t
    if rest.all Char.isWhitespace then acc
    else match acc with
      | none => some t
      | some m => some (min m t)) none

private def applyTabShift (delta : Int) (rows : List String) : String :=
  String.intercalate "\n" <| rows.map fun row =>
    let raw := row.toList
    let t := (raw.takeWhile (· == '\t')).length
    let rest := raw.drop t
    if rest.all Char.isWhitespace then ""
    else
      let n := Int.toNat (max 0 ((t : Int) + delta))
      String.mk (List.replicate n '\t' ++ rest)

private def inferPieceRoot (ps : List Part) : Option Int :=
  match ps with
  | [] => none
  | first :: _ =>
    if first.head == "let" || first.head == "for" || first.head == "if" then
      some first.col
    else
      match solve (collect ps [] 0 false) with
      | .ok ls => (parse ls).map Prod.fst
      | .error _ => none

private def firstValueSegment (ps : List Part) : List Part :=
  let rec go (rev : List Part) : List Part → List Part
    | [] => rev.reverse
    | p :: more =>
      let t := p.head
      if [",", ":", ";", "="].contains t then
        let seg := rev.reverse
        match seg with
        | [k] =>
          if t == ":" && k.head.startsWith "\"" then go [] more else seg
        | _ => if seg.isEmpty then go [] more else seg
      else
        go (p :: rev) more
  go [] ps

private def inferFreeRoot (ps : List Part) (minTabs : Nat) : Int :=
  match solve (groups ps) with
  | .error _ => (minTabs : Int)
  | .ok pieces =>
    if isDefinition pieces then
      (minTabs : Int)
    else if pieces.any (fun p => [",", ":", ";", "="].contains p.head) then
      (inferPieceRoot (firstValueSegment pieces)).getD (minTabs : Int)
    else
      (inferPieceRoot pieces).getD (minTabs : Int)

/-- Shift leading tabs on `.nfjt` rows so the minimum non-blank tab column becomes
    `col`, preserving post-tab spaces. Converts `--to-tabs` aligned input to
    free-layout `.nfjt` at `col` so shifted output never fails `TabRows` margin guards. -/
def reindentTabs (col : Nat) (src : String) : Except String String := do
  if src.contains '\t' then
    if let some plain := TabRows.read src then
      return ← nfjToTabs col plain
  discard <| lines src
  let rows := splitLines src
  let base := (minNonBlankTabs rows).getD col
  let delta : Int := (col : Int) - (base : Int)
  return applyTabShift delta rows

/-- Convert or shift either an ordinary `.nfj` snippet or a `.nfjt` snippet to
    target stratification column `col`, preserving post-tab spaces and comments. -/
def pasteTabs (col : Nat) (src : String) : Except String String := do
  if src.contains '\t' then
    if let some plain := TabRows.read src then
      return ← nfjToTabs col plain
  match lines src with
  | .error _ =>
    -- Contains ordinary `.nfj` mid-line or post-space tabs.
    nfjToTabs col src
  | .ok ps =>
    let rows := splitLines src
    let hasLeadTabs := (minNonBlankTabs rows).any (· > 0)
    let hasLambda := ps.any (·.head == "λ")
    let groupsOk := (solve (groups ps)).isOk
    let readOk := (readProgram src).isOk
    let nfjParses := (Text.parse src).isOk
    let isTabSnippet :=
      hasLambda ||
      (hasLeadTabs && (groupsOk || !nfjParses)) ||
      (!hasLeadTabs && !nfjParses && readOk)
    if isTabSnippet then
      let minTabs := (minNonBlankTabs rows).getD col
      let rootCol := inferFreeRoot ps minTabs
      let delta := max ((col : Int) - rootCol) (-(minTabs : Int))
      return applyTabShift delta rows
    else
      nfjToTabs col src

end Native.Layout
