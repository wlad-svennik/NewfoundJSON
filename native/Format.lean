import Flatten

/-!
Stratified formatter for ordinary `.nfj` source.
- Signed depth counts open braces minus open angle brackets. Parentheses
  and square brackets leave it unchanged. A line starts at four spaces per
  positive depth. Depths at or below zero print at the left margin.
- Compact single-line groups (`<= 72` chars and free of `;`, contextual `for`/`if`, and
  `--` comments) stay inline.
- Preserves all `--` comments and raw JSON string/number spellings verbatim.
-/
namespace Native.Format
open Native

private inductive RawItem where
  | tok (s : String)
  | comment (text : String) (inline : Bool)
  | blank
  deriving BEq, Repr

private inductive Node where
  | atom (s : String)
  | group (openTok closeTok : String) (children : List Node)
  | comment (text : String) (inline : Bool)
  | blank
  deriving Repr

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

private def scanLineTokens (fuel : Nat) (cs : List Char) (seenCode addSemi : Bool)
    (acc : List RawItem) : List RawItem :=
  match fuel with
  | 0 => if addSemi && seenCode then .tok ";" :: acc else acc
  | fuel + 1 =>
    let rest := cs.dropWhile Char.isWhitespace
    match rest with
    | [] => if addSemi && seenCode then .tok ";" :: acc else acc
    | '-' :: '-' :: more =>
      let acc' := if addSemi && seenCode then .tok ";" :: acc else acc
      .comment ("--" ++ String.mk more) seenCode :: acc'
    | '"' :: more =>
      let (lit, tail) := takeString more ['"']
      scanLineTokens fuel tail true addSemi (.tok (String.mk lit) :: acc)
    | '=' :: '=' :: more =>
      scanLineTokens fuel more true addSemi (.tok "==" :: acc)
    | '!' :: '=' :: more =>
      scanLineTokens fuel more true addSemi (.tok "!=" :: acc)
    | c :: more =>
      if "{}()<>[]:,;=+-*/".contains c then
        scanLineTokens fuel more true addSemi (.tok (String.mk [c]) :: acc)
      else if c.isDigit then
        let (numCs, tail) := takeNumber more false [c]
        scanLineTokens fuel tail true addSemi (.tok (String.mk numCs) :: acc)
      else if isIdentChar c then
        let word := more.takeWhile isIdentChar
        let tail := more.drop word.length
        scanLineTokens fuel tail true addSemi (.tok (String.mk (c :: word)) :: acc)
      else
        scanLineTokens fuel more true addSemi (.tok (String.mk [c]) :: acc)

private def scanRawItems (norm : String) (semiLines : List Nat) : List RawItem :=
  let rows := norm.splitOn "\n"
  let (_, rev) := rows.foldl (fun (idx, acc) line =>
    let cs := line.toList.dropWhile Char.isWhitespace
    let addSemi := semiLines.contains idx
    let acc' :=
      if cs.isEmpty then
        match acc with
        | [] | .blank :: _ => acc
        | _ => .blank :: acc
      else
        scanLineTokens (cs.length + 1) cs false addSemi acc
    (idx + 1, acc')) (0, [])
  let trimmedRev := match rev with
    | .blank :: rest => rest
    | other => other
  trimmedRev.reverse

private def matchingClose : String → String
  | "{" => "}"
  | "[" => "]"
  | "(" => ")"
  | "<" => ">"
  | _ => ""

private def buildTree (items : List RawItem) : List Node :=
  let rec go : List RawItem → List (String × String × List Node) → List Node → List Node
    | [], [], curRev => curRev.reverse
    | [], (op, cl, parentRev) :: stk, curRev =>
      go [] stk (.group op cl curRev.reverse :: parentRev)
    | item :: rest, stk, curRev =>
      match item with
      | .comment text inline => go rest stk (.comment text inline :: curRev)
      | .blank => go rest stk (.blank :: curRev)
      | .tok t =>
        if ["{", "[", "(", "<"].contains t then
          go rest ((t, matchingClose t, curRev) :: stk) []
        else if ["}", "]", ")", ">"].contains t then
          match stk with
          | (op, cl, parentRev) :: more =>
            if cl == t then
              go rest more (.group op cl curRev.reverse :: parentRev)
            else
              go rest stk (.atom t :: curRev)
          | [] => go rest [] (.atom t :: curRev)
        else
          go rest stk (.atom t :: curRev)
  go items [] []

private def isUnaryMinus (prev : Option String) : Bool :=
  match prev with
  | none => true
  | some p =>
    ["{", "(", "[", "<", ">", ",", ":", ";", "=", "+", "-", "*", "/", "==", "!=", "in"].contains p

private def needsSpace (prev : String) (prevUnary : Bool) (curr : String)
    (next : Option String) : Bool :=
  if prev == "-" && curr.startsWith "-" then true
  else if prev == ":" && curr == "=" then false
  else if prevUnary then false
  else if ["{", "(", "[", "<"].contains prev then false
  else if ["}", ")", "]", ">", ",", ";"].contains curr then false
  else if curr == ":" then next == some "="
  else true

private def isPatternStart (t : String) : Bool :=
  t == "[" || Text.binderToken t

private def isSlotStart (prev : Option String) : Bool :=
  match prev with
  | none => true
  | some p => ["{", "(", "[", "<", ",", ":", ";", "=", "in"].contains p

private def hasDisallowedInlineTokens : Option String → List String → Bool
  | _, [] => false
  | prev, t :: rest =>
    if t == ";" then true
    else if t == "for" && isSlotStart prev &&
        (match rest.head? with | some n => isPatternStart n | none => false) then
      true
    else if t == "if" && (isSlotStart prev || prev == some "else") &&
        (match rest.head? with | some n => Text.exprStart n | none => false) then
      true
    else
      hasDisallowedInlineTokens (some t) rest

private partial def collectFlatTokens : Node → Option (List String)
  | .atom s => some [s]
  | .comment _ _ => none
  | .blank => some []
  | .group op cl children => do
    let inner ← collectFlatTokensList children
    some (op :: (inner ++ [cl]))
where
  collectFlatTokensList : List Node → Option (List String)
    | [] => some []
    | n :: ns => do
      let a ← collectFlatTokens n
      let b ← collectFlatTokensList ns
      some (a ++ b)

private def joinTokensInline (ts : List String) : String :=
  let rec loop : Option String → Bool → List String → List String → String
    | _, _, [], acc => String.join acc.reverse
    | prev, prevU, t :: rest, acc =>
      let u := t == "-" && isUnaryMinus prev
      let piece := match prev with
        | none => t
        | some p => if needsSpace p prevU t rest.head? then " " ++ t else t
      loop (some t) u rest (piece :: acc)
  loop none false ts []

private def inlineNodes (ns : List Node) (maxLen : Nat := 72) : Option String := do
  let ts ← collectFlatTokens.collectFlatTokensList ns
  if hasDisallowedInlineTokens none ts then none
  else
    let s := joinTokensInline ts
    if s.length ≤ maxLen then some s else none

private def isTrivia : Node → Bool
  | .comment _ _ | .blank => true
  | _ => false

private def firstCodeNode (ns : List Node) : Option Node :=
  ns.find? (fun n => !isTrivia n)

private def codeNodes (ns : List Node) : List Node :=
  ns.filter (fun n => !isTrivia n)

private structure Segment where
  nodes : List Node
  hasSep : Bool

private partial def splitSegments (sep : String) (ns : List Node) : List Segment :=
  let rec loop (rem : List Node) (curRev : List Node) (accRev : List Segment) : List Segment :=
    match rem with
    | [] =>
      if curRev.isEmpty then accRev.reverse
      else (⟨curRev.reverse, false⟩ :: accRev).reverse
    | n :: rest =>
      match n with
      | .atom t =>
        if t == sep then
          match rest with
          | .comment c true :: more =>
            loop more [] (⟨(Node.comment c true :: curRev).reverse, true⟩ :: accRev)
          | _ =>
            loop rest [] (⟨curRev.reverse, true⟩ :: accRev)
        else
          loop rest (n :: curRev) accRev
      | _ =>
        loop rest (n :: curRev) accRev
  loop ns [] []

private def splitTopColon (ns : List Node) : Option (List Node × List Node) :=
  let rec loop (rem : List Node) (beforeRev : List Node) : Option (List Node × List Node) :=
    match rem with
    | [] => none
    | .atom ":" :: rest =>
      match firstCodeNode rest with
      | some (.atom "=") => loop rest (.atom ":" :: beforeRev)
      | _ => some (beforeRev.reverse, rest)
    | n :: rest => loop rest (n :: beforeRev)
  loop ns []

private def stripTrailingTrivia (ns : List Node) : List Node × List Node :=
  let rev := ns.reverse
  let trivRev := rev.takeWhile isTrivia
  let core := (rev.drop trivRev.length).reverse
  (core, trivRev.reverse)

private structure Emitter where
  linesRev : List String := []
  curIndent : String := ""
  curText : String := ""
  prevTok : Option String := none
  prevUnary : Bool := false

private def indentStr (depth : Int) : String :=
  String.mk (List.replicate (4 * depth.toNat) ' ')

private def Emitter.hasCur (em : Emitter) : Bool :=
  !em.curText.isEmpty

private def Emitter.flushLine (em : Emitter) : Emitter :=
  if em.curText.isEmpty then em
  else
    { linesRev := (em.curIndent ++ em.curText) :: em.linesRev
      curIndent := ""
      curText := ""
      prevTok := none
      prevUnary := false }

private def Emitter.emitBlank (em : Emitter) : Emitter :=
  let em := em.flushLine
  match em.linesRev with
  | [] | "" :: _ => em
  | _ => { em with linesRev := "" :: em.linesRev }

private def Emitter.emitComment (em : Emitter) (depth : Int) (text : String)
    (inline : Bool) : Emitter :=
  if inline && em.hasCur then
    let line := em.curIndent ++ em.curText ++ " " ++ text
    { linesRev := line :: em.linesRev
      curIndent := ""
      curText := ""
      prevTok := none
      prevUnary := false }
  else
    let em := em.flushLine
    { em with linesRev := (indentStr depth ++ text) :: em.linesRev }

private def Emitter.pushRawToken (em : Emitter) (depth : Int) (tok : String)
    (nextTok : Option String) : Emitter :=
  let u := tok == "-" && isUnaryMinus em.prevTok
  if !em.hasCur then
    { em with
      curIndent := indentStr depth
      curText := tok
      prevTok := some tok
      prevUnary := u }
  else
    let sep := if needsSpace (em.prevTok.getD "") em.prevUnary tok nextTok then " " else ""
    { em with
      curText := em.curText ++ sep ++ tok
      prevTok := some tok
      prevUnary := u }

private def Emitter.pushInlineGroup (em : Emitter) (depth : Int) (openTok closeTok rendered : String) : Emitter :=
  if !em.hasCur then
    { em with
      curIndent := indentStr depth
      curText := rendered
      prevTok := some closeTok
      prevUnary := false }
  else
    let sep := if needsSpace (em.prevTok.getD "") em.prevUnary openTok none then " " else ""
    { em with
      curText := em.curText ++ sep ++ rendered
      prevTok := some closeTok
      prevUnary := false }

private def nextAtomAfter : List Node → Option String
  | [] => none
  | .atom t :: _ => some t
  | .group op _ _ :: _ => some op
  | _ :: rest => nextAtomAfter rest

private def openMultiLine (em : Emitter) (depth : Int) (openTok : String)
    (children : List Node) : Emitter × List Node :=
  let em := em.pushRawToken depth openTok none
  match children with
  | .comment c true :: more => (em.emitComment depth c true, more)
  | _ => (em.flushLine, children)

mutual
private partial def emitGroupMulti (em : Emitter) (depth : Int)
    (openTok _closeTok : String) (children : List Node) : Emitter :=
  if openTok == "<" then
    let em := em.pushRawToken depth "<" (nextAtomAfter children)
    let em := emitNodes em (depth - 1) children
    em.pushRawToken depth ">" none
  else if openTok == "{" then
    let innerDepth := depth + 1
    let (em, children) := openMultiLine em depth "{" children
    let segs := splitSegments "," children
    let em :=
      if segs.length > 1 then
        emitSeparatedSegments em innerDepth "," segs
      else
        match splitTopColon children with
        | some (lhs, rhs) =>
          let isStringKey := match firstCodeNode lhs with
            | some (.atom s) => s.startsWith "\""
            | _ => false
          if isStringKey then
            emitNodes em innerDepth children
          else
            -- Lambda `{ pat: body }` at `innerDepth`.
            let em := emitNodes em innerDepth lhs
            let em := em.pushRawToken innerDepth ":" none
            let rhsCodes := codeNodes rhs
            let attachOpener :=
              !(rhs.takeWhile isTrivia |>.any (fun | .comment _ _ => true | _ => false)) &&
              match rhsCodes with
              | [.group gop _ _] => ["{", "(", "["].contains gop
              | _ => false
            if attachOpener then
              emitNodes em innerDepth rhs
            else
              let em := match rhs with
                | .comment c true :: more =>
                  let em' := em.emitComment innerDepth c true
                  emitNodes em' innerDepth more
                | _ =>
                  let em' := em.flushLine
                  emitNodes em' innerDepth rhs
              em
        | none =>
          -- Multi-line `{ expr }` promotion or comment-only braces.
          emitNodes em innerDepth children
    let em := em.flushLine
    em.pushRawToken depth "}" none
  else if openTok == "[" then
    let (em, children) := openMultiLine em depth "[" children
    let segs := splitSegments "," children
    let em := emitSeparatedSegments em depth "," segs
    let em := em.flushLine
    em.pushRawToken depth "]" none
  else
    -- `(` ... `)` block or parenthesised expression: `+0` spaces (`depth`).
    let (em, children) := openMultiLine em depth "(" children
    let segs := splitSegments ";" children
    let em := emitSeparatedSegments em depth ";" segs
    let em := em.flushLine
    em.pushRawToken depth ")" none

private partial def emitSeparatedSegments (em : Emitter) (depth : Int)
    (sep : String) : List Segment → Emitter
  | [] => em
  | seg :: more =>
    let (core, trailingTrivia) := stripTrailingTrivia seg.nodes
    let em :=
      if core.isEmpty then
        emitNodes em depth trailingTrivia
      else
        let em := emitNodes em depth core
        let em := if seg.hasSep then em.pushRawToken depth sep none else em
        let em := emitNodes em depth trailingTrivia
        em.flushLine
    emitSeparatedSegments em depth sep more

private partial def emitNodes (em : Emitter) (depth : Int) (ns : List Node) : Emitter :=
  match ns with
  | [] => em
  | n :: rest =>
    match n with
    | .blank =>
      emitNodes em.emitBlank depth rest
    | .comment text inline =>
      emitNodes (em.emitComment depth text inline) depth rest
    | .group op cl children =>
      let em := match inlineNodes [n] 72 with
        | some s => em.pushInlineGroup depth op cl s
        | none => emitGroupMulti em depth op cl children
      emitNodes em depth rest
    | .atom t =>
      if t == ";" then
        let em := em.pushRawToken depth ";" none
        let (em, rest') := match rest with
          | .comment c true :: more => (em.emitComment depth c true, more)
          | _ => (em.flushLine, rest)
        emitNodes em depth rest'
      else
        let em := em.pushRawToken depth t (nextAtomAfter rest)
        emitNodes em depth rest
end

private def renderSource (src : String) : String :=
  let norm := (src.replace "\r\n" "\n").replace "\r" "\n"
  let semiLines := Text.implicitSemiLines norm
  let raw := scanRawItems norm semiLines
  let tree := buildTree raw
  let topSegs := splitSegments ";" tree
  let em := emitSeparatedSegments {} 0 ";" topSegs
  let em := em.flushLine
  String.intercalate "\n" em.linesRev.reverse ++ "\n"

deriving instance DecidableEq for Bridge.P
deriving instance DecidableEq for Bridge.E

/-- Reparse the result to check that formatting preserved the named program. -/
def formatNfj (src : String) : Except String String := do
  let original ← Text.parse src
  if !Flatten.placed original.1 original.2 then throw Flatten.placementError
  let out := renderSource src
  let formatted ← Text.parse out
  if formatted ≠ original then throw "formatting changed the parsed program"
  return out

/-- Every successful formatting preserves all global definitions and the result. -/
theorem formatNfj_preserves_parse {src out : String} (h : formatNfj src = .ok out) :
    Text.parse out = Text.parse src := by
  unfold formatNfj at h
  cases hi : Text.parse src with
  | error => rw [hi] at h; contradiction
  | ok input =>
    rw [hi] at h
    simp only [Except.bind, bind] at h
    split at h
    · contradiction
    cases ho : Text.parse (renderSource src) with
    | error => rw [ho] at h; contradiction
    | ok output =>
      rw [ho] at h
      simp only [Except.bind, bind, pure, Except.pure] at h
      split at h
      · contradiction
      · rename_i same
        simp at same
        subst output
        cases h
        exact ho

#print axioms formatNfj_preserves_parse

end Native.Format
