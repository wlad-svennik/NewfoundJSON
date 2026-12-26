import Main

/-!
Deterministic `4 * depth` braced stratified formatter for ordinary `.nfj` source.
- `{` increases multiline indentation by `+4` spaces (`+1` stratum); `}` decreases by `-4`.
- `(` / `)` and `[` / `]` add `+0` spaces when broken across lines (staying flush on the
  active stratum column).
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

private def scanLineTokens (fuel : Nat) (cs : List Char) (seenCode : Bool)
    (acc : List RawItem) : List RawItem :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let rest := cs.dropWhile Char.isWhitespace
    match rest with
    | [] => acc
    | '-' :: '-' :: more =>
      .comment ("--" ++ String.mk more) seenCode :: acc
    | '"' :: more =>
      let (lit, tail) := takeString more ['"']
      scanLineTokens fuel tail true (.tok (String.mk lit) :: acc)
    | '=' :: '=' :: more =>
      scanLineTokens fuel more true (.tok "==" :: acc)
    | '!' :: '=' :: more =>
      scanLineTokens fuel more true (.tok "!=" :: acc)
    | c :: more =>
      if "{}()<>[]:,;=+-*/.".contains c then
        scanLineTokens fuel more true (.tok (String.mk [c]) :: acc)
      else if c.isDigit then
        let (numCs, tail) := takeNumber more false [c]
        scanLineTokens fuel tail true (.tok (String.mk numCs) :: acc)
      else if isIdentChar c then
        let word := more.takeWhile isIdentChar
        let tail := more.drop word.length
        scanLineTokens fuel tail true (.tok (String.mk (c :: word)) :: acc)
      else
        scanLineTokens fuel more true (.tok (String.mk [c]) :: acc)

private def scanRawItems (norm : String) : List RawItem :=
  let rows := norm.splitOn "\n"
  let rev := rows.foldl (fun acc line =>
    let cs := line.toList.dropWhile Char.isWhitespace
    if cs.isEmpty then
      match acc with
      | [] | .blank :: _ => acc
      | _ => .blank :: acc
    else
      scanLineTokens (cs.length + 1) cs false acc) []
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
  else if prev == "." || curr == "." then false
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

private def startsLetNodes : List Node → Bool
  | [] => false
  | n :: rest =>
    if isTrivia n then startsLetNodes rest
    else match n with
      | .group "[" "]" _ => true
      | .atom b =>
        if !Text.binderToken b then false
        else match firstCodeNode rest with
          | some (.atom "=") => true
          | _ => false
      | _ => false

private structure Segment where
  nodes : List Node
  hasSep : Bool

private partial def splitSegments (sep : String) (respectLet : Bool) (ns : List Node) : List Segment :=
  let rec loop (rem : List Node) (letDepth : Nat) (slotEmpty : Bool)
      (curRev : List Node) (accRev : List Segment) : List Segment :=
    match rem with
    | [] =>
      if curRev.isEmpty then accRev.reverse
      else (⟨curRev.reverse, false⟩ :: accRev).reverse
    | n :: rest =>
      match n with
      | .comment _ _ | .blank =>
        loop rest letDepth slotEmpty (n :: curRev) accRev
      | .group _ _ _ =>
        loop rest letDepth false (n :: curRev) accRev
      | .atom t =>
        if t == sep && (!respectLet || letDepth == 0) then
          match rest with
          | .comment c true :: more =>
            loop more letDepth true [] (⟨(Node.comment c true :: curRev).reverse, true⟩ :: accRev)
          | _ =>
            loop rest letDepth true [] (⟨curRev.reverse, true⟩ :: accRev)
        else
          let isLet := respectLet && slotEmpty && t == "let" && startsLetNodes rest
          let isIn := respectLet && letDepth > 0 && t == "in"
          let letDepth' := if isLet then letDepth + 1 else if isIn then letDepth - 1 else letDepth
          let slotEmpty' := [",", ":", ";", "="].contains t || isIn
          loop rest letDepth' slotEmpty' (n :: curRev) accRev
  loop ns 0 true [] []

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

private def indentStr (depth : Nat) : String :=
  String.mk (List.replicate (4 * depth) ' ')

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

private def Emitter.emitComment (em : Emitter) (depth : Nat) (text : String)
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

private def Emitter.pushRawToken (em : Emitter) (depth : Nat) (tok : String)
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

private def Emitter.pushInlineGroup (em : Emitter) (depth : Nat) (openTok closeTok rendered : String) : Emitter :=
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

private def openMultiLine (em : Emitter) (depth : Nat) (openTok : String)
    (children : List Node) : Emitter × List Node :=
  let em := em.pushRawToken depth openTok none
  match children with
  | .comment c true :: more => (em.emitComment depth c true, more)
  | _ => (em.flushLine, children)

mutual
private partial def emitGroupMulti (em : Emitter) (depth : Nat)
    (openTok _closeTok : String) (children : List Node) : Emitter :=
  if openTok == "<" then
    let em := em.pushRawToken depth "<" (nextAtomAfter children)
    let em := emitNodes em depth children false 0 true
    em.pushRawToken depth ">" none
  else if openTok == "{" then
    let innerDepth := depth + 1
    let (em, children) := openMultiLine em depth "{" children
    let segs := splitSegments "," false children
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
            emitNodes em innerDepth children false 0 true
          else
            -- Lambda `{ pat: body }` at `innerDepth`.
            let em := emitNodes em innerDepth lhs false 0 true
            let em := em.pushRawToken innerDepth ":" none
            let rhsCodes := codeNodes rhs
            let attachOpener :=
              !(rhs.takeWhile isTrivia |>.any (fun | .comment _ _ => true | _ => false)) &&
              match rhsCodes with
              | [.group gop _ _] => ["{", "(", "["].contains gop
              | _ => false
            if attachOpener then
              emitNodes em innerDepth rhs false 0 false
            else
              let em := match rhs with
                | .comment c true :: more =>
                  let em' := em.emitComment innerDepth c true
                  emitNodes em' innerDepth more false 0 true
                | _ =>
                  let em' := em.flushLine
                  emitNodes em' innerDepth rhs false 0 true
              em
        | none =>
          -- Multi-line `{ expr }` promotion or comment-only braces.
          emitNodes em innerDepth children false 0 true
    let em := em.flushLine
    em.pushRawToken depth "}" none
  else if openTok == "[" then
    let (em, children) := openMultiLine em depth "[" children
    let segs := splitSegments "," false children
    let em := emitSeparatedSegments em depth "," segs
    let em := em.flushLine
    em.pushRawToken depth "]" none
  else
    -- `(` ... `)` block or parenthesised expression: `+0` spaces (`depth`).
    let (em, children) := openMultiLine em depth "(" children
    let segs := splitSegments ";" true children
    let em := emitSeparatedSegments em depth ";" segs
    let em := em.flushLine
    em.pushRawToken depth ")" none

private partial def emitSeparatedSegments (em : Emitter) (depth : Nat)
    (sep : String) : List Segment → Emitter
  | [] => em
  | seg :: more =>
    let (core, trailingTrivia) := stripTrailingTrivia seg.nodes
    let em :=
      if core.isEmpty then
        emitNodes em depth trailingTrivia false 0 true
      else
        let em := emitNodes em depth core false 0 true
        let em := if seg.hasSep then em.pushRawToken depth sep none else em
        let em := emitNodes em depth trailingTrivia false 0 false
        em.flushLine
    emitSeparatedSegments em depth sep more

private partial def emitNodes (em : Emitter) (depth : Nat) (ns : List Node)
    (letBroken : Bool) (letDepth : Nat) (slotEmpty : Bool) : Emitter :=
  match ns with
  | [] => em
  | n :: rest =>
    match n with
    | .blank =>
      emitNodes em.emitBlank depth rest letBroken letDepth slotEmpty
    | .comment text inline =>
      emitNodes (em.emitComment depth text inline) depth rest letBroken letDepth slotEmpty
    | .group op cl children =>
      let em := match inlineNodes [n] 72 with
        | some s => em.pushInlineGroup depth op cl s
        | none => emitGroupMulti em depth op cl children
      emitNodes em depth rest letBroken letDepth false
    | .atom t =>
      if t == ";" then
        let em := em.pushRawToken depth ";" none
        let (em, rest') := match rest with
          | .comment c true :: more => (em.emitComment depth c true, more)
          | _ => (em.flushLine, rest)
        emitNodes em depth rest' (letBroken || letDepth > 0) letDepth true
      else
        let isLet := slotEmpty && t == "let" && startsLetNodes rest
        let isIn := letDepth > 0 && t == "in"
        let letDepth' := if isLet then letDepth + 1 else if isIn then letDepth - 1 else letDepth
        let em := em.pushRawToken depth t (nextAtomAfter rest)
        let (em, rest', broken') :=
          if isIn && letBroken && letDepth' == 0 then
            match rest with
            | .comment c true :: more => (em.emitComment depth c true, more, false)
            | _ => (em.flushLine, rest, false)
          else
            (em, rest, letBroken)
        let slotEmpty' := [",", ":", ";", "="].contains t || isIn
        emitNodes em depth rest' broken' letDepth' slotEmpty'
end

/-- Format braced `.nfj` source to canonical `4 * depth` stratified columns. -/
def formatNfj (src : String) : Except String String := do
  let norm := (src.replace "\r\n" "\n").replace "\r" "\n"
  discard <| Text.parse norm
  let raw := scanRawItems norm
  let tree := buildTree raw
  let topSegs := splitSegments ";" true tree
  let em := emitSeparatedSegments {} 0 ";" topSegs
  let em := em.flushLine
  let out := String.intercalate "\n" em.linesRev.reverse ++ "\n"
  return out

end Native.Format
