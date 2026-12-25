import Lexer

/-!
Physical rows for the fully delimited spelling. An opening brace ends
a row and moves right, an opening angle ends a row and moves left.
The corresponding closers return to the surrounding column. A line
break stays at the same column. No choice of a sentinel character or
reserved identifier is needed. Column changes are never inferred from
characters inside strings or comments.
-/
namespace Native.TabRows
open Text

abbrev Chars := List Char

/-- Only whitespace is normalised. Strings may contain escaped controls;
    raw controls are illegal. CR and LF both end comments. -/
def clean (c : Char) : Char :=
  if c == '\t' then ' ' else if c == '\r' then '\n' else c

theorem clean_safe (c : Char) : clean c ≠ '\t' := by
  simp only [clean, beq_iff_eq]; split; · decide
  split; · decide
  assumption

theorem next_clean (cs : Chars) :
    (cs.map clean).headD '\x00' = clean (cs.headD '\x00') := by
  cases cs <;> rfl

theorem initial_clean (c n : Char) (i : Nat) :
    initial (clean c) (clean n) i = initial c n i := by
  unfold clean
  by_cases h : c = '\t'
  · subst c; rfl
  by_cases k : c = '\r'
  · subst c; rfl
  simp only [h,k,beq_iff_eq,if_false]
  split
  · subst n; rfl
  · split
    · subst n; rfl
    · rfl

theorem tick_clean (c n : Char) (i : Nat) (m : Mode) (legal : c = '\t' → m ≠ .quoted) :
    tick (clean c) (clean n) i m = tick c n i m := by
  by_cases h : c = '\t'
  · subst c
    cases m <;> first | rfl | exact (legal rfl rfl).elim
  by_cases k : c = '\r'
  · subst c
    cases m <;> first | rfl | simp [tick,clean,hexStep]
  have e : clean c = c := by simp [clean,h,k]
  have ini := initial_clean c n i
  rw [e] at ini
  cases m <;> simp only [tick, fracOrEnd, expOrEnd, ini, e]

theorem scan_clean (cs : Chars) (s : Scan) (ts : List String)
    (ok : scan cs s = .ok ts) : scan (cs.map clean) s = .ok ts := by
  induction cs generalizing s with
  | nil => exact ok
  | cons c cs ih =>
    have size : (clean c).utf8Size = c.utf8Size := by
      simp only [clean,beq_iff_eq]
      split; · subst c; rfl
      split; · subst c; rfl
      rfl
    have legal : c = '\t' → s.mode ≠ .quoted := by
      intro h e
      subst c
      rw [scan,e] at ok
      contradiction
    rw [List.map_cons,scan,next_clean,tick_clean _ _ _ _ legal,size]
    rw [scan] at ok
    split at ok
    · contradiction
    · exact ih _ ok

/-- A function group opens one column to the left, then returns to
    the right. Braces make the opposite excursion. A same-column newline
    remains whitespace. Parentheses distinguish an operator from a field. -/
inductive Piece where
  | glyph (c : Char)
  | newline
  | left (c : Char)
  | right (c : Char)
  deriving DecidableEq

inductive State where
  | code | dash | comment | quoted | escaped

def classify (s : State) (c : Char) : Piece × State :=
  if c = '\n' then (.newline,.code)
  else match s with
  | .comment => (.glyph c,.comment)
  | .escaped => (.glyph c,.quoted)
  | .quoted =>
    (.glyph c, if c = '"' then .code else if c = '\\' then .escaped else .quoted)
  | .dash | .code =>
    if c = '-' then (.glyph c, match s with | .dash => .comment | _ => .dash)
    else if c = '"' then (.glyph c,.quoted)
    else if c = '{' then (.right '{',.code)
    else if c = '}' then (.left '}',.code)
    else if c = '<' then (.left '(',.code)
    else if c = '>' then (.right ')',.code)
    else (.glyph c,.code)

def splitRows : State → Chars → List Piece
  | _,[] => []
  | s,c::cs =>
    let (p,q) := classify s (clean c)
    p::splitRows q cs

/-- Keep the compiler's stack usage independent of the source length. -/
def splitRev : State → Chars → List Piece → List Piece
  | _,[],acc => acc.reverse
  | s,c::cs,acc =>
    let (p,q) := classify s (clean c)
    splitRev q cs (p::acc)

def splitRowsTR s cs := splitRev s cs []

@[csimp] theorem splitRows_eq : splitRows = splitRowsTR := by
  unfold splitRowsTR
  suffices ∀ s cs acc, splitRev s cs acc = acc.reverse ++ splitRows s cs by
    funext s cs
    simp [this]
  intro s cs
  induction cs generalizing s with
  | nil => simp [splitRev,splitRows]
  | cons _ _ ih => simp [splitRev,splitRows,ih]

def source : Piece → Char
  | .glyph c => c
  | .left c => if c = '(' then '<' else c
  | .right c => if c = ')' then '>' else c
  | .newline => '\n'

def Valid : Piece → Prop
  | .glyph c => c ≠ '\n' ∧ c ≠ '\t'
  | .left c => c = '(' ∨ c = '}'
  | .right c => c = ')' ∨ c = '{'
  | .newline => True

theorem one (s c) (safe : c ≠ '\t') :
    Valid (classify s c).1 ∧ source (classify s c).1 = c := by
  unfold classify
  split
  · subst c; exact ⟨trivial,rfl⟩
  · cases s <;> simp only <;> repeat' first | split | (simp_all [Valid,source]; done)

theorem valid_rows (s cs) : ∀ p ∈ splitRows s cs, Valid p := by
  induction cs generalizing s with
  | nil => simp [splitRows]
  | cons c cs ih =>
    simp only [splitRows,List.mem_cons]
    rintro p (rfl | h)
    · exact (one _ _ (clean_safe c)).1
    · exact ih _ _ h

theorem source_rows (s cs) : (splitRows s cs).map source = cs.map clean := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [splitRows,List.map_cons,ih,(one s _ (clean_safe c)).2]

def need : List Piece → Nat
  | [] => 0
  | .left _ :: ps => need ps + 1
  | .right _ :: ps => need ps - 1
  | _ :: ps => need ps

def marginStep : Piece → Nat → Nat
  | .left _, n => n+1
  | .right _, n => n-1
  | _, n => n

def needTR (ps : List Piece) := ps.foldr marginStep 0

@[csimp] theorem need_eq : need = needTR := by
  unfold needTR
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [need,marginStep,ih]

def tabs (n : Nat) := List.replicate n '\t'

def rows (d : Nat) : List Piece → Chars
  | [] => []
  | .glyph c::ps => c :: rows d ps
  | .newline::ps => '\n' :: (tabs d ++ rows d ps)
  | .left c::ps => '\n' :: (tabs (d-1) ++ c :: rows (d-1) ps)
  | .right c::ps => c :: '\n' :: (tabs (d+1) ++ rows (d+1) ps)

def rowsRev : Nat → List Piece → Chars → Chars
  | _,[],a => a.reverse
  | d,.glyph c::ps,a => rowsRev d ps (c::a)
  | d,.newline::ps,a => rowsRev d ps (tabs d ++ '\n'::a)
  | d,.left c::ps,a => rowsRev (d-1) ps (c :: (tabs (d-1) ++ '\n'::a))
  | d,.right c::ps,a => rowsRev (d+1) ps (tabs (d+1) ++ '\n'::c::a)

def rowsTR d ps := rowsRev d ps []

@[csimp] theorem rows_eq : rows = rowsTR := by
  unfold rowsTR
  suffices ∀ d ps a, rowsRev d ps a = a.reverse ++ rows d ps by
    funext d ps
    simp [this]
  intro d ps
  induction ps generalizing d with
  | nil => simp [rowsRev,rows]
  | cons p ps ih => cases p <;> simp [rowsRev,rows,ih,tabs]

def indent : Chars → Nat × Chars
  | '\t'::cs => let rest := indent cs; (rest.1+1,rest.2)
  | cs => (0,cs)

def countTabs : Chars → Nat → Nat × Chars
  | '\t'::cs,n => countTabs cs (n+1)
  | cs,n => (n,cs)

def indentTR cs := countTabs cs 0

@[csimp] theorem indent_eq : indent = indentTR := by
  unfold indentTR
  suffices ∀ cs n, countTabs cs n = ((indent cs).1 + n,(indent cs).2) by
    funext cs
    simp [this]
  intro cs
  induction cs with
  | nil => simp [countTabs,indent]
  | cons c cs ih =>
    by_cases h : c = '\t'
    · subst c; simp [countTabs,indent,ih,Nat.add_assoc,Nat.add_comm 1]
    · simp [countTabs,indent,h]

def noTab (cs : Chars) := cs.head? ≠ some '\t'

theorem indent_tabs (n : Nat) {cs : Chars} (h : noTab cs) :
    indent (tabs n ++ cs) = (n,cs) := by
  induction n with
  | zero =>
    simp [tabs]
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp [noTab] at h
      rw [indent]; simp [h]
  | succ n ih =>
    rw [tabs,List.replicate_succ,List.cons_append]
    change ( (indent (tabs n ++ cs)).1 + 1,(indent (tabs n ++ cs)).2 ) = _
    rw [ih]

theorem rows_safe (ps d) (h : ∀ p ∈ ps, Valid p) : noTab (rows d ps) := by
  cases ps with
  | nil => simp [noTab,rows]
  | cons p ps =>
    have v := h p (by simp)
    cases p <;> simp [noTab,rows,Valid] at v ⊢
    all_goals first | exact v.2 | rcases v with rfl | rfl <;> decide

/-- Detect a return to a deeper column immediately after a character.
    In particular a closing parenthesis at the end of a line is a
    function delimiter only if the tab count rises. -/
def up (d : Nat) : Chars → Option Chars
  | '\n'::cs =>
    let (n,rest) := indent cs
    if n = d+1 then some rest else none
  | _ => none

theorem not_up (ps d) (h : ∀ p ∈ ps, Valid p) : up d (rows d ps) = none := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have v := h p (by simp)
    have r := fun d => rows_safe ps d (fun t ht => h t (by simp [ht]))
    cases p with
    | newline => simp [rows,up,indent_tabs _ (r _)]
    | glyph c => rw [rows,up]; simp [v.1]
    | right c => rcases v with rfl|rfl <;> rfl
    | left c =>
      have t : noTab (c :: rows (d-1) ps) := by
        rcases v with rfl|rfl <;> simp [noTab]
      simp [rows,up,indent_tabs _ t,show d-1 ≠ d+1 by omega]

/-- Every step consumes at least one physical character. A nonmatching
    row boundary belongs to the general layout reader. -/
def recover : Nat → Nat → Chars → List Piece → Option (List Piece)
  | _,_,[],a => some a.reverse
  | 0,_,_::_,_ => none
  | gas+1,d,c::cs,a =>
    if c = '\n' then
      let (n,rest) := indent cs
      if n = d then
        recover gas n rest (.newline :: a)
      else if n+1 = d then
        match rest with
        | '('::tail => recover gas n tail (.left '(' :: a)
        | '}'::tail => recover gas n tail (.left '}' :: a)
        | _ => none
      else none
    else
      match up d cs with
      | some tail =>
        if c = ')' then recover gas (d+1) tail (.right ')' :: a)
        else if c = '{' then recover gas (d+1) tail (.right '{' :: a)
        else none
      | none => recover gas d cs (.glyph c :: a)

theorem recover_rows (ps : List Piece) (d gas : Nat) (a : List Piece) (ok : ∀ p ∈ ps, Valid p)
    (lo : need ps ≤ d) (enough : ps.length ≤ gas) :
    recover gas d (rows d ps) a = some (a.reverse ++ ps) := by
  induction ps generalizing gas d a with
  | nil => cases gas <;> simp [recover,rows]
  | cons p ps ih =>
    cases gas with
    | zero => simp at enough
    | succ gas =>
      have valid := ok p (by simp)
      have rest : ∀ q ∈ ps, Valid q := fun q h => ok q (by simp [h])
      have ih' := fun (k : Nat) (l : need ps ≤ k) =>
        fun a => ih k gas a rest l (Nat.le_of_succ_le_succ enough)
      cases p with
      | glyph c =>
        simp [rows,recover,valid.1,not_up ps d rest,ih' d lo]
      | newline =>
        simp [rows,recover,indent_tabs _ (rows_safe ps d rest),ih' d lo]
      | left c =>
        simp only [need] at lo
        have t : noTab (c :: rows (d-1) ps) := by
          rcases valid with rfl|rfl <;> simp [noTab]
        have de : d-1+1 = d := by omega
        have ne : d-1 ≠ d := by omega
        rw [rows,recover,if_pos rfl,indent_tabs _ t]
        have h := ih' (d-1) (by omega)
        rcases valid with rfl|rfl <;> simp [de,ne,h]
      | right c =>
        simp only [need] at lo
        have h := ih' (d+1) (by omega)
        have t := indent_tabs (d+1) (rows_safe ps (d+1) rest)
        rcases valid with rfl|rfl <;> simp [rows,recover,up,t,h]

theorem fits (ps : List Piece) (d : Nat) : ps.length ≤ (rows d ps).length := by
  induction ps generalizing d with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have a := ih (d+1)
    have b := ih (d-1)
    have c := ih d
    cases p <;> simp [rows] <;> omega

def write (src : String) : String :=
  let ps := splitRows .code src.toList
  let d := need ps
  String.mk (tabs d ++ rows d ps)

theorem clean_twice (c : Char) : clean (clean c) = clean c := by
  by_cases h : c = '\t'
  · subst c; rfl
  by_cases k : c = '\r'
  · subst c; rfl
  simp [clean,h,k]

theorem split_clean (s cs) :
    splitRows s (cs.map clean) = splitRows s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,splitRows,clean_twice,ih]

/-- Validate the decoded steps and minimum margin against the lexical
    context. Comparing pieces avoids rendering a potentially much longer
    spelling when the input is actually free layout. -/
def read (src : String) : Option String := do
  let (d,rs) := indent src.toList
  let ps ← recover rs.length d rs []
  let cs := ps.map source
  guard (need ps == d && splitRows .code cs == ps)
  return String.mk cs

theorem physical_roundtrip (src : String) :
    read (write src) = some (String.mk (src.toList.map clean)) := by
  let ps := splitRows .code src.data
  have ok : ∀ p ∈ ps, Valid p := valid_rows _ _
  unfold read write
  simp only [show ∀ l, (String.mk l).toList = l from fun l => rfl]
  rw [indent_tabs (need ps) (rows_safe ps (need ps) ok)]
  rw [recover_rows ps _ _ [] ok (Nat.le_refl _) (fits ps _)]
  simp [ps,source_rows,split_clean]
  rfl

def tokens (s : String) : Option (List String) := do
  let plain ← read s
  (Text.lex plain).toOption

theorem tokens_write {src ts} (h : Text.lex src = .ok ts) :
    tokens (write src) = some ts := by
  have e : Text.lex (String.mk (src.toList.map clean)) = .ok ts :=
    scan_clean _ _ _ h
  unfold tokens
  rw [physical_roundtrip]
  change (Text.lex (String.mk (src.toList.map clean))).toOption = _
  rw [e]
  rfl

#print axioms physical_roundtrip
#print axioms tokens_write
end Native.TabRows
