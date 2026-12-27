import Footprint

namespace Wire.TextBounds
open Bridge Native Wire.Cost

/- The native JSON quoter folds over UTF-8 positions. Relating that loop to a
   fold over the character list lets us split it at a concatenation boundary. -/
private theorem getAt (pre : List Char) (c : Char) (cs : List Char) (i j : String.Pos)
    (eq : j.byteIdx = i.byteIdx + (String.mk pre).utf8ByteSize) :
    String.utf8GetAux (pre ++ c :: cs) i j = c := by
  induction pre generalizing i with
  | nil =>
    change j.byteIdx = i.byteIdx + 0 at eq
    rw [String.Pos.ext (show j.byteIdx = i.byteIdx by omega)]
    simp [String.utf8GetAux]
  | cons x xs ih =>
    change j.byteIdx = i.byteIdx + String.utf8ByteSize.go (x :: xs) at eq
    rw [String.utf8ByteSize.go] at eq
    have pos := x.utf8Size_pos
    have ne : i ≠ j := by intro h; cases h; omega
    rw [List.cons_append,String.utf8GetAux,if_neg ne]
    apply ih
    rw [String.pos_add_char]
    change j.byteIdx = _ + String.utf8ByteSize.go xs
    omega

private theorem foldFrom (f : String → Char → String) (pre : String) (xs : List Char) (a : String) :
    String.foldlAux f (pre ++ String.mk xs) (pre ++ String.mk xs).endPos pre.endPos a =
      xs.foldl f a := by
  induction xs generalizing pre a with
  | nil =>
    rw [String.foldlAux.eq_1]
    simp
  | cons c cs ih =>
    have get : (pre ++ String.mk (c::cs)).get pre.endPos = c := by
      exact getAt pre.data c cs 0 _ (by change pre.utf8ByteSize = 0 + pre.utf8ByteSize; omega)
    have lt : pre.endPos < (pre ++ String.mk (c::cs)).endPos := by
      change pre.utf8ByteSize < (pre ++ _).utf8ByteSize
      rw [catBytes]
      change _ < _ + String.utf8ByteSize.go (c::cs)
      rw [String.utf8ByteSize.go]; have := c.utf8Size_pos; omega
    have pos : pre.endPos + c = (pre.push c).endPos := by
      apply String.Pos.ext
      change pre.utf8ByteSize + c.utf8Size = (pre ++ String.mk [c]).utf8ByteSize
      rw [catBytes]
      change _ = _ + (0 + c.utf8Size)
      omega
    rw [String.foldlAux.eq_1,dif_pos lt,List.foldl_cons]
    simp only [String.next,get,pos]
    rw [show pre ++ String.mk (c::cs) = pre.push c ++ String.mk cs by
      exact (String.append_assoc pre (String.mk [c]) (String.mk cs)).symm]
    exact ih _ _

private theorem foldList (f : String → Char → String) (a s : String) :
    s.foldl f a = s.data.foldl f a := foldFrom f "" s.data a

private theorem hex_cat (a b : String) (n : Nat) : hex (a ++ b) n = a ++ hex b n := by
  have push (u v : String) (c : Char) : (u ++ v).push c = u ++ v.push c :=
    String.append_assoc _ _ (String.mk [c])
  simp only [hex, List.foldl_cons,List.foldl_nil, String.append_assoc,push]

private theorem escapeCat (f : String → Char → String)
    (lin : ∀ a b c, f (a ++ b) c = a ++ f b c) (s t : String) :
    (((s++t).foldl f "\"").push '"').utf8ByteSize + 2 =
      ((s.foldl f "\"").push '"').utf8ByteSize + ((t.foldl f "\"").push '"').utf8ByteSize := by
  have shift (a b : String) (xs : List Char) : xs.foldl f (a ++ b) = a ++ xs.foldl f b := by
    induction xs generalizing b with
    | nil => rfl
    | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,lin,ih]
  have prefixEq (a : String) : t.data.foldl f a = a ++ t.data.foldl f "" := by
    simpa using shift a "" t.data
  have close (x : String) : (x.push '"').utf8ByteSize = x.utf8ByteSize + 1 :=
    catBytes x (String.mk ['"'])
  simp only [foldList,String.data_append,List.foldl_append,close]
  rw [prefixEq, prefixEq "\"", catBytes, catBytes, show "\"".utf8ByteSize = 1 from rfl]
  omega

private def q (s : String) := (quote s).utf8ByteSize

/-- Concatenation removes the two adjacent quotation marks. Escapes inside
    either string are unchanged, including non-BMP surrogate pairs. -/
private theorem quote_cat (s t : String) : q (s ++ t) + 2 = q s + q t := by
  unfold q quote
  apply escapeCat
  intro a b c
  split <;> try exact String.append_assoc _ _ _
  dsimp only
  split
  · rw [hex_cat,hex_cat]
  · split
    · rw [hex_cat]
    · exact String.append_assoc _ _ (String.mk [_])

/-- Every element contributes its compact width and two bytes of punctuation.
    For a nonempty array the brackets pay for the last separator. -/
private def entries : List E → Nat
  | [] => 0
  | x :: xs => measure x + 2 + entries xs

private theorem array_measure (xs : List E) : measure (arr xs) = max 2 (entries xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    suffices h : measure (arr (x::xs)) = entries (x::xs) by
      rw [h, Nat.max_eq_right (by rw [entries]; omega)]
    induction xs generalizing x with
    | nil =>
      change measure (.cell none x .nil) = _
      simp [measure,opening,keyCost,lastCost,entries]; omega
    | cons y ys ih =>
      specialize ih y
      change measure (.cell none y (arr ys)) = _ at ih
      change measure (.cell none x (.cell none y (arr ys))) = _
      simp only [measure,opening,keyCost,entries,Bool.false_eq_true,if_false,if_true,
        Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or] at ih ⊢
      split <;> simp_all [lastCost] <;> omega

private theorem entries_le {xs ys : List E} (h : xs.Sublist ys) :
    entries xs ≤ entries ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [entries]; omega
  | cons₂ _ _ ih => rw [entries,entries]; omega

private theorem field_keys (xs : Fields) :
    entries ((xs.map Prod.fst).map (E.lit "str")) ≤ measure (fields xs) true false := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    change entries (E.lit "str" k :: _) ≤ measure (.cell (some k) v (fields xs)) true false
    simp only [entries,measure,keyCost,opening,if_true,Bool.not_true,Bool.false_or]
    split
    · rename_i e
      rw [e] at ih
      change _ ≤ 0 at ih
      omega
    · omega

/-- A key costs the same to quote in a record and in an array. Removing
    duplicate keys can only reduce the sum, even for escaped strings. -/
theorem keys_fit {s xs fb} (h : Fits s (table xs fb)) :
    Fits (.cap (width s)) (keyArray xs) := by
  cases fb with
  | some p => have := h.pure; simp [table,pureJSON] at this
  | none =>
    rw [Fits]
    refine ⟨keyArray_pure xs,Nat.le_trans ?_ (bounds h false false)⟩
    change measure (arr _) ≤ 2 + measure (fields xs) true false
    rw [array_measure]
    have sub := entries_le ((keyNames_sublist xs).map (E.lit "str"))
    have := field_keys xs
    omega

private theorem joined_tail {sep acc xs s} (h : joinLoop sep acc (arr xs) = some s) :
    q s ≤ q acc + entries xs + slots (arr xs) * q sep := by
  induction xs generalizing acc with
  | nil =>
    change some acc = some s at h
    cases h
    change q s ≤ q s + 0 + 0 * q sep
    omega
  | cons x xs ih =>
    change joinLoop sep acc (.cell none x (arr xs)) = _ at h
    rw [joinLoop.eq_def] at h
    split at h <;> try contradiction
    rename_i y _ eq
    cases eq
    have step := ih h
    have a := quote_cat acc sep
    have b := quote_cat (acc ++ sep) y
    change q s ≤ q acc + (q y + 2 + entries xs) + (1 + slots (arr xs)) * q sep
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem joined {sep xs s} (h : joinStrings (arr [.lit "str" sep,arr xs]) = some s) :
    (quote s).utf8ByteSize ≤ measure (arr xs) + slots (arr xs) * (quote sep).utf8ByteSize := by
  cases xs with
  | nil =>
    change some "" = some s at h
    cases h
    have empty : (quote "").utf8ByteSize = 2 := by
      unfold quote String.foldl
      rw [String.foldlAux.eq_1, dif_neg (by decide)]; rfl
    rw [empty]; exact Nat.le_add_right 2 _
  | cons x xs =>
    change joinStrings (.cell none (.lit "str" sep) (.cell none (.cell none x (arr xs)) .nil)) = _ at h
    rw [joinStrings.eq_def] at h
    simp only at h
    split at h <;> try contradiction
    rename_i y _ eq
    cases eq
    have bound := joined_tail h
    rw [array_measure]
    change q s ≤ max 2 (q y + 2 + entries xs) + (1 + slots (arr xs)) * q sep
    rw [Nat.add_mul,Nat.one_mul]
    omega

def joinBound (sep parts : S) := B.plus (width parts) (.times (slotBound parts) (width sep))

theorem join_fit {a b x xs s} (ha : Fits a x) (hb : Fits b xs)
    (h : joinStrings (arr [x,xs]) = some s) :
    Fits (.atom false (joinBound a b)) (.lit "str" s) := by
  obtain ⟨sep,ss,eq,_⟩ := joinStrings_exact h
  simp [arr] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rw [Fits]
  exact ⟨⟨_,_,rfl⟩, by simp, Nat.le_trans (joined h)
    (Nat.add_le_add (bounds hb false false) (Nat.mul_le_mul (slot_ok hb) (bounds ha false false)))⟩

end Wire.TextBounds
