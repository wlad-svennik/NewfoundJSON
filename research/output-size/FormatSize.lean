import Scale
import Wire
namespace Wire.FP
open Bridge
open String.extract (go₁ go₂)
open String.utf8ByteSize (go)

theorem part (xs : List Char) (i e : String.Pos) :
    (go₂ xs i e).Sublist xs := by
  induction xs generalizing i with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [go₂]; split
    · exact List.nil_sublist _
    · exact .cons₂ x (ih _)

theorem rest (xs : List Char) (i b e : String.Pos) :
    (go₁ xs i b e).Sublist xs := by
  induction xs generalizing i with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [go₁]; split
    · exact part _ _ _
    · exact .cons x (ih _)

theorem subbytes {xs ys : List Char} (h : xs.Sublist ys) : go xs ≤ go ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [go]; omega
  | cons₂ _ _ ih => rw [go,go]; omega

theorem disjoint (xs : List Char) (i p e : String.Pos) :
    go (go₂ xs i p) + go (go₁ xs i p e) ≤ go xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [go₂,go₁]; split
    · exact Nat.le_trans (by rw [go,Nat.zero_add]; exact Nat.le_refl _) (subbytes (part (x::xs) i e))
    · rw [go,go]
      specialize ih (i+x); omega

theorem parts (s : String) (n : Nat) :
    (s.take n).utf8ByteSize + (s.drop n).utf8ByteSize ≤ s.utf8ByteSize := by
  cases s with | mk xs =>
  let p := (0 : String.Pos) + (String.mk xs).toSubstring.nextn n 0
  change ((String.mk xs).extract 0 p).utf8ByteSize +
    ((String.mk xs).extract p (String.mk xs).endPos).utf8ByteSize ≤ go xs
  have h := disjoint xs 0 p (String.mk xs).endPos
  have start : go₁ xs 0 0 p = go₂ xs 0 p := by cases xs <;> simp [go₁,go₂]
  simp only [String.extract]
  split <;> split <;> simp only [String.utf8ByteSize, start,go] <;> omega

def ASCII (xs : List Char) := ∀ c ∈ xs, c.utf8Size = 1

theorem as_bytes {xs : List Char} (p : ASCII xs) : go xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [go,p _ (.head _),ih (fun c h => p c (.tail _ h)),List.length_cons]

theorem natural (n : Nat) : ASCII n.repr.data := by
  suffices h : ∀ f a ds, ASCII ds → ASCII (Nat.toDigitsCore 10 f a ds) from
    h (n+1) n [] (by simp [ASCII])
  intro f
  induction f with
  | zero => exact fun _ _ h => h
  | succ f ih =>
    intro a ds h
    have ext : ASCII (Nat.digitChar (a%10)::ds) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact Carry.asciiDec _
      · exact h _ hc
    rw [Nat.toDigitsCore.eq_2]; split
    · exact ext
    · exact ih _ _ ext

theorem strip (s : String) : (s.dropRightWhile (· == '0')).data.Sublist s.data := by
  cases s with | mk xs =>
  simp only [String.dropRightWhile, String.toSubstring, Substring.dropRightWhile,
    Substring.toString, String.extract]
  split
  · exact List.nil_sublist _
  · exact rest _ _ _ _

theorem zero_bytes (n : Nat) : (Num.zeros n).utf8ByteSize = n := by
  change go (List.replicate n '0') = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,go,ih,show '0'.utf8Size = 1 from rfl]

set_option maxHeartbeats 900000
theorem format_bound (m : Nat) (q : Int) (hm : m < 10^19)
    (hq : -400 ≤ q ∧ q ≤ 950) : (Num.format m q).utf8ByteSize ≤ 25 := by
  let raw := m.repr
  let ds := raw.dropRightWhile (· == '0')
  have hr : raw.length ≤ 19 := by
    change raw.data.length ≤ 19
    rw [← as_bytes (natural m)]
    exact Carry.printNat (by decide) hm
  have hd : ds.length ≤ raw.length := (strip raw).length_le
  have hw : ds.utf8ByteSize = ds.length :=
    as_bytes (xs:=ds.data) (fun c hc => natural m c ((strip raw).subset hc))
  let pos := (raw.length:Int) + q
  have hp : -400 ≤ pos ∧ pos ≤ 969 := by unfold pos; omega
  unfold Num.format
  change (if pos > 16 || pos ≤ -4 then
      ds.take 1 ++ (if ds.length > 1 then "." ++ ds.drop 1 else "") ++
        (if pos - 1 < 0 then "e-" else "e+") ++
        (if (pos-1).natAbs < 10 then "0" else "") ++ toString (pos-1).natAbs
    else if pos ≤ 0 then "0." ++ Num.zeros (-pos).toNat ++ ds
    else if pos.toNat ≥ ds.length then ds ++ Num.zeros (pos.toNat - ds.length) ++ ".0"
    else ds.take pos.toNat ++ "." ++ ds.drop pos.toNat).utf8ByteSize ≤ 25
  split
  · have e : (toString (pos-1).natAbs).utf8ByteSize ≤ 3 :=
      Carry.printNat (by decide) (by change _ < 1000;omega)
    have small (h : (pos-1).natAbs < 10) :
        (toString (pos-1).natAbs).utf8ByteSize ≤ 1 := Carry.printNat (b:=1) (by decide) h
    have z := parts ds 1
    have ep : (if pos - 1 < 0 then "e-" else "e+").utf8ByteSize = 2 := by split <;> rfl
    simp only [catBytes,ep]
    split <;> split <;> simp only [catBytes,show "".utf8ByteSize = 0 from rfl,
      show "0".utf8ByteSize = 1 from rfl,show ".".utf8ByteSize = 1 from rfl] <;>
      first | omega | (rename_i h; have := small h; omega)
  · rename_i mid
    simp at mid
    have := parts ds pos.toNat
    split <;> try split
    all_goals simp only [catBytes,zero_bytes,show "0.".utf8ByteSize = 2 from rfl,
      show ".0".utf8ByteSize = 2 from rfl,show ".".utf8ByteSize = 1 from rfl] <;> omega
end Wire.FP
