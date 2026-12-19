import Collatz.Community.Ledger.BalancedMeetingShareCeiling
import Collatz.Community.Ledger.MonksWords

/-!
# Short original sources across every ordering of two long paired blocks

A short row12210 source fixes nearly the binary length of its parent
through a path using only two possible next blocks, each 19 to 22 steps.
An initial segment with m blocks and the quotient after its binary
period determine the parent. Counting both addresses gives at most
2^(6*(size Y / 24)+72) such parents through Y. This is negligible
relative to the literal sparse denominator at every large cutoff.
-/
namespace CollatzConjecture.ShortPairedMeetingWords

open Monks
open TriplingMersenneSupport (S)
open BalancedMeetingShareCeiling (upTo)

structure Grammar where
  start : List Bool
  block : Bool → List Bool
  start_length : start.length=15
  block_lo : ∀ b, 19 ≤ (block b).length
  block_hi : ∀ b, (block b).length ≤ 22

def head (g : Grammar) (w : List Bool) := g.start ++ w.flatMap g.block

def ShortPath (g : Grammar) (B : ℕ) := ∃ w x, Path (head g w) B x ∧ Nat.size B ≤ (head g w).length+28

/-- A short literal row12210 source forces the lower arm to read almost
its entire physical bit length from the two-block alphabet. -/
theorem short_size {B X M : ℕ} (xp : 0 < X) (row : 2*B=6561*X+6581)
    (short : Nat.size X < M+16) : Nat.size B ≤ M+28 := by
  have top : X < 2^(Nat.size X) := Nat.size_le.mp le_rfl
  have bound := Nat.mul_lt_mul_of_pos_left top (by decide : 0 < 8192)
  have parent : B < 2^(Nat.size X+13) := by
    rw [pow_add,show (2:ℕ)^13=8192 by decide,Nat.mul_comm]
    omega
  have := Nat.size_le.mpr parent
  omega

private theorem word_length (g : Grammar) (w : List Bool) :
    19*w.length ≤ (w.flatMap g.block).length ∧ (w.flatMap g.block).length ≤ 22*w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have l := g.block_lo b
    have r := g.block_hi b
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem congr_path {w : List Bool} {B D x y : ℕ} (left : Path w B x) (right : Path w D y) :
    B ≡ D [MOD 2^w.length] := by
  have a := Nat.modEq_zero_iff_dvd.mpr ⟨x,left.equation⟩
  have b := Nat.modEq_zero_iff_dvd.mpr ⟨y,right.equation⟩
  exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
    (Nat.ModEq.add_right_cancel' (correction w) (a.trans b.symm))

private def encode : List Bool → ℕ
  | [] => 1
  | b::w => 2*encode w+(if b then 1 else 0)

private theorem encoded (w : List Bool) : 1 ≤ encode w ∧ encode w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [encode,List.length_cons,pow_succ (2:ℕ) (w.length+1),Bool.false_eq_true,
      ↓reduceIte] <;> omega

private theorem encode_injective : Function.Injective encode := by
  intro w
  induction w with
  | nil =>
    intro v eq
    cases v with
    | nil => rfl
    | cons b v =>
      have := (encoded v).1
      cases b <;> simp only [encode,Bool.false_eq_true,↓reduceIte] at eq <;> omega
  | cons b w ih =>
    intro v eq
    cases v with
    | nil =>
      have := (encoded w).1
      cases b <;> simp only [encode,Bool.false_eq_true,↓reduceIte] at eq <;> omega
    | cons c v =>
      cases b <;> cases c <;> simp only [encode,Bool.false_eq_true,↓reduceIte] at eq
      all_goals first | exact congrArg (_ :: ·) (ih (by omega)) | omega

private theorem address {g : Grammar} {B Y : ℕ} (cap : B ≤ Y) (path : ShortPath g B) :
    ∃ word, word.length ≤ Nat.size Y/24 ∧
    B/2^(head g word).length < 2^(5*(Nat.size Y/24)+71) ∧ ∃ x, Path (head g word) B x := by
  obtain ⟨w,x,run,size⟩ := path
  let m:=Nat.size B/24-2
  let z:=w.take m
  have l := (word_length g w).2
  have sz : Nat.size B ≤ 15+(w.flatMap g.block).length+28 := by
    simpa only [head,List.length_append,g.start_length] using size
  have mw : m ≤ w.length := by dsimp [m];omega
  have zl : z.length=m := by simp [z,List.length_take,Nat.min_eq_left mw]
  have by' : Nat.size B ≤ Nat.size Y := Nat.size_le.mpr
    (cap.trans_lt (Nat.size_le.mp (le_rfl : Nat.size Y ≤ Nat.size Y)))
  have mY : m ≤ Nat.size Y/24 := by dsimp [m];omega
  have hlow := (word_length g z).1
  rw [zl] at hlow
  have full : (head g z).length=15+(z.flatMap g.block).length := by simp [head,g.start_length]
  have exponent : Nat.size B ≤ (head g z).length+(5*(Nat.size Y/24)+71) := by dsimp [m] at *;omega
  have bcap := (Nat.size_le.mp (le_rfl : Nat.size B ≤ Nat.size B)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) exponent)
  have quotient : B / 2^(head g z).length < 2^(5*(Nat.size Y/24)+71) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [pow_add,Nat.mul_comm] at bcap
  have wordEq : head g w=head g z ++ (w.drop m).flatMap g.block := by
    dsimp only [head,z]
    rw [List.append_assoc,←List.flatMap_append,List.take_append_drop]
  rw [wordEq] at run
  obtain ⟨y,start,_⟩ := (path_append_iff ..).mp run
  exact ⟨z,zl ▸ mY,quotient,y,start⟩

/-- The numerator is uniform over the initial and two block words and
their arbitrary positive integral realizations. -/
theorem finite_count (g : Grammar) (Y : ℕ) :
    (upTo (ShortPath g) Y).card ≤ 2^(6*(Nat.size Y/24)+72) := by
  classical
  have find (B : ℕ) (inRange : B ≤ Y) (h : ShortPath g B) := address inRange h
  choose! word len high x run using find
  let quotient (B : ℕ) := B / 2^(head g (word B)).length
  let k:=Nat.size Y/24
  have cnt : (upTo (ShortPath g) Y).card ≤
      ((Finset.range (2^(k+1))) ×ˢ (Finset.range (2^(5*k+71)))).card := by
    apply Finset.card_le_card_of_injOn (fun B => (encode (word B),quotient B))
    · intro B mem
      obtain ⟨rng,yes⟩ := Finset.mem_filter.mp mem
      have by' := (Finset.mem_Icc.mp rng).2
      have lo := (encoded (word B)).2
      have max := len B by' yes
      exact Finset.mk_mem_product (Finset.mem_range.mpr (lo.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k];omega))))
        (Finset.mem_range.mpr (high B by' yes))
    · intro B mem D mem' eq
      obtain ⟨rng,b⟩ := Finset.mem_filter.mp mem
      obtain ⟨rng',d⟩ := Finset.mem_filter.mp mem'
      have ws : word B=word D := encode_injective (congrArg Prod.fst eq)
      have quot : quotient B=quotient D := congrArg Prod.snd eq
      have left := run B (Finset.mem_Icc.mp rng).2 b
      have right := run D (Finset.mem_Icc.mp rng').2 d
      dsimp only [quotient] at quot
      rw [ws] at left quot
      have bits := congr_path left right
      have re : B%2^(head g (word D)).length=D%2^(head g (word D)).length := bits
      calc B = B%2^(head g (word D)).length+2^(head g (word D)).length*(B/2^(head g (word D)).length) :=
               (Nat.mod_add_div ..).symm
        _ = D := by rw [re,quot,Nat.mod_add_div]
  rw [Finset.card_product,Finset.card_range,Finset.card_range,←pow_add] at cnt
  simpa only [show k+1+(5*k+71)=6*(Nat.size Y/24)+72 by dsimp [k];omega] using cnt

/-- Uniform zero relative share, with an explicit threshold for every
integer multiplier K at the original positive sparse denominator. -/
theorem negligible (K Y : ℕ) (large : 2^(197+256*(K+40)) ≤ Y) (g : Grammar) :
    K*(upTo (ShortPath g) Y).card ≤ (upTo S Y).card := by
  have yp : 0 < Y := (by positivity : 0 < (2:ℕ)^(197+256*(K+40))).trans_le large
  have l := (Nat.le_log2 yp.ne').mpr large
  have sy : Nat.size Y ≤ Y.log2+1 := Nat.size_le.mpr ((Nat.log2_lt yp.ne').mp (Nat.lt_succ_self _))
  have cap : K+ (6*(Nat.size Y/24)+72) ≤ 94*((Y.log2-197)/256) := by omega
  have bound := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=K))) (finite_count g Y)
  rw [←pow_add] at bound
  have help := Nat.pow_le_pow_right (by decide : 0 < 2) cap
  exact (bound.trans help).trans (SparseOriginalCountGrowth.physical_lower Y
    ((Nat.le_log2 yp.ne').mp (by omega)))

#print axioms finite_count
#print axioms negligible
end CollatzConjecture.ShortPairedMeetingWords
