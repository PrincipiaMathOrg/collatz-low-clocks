import Collatz.Community.Ledger.OriginalAffineCommonMeeting
import Collatz.Community.Ledger.OriginalCommonFactorPairReturn

/-! # A common smaller original pair inside every arithmetic progression

Four ordinary trajectories can be forced to have a single common state.
The child lies on the row-zero profile and has strictly smaller paper
rank even when its source-survival status is unknown.
-/
namespace CollatzConjecture.OriginalArithmeticCommonDonor

open Function
open OriginalAffineCommonMeeting (Ray)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSinglePairReduction (upper)
open OneFamilyChainEndToEnd (V)
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 250000

def fee (F : ℕ) := max F (tariff+1)
def lead (F H : ℕ) := H+((fee F).log2+1)
def origin (b M F : ℕ) := b+M*(10*fee F+1)
def parent (b M F H n : ℕ) := origin b M F+2^(lead F H)*((144*M)*n)
def child (M n : ℕ) := 10+(144*M)*n

/-- A fixed clock and subprogression work for every value of t. -/
theorem cylinder (b M F H : ℕ) (mp : 0<M) : ∃ j c : ℕ,∀ t : ℕ,
    let n:=c+2^j*t
    let B:=parent b M F H n
    let C:=child M n
    B ≡ b [MOD M] ∧ C%144=10 ∧ F*C≤B ∧ V C<V B ∧ H≤lead F H ∧
    T^[j+lead F H] B=T^[j] C ∧ T^[j+lead F H] (upper B)=T^[j] C ∧ T^[j] (upper C)=T^[j] C := by
  let R:=144*M
  let h:=lead F H
  let a:=origin b M F
  let L : Ray:=⟨T^[h] a,shortcutOddCount h a⟩
  let U : Ray:=⟨T^[h] (upper a),2+shortcutOddCount h (upper a)⟩
  let C : Ray:=⟨10,0⟩
  let D : Ray:=⟨89,2⟩
  have rp : 0<R := Nat.mul_pos (by decide) mp
  obtain ⟨j,c,all⟩:=OriginalAffineCommonMeeting.common R rp C [L,U,D]
  have firstFee : 10*fee F ≤ a := calc
    _ ≤ 10*fee F+1 := Nat.le_succ _
    _ ≤ M*(10*fee F+1) := Nat.le_mul_of_pos_left _ mp
    _ ≤ _ := Nat.le_add_left ..
  have ap : 0<a := Nat.add_pos_right _ (Nat.mul_pos mp (Nat.succ_pos _))
  have factor : fee F ≤ 2^h :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  refine ⟨j,c,?_⟩
  intro t
  let n:=c+2^j*t
  let B:=parent b M F H n
  let Z:=child M n
  change B ≡ b [MOD M] ∧ Z%144=10 ∧ F*Z≤B ∧ V Z<V B ∧ H≤h ∧ _
  have price : fee F*Z ≤ B := calc
    _ = 10*fee F+fee F*(R*n) := by dsimp only [Z,child,R];ring
    _ ≤ _ := Nat.add_le_add firstFee (Nat.mul_le_mul_right (R*n) factor)
  have phase : B ≡ b [MOD M] := by
    change b+M*(10*fee F+1)+2^h*((144*M)*n) ≡ b [MOD M]
    rw [show b+M*(10*fee F+1)+2^h*((144*M)*n)=b+M*(10*fee F+1+2^h*(144*n)) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have profile : Z%144=10 := by
    change (10+(144*M)*n)%144=10
    rw [Nat.mul_assoc];exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl 10)
  have zp : 0<Z := Nat.add_pos_left (by decide : 0<10) _
  have rank : V Z<V B := (rank_bounds Z).2.trans_lt
    ((Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self tariff).trans_le (le_max_right ..)) zp).trans_le
      (price.trans (rank_bounds B).1))
  have left : T^[h] B=L.val R n := by
    change T^[h] (a+2^h*(R*n))=T^[h] a+(R*3^(shortcutOddCount h a))*n
    rw [shortcutIterate_add_pow,shortcutSlope_eq_three_pow];ring
  have high : T^[h] (upper B)=U.val R n := by
    have pa : 0<9*a := Nat.mul_pos (by decide) ap
    have form : upper B=upper a+2^h*(9*(R*n)) := by
      change 9*(a+2^h*(R*n))-1=9*a-1+2^h*(9*(R*n))
      rw [Nat.mul_add,show 9*(2^h*(R*n))=2^h*(9*(R*n)) by ring];omega
    rw [form,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    dsimp only [U,Ray.val]
    rw [pow_add];ring
  have lowChild : C.val R n=Z := by simp only [C,Ray.val,pow_zero,Nat.mul_one];rfl
  have highChild : D.val R n=upper Z := by
    change 89+(R*3^2)*n=9*(10+R*n)-1
    rw [Nat.mul_add 9 10 (R*n),show (R*3^2)*n=9*(R*n) by ring];omega
  have l:=all t L (by simp)
  have u:=all t U (by simp)
  have d:=all t D (by simp)
  change T^[j] (L.val R n)=T^[j] (C.val R n) at l
  change T^[j] (U.val R n)=T^[j] (C.val R n) at u
  change T^[j] (D.val R n)=T^[j] (C.val R n) at d
  rw [lowChild] at l u d
  rw [highChild] at d
  refine ⟨phase,profile,(Nat.mul_le_mul_right Z (le_max_left ..)).trans price,rank,Nat.le_add_right ..,?_,?_,d⟩
  · change T^[j+h] B=_
    rw [iterate_add_apply,left];exact l
  · change T^[j+h] (upper B)=_
    rw [iterate_add_apply,high];exact u

#print axioms cylinder
end CollatzConjecture.OriginalArithmeticCommonDonor
