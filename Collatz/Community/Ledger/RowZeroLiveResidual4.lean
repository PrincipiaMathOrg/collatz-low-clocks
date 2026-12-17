import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! The row-0 source is two steps before the upper arm. Liveness throughout
the source's bit-length horizon rules out every forward purchase on that arm.
The two remaining upper purchase tests therefore suffice to force membership
in the existing full-horizon residual. -/
namespace CollatzConjecture.RowZeroLiveResidual4

open Function ResistantTwoBlockNative TriplingShortAncestorResidual
open TriplingExactWordDecision TriplingSymmetricResidual TriplingFullHorizonResidual

theorem upper_two_steps {B t : ℕ} (row : B = 154 + 144*t) :
    shortcutStep^[2] (4*B-1) = 9*B-1 := by
  change shortcutStep (shortcutStep (4*B-1)) = _
  have first : shortcutStep (4*B-1) = 6*B-1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [first, shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem source_horizon {B t : ℕ} (row : B = 154 + 144*t) :
    B.log2+3 ≤ (4*B-1).size := by
  have bp : B ≠ 0 := by omega
  have L : 2 ≤ B.log2 := (Nat.le_log2 bp).mpr (by norm_num; omega)
  have hpow : 2^B.log2 ≤ B := (Nat.le_log2 bp).mp (le_refl _)
  have dv : 4 ∣ 2^B.log2 := Nat.pow_dvd_pow 2 L
  have strict : 2^B.log2 < B := by omega
  have lower : 2^(B.log2+2) ≤ 4*B-1 := by
    rw [pow_add]
    norm_num
    omega
  exact Nat.lt_size.mpr lower

theorem source_size {B t : ℕ} (row : B = 154 + 144*t) :
    (4*B-1).size = B.log2+3 := by
  apply Nat.le_antisymm _ (source_horizon row)
  apply Nat.size_le.mpr
  have bp : B ≠ 0 := by omega
  have small : B < 2^(B.log2+1) := by
    by_contra! h
    have := (Nat.le_log2 bp).mpr h
    omega
  rw [show B.log2+3 = (B.log2+1)+2 by omega, pow_add]
  norm_num
  omega

theorem forward_upper_false {B t : ℕ} (row : B = 154 + 144*t)
    (live : ∀ i ≤ (4*B-1).size, 4*B-1 ≤ shortcutStep^[i] (4*B-1)) :
    forwardCheck B (9*B-1) = false := by
  cases e : forwardCheck B (9*B-1) with
  | false => rfl
  | true =>
    obtain ⟨i,hi,_,price⟩ := (forwardCheck_true ..).mp e
    have horizon := source_horizon row
    have nonfall := live (i+2) (by omega)
    rw [iterate_add_apply,upper_two_steps row] at nonfall
    omega

theorem residual_of_upper_misses {B t : ℕ} (row : B = 154 + 144*t)
    (live : ∀ i ≤ (4*B-1).size, 4*B-1 ≤ shortcutStep^[i] (4*B-1))
    (bankMiss : bank B (6*B-1) = false)
    (ancestorMiss : search B (B.log2+1) (9*B-1) = false) :
    Residual4 B := by
  have forwardMiss := forward_upper_false row live
  have shortMiss : shortAncestor B (9*B-1) = false := by
    cases e : shortAncestor B (9*B-1) with
    | false => rfl
    | true =>
      have hit := (search_iff B (B.log2+1) (9*B-1)).mpr ((shortAncestor_iff ..).mp e)
      simp_all
  have clockMiss : search B (clock B) (9*B-1) = false := by
    cases e : search B (clock B) (9*B-1) with
    | false => rfl
    | true =>
      obtain ⟨y,j,yp,paid,clk,path⟩ := (search_iff ..).mp e
      have hit := (search_iff B (B.log2+1) (9*B-1)).mpr
        ⟨y,j,yp,paid,clk.trans (min_le_left ..),path⟩
      simp_all
  have index : 10+144*(B/144) = B := by omega
  dsimp only [Residual4, test4, fullPair, test, pairSearch, extended, improved]
  simp only [index, forwardMiss, bankMiss, clockMiss, shortMiss, ancestorMiss, Bool.and_false,
    Bool.or_false]

end CollatzConjecture.RowZeroLiveResidual4
