import Collatz.Community.Ledger.OneFamilySparseQ2Guard

namespace CollatzConjecture.OneFamilySparseQ2Residual

open TriplingShortAncestorResidual (search)

private def bound (B : ℕ) : ℕ → ℕ
  | 0 => B / 196609
  | h+1 => (3*bound B h+1)/2

private theorem base_le (B h : ℕ) : B/196609 ≤ bound B h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [bound]; omega

private theorem far_empty (B h x : ℕ) (far : bound B h < x) : search B h x = false := by
  induction h generalizing x with
  | zero =>
    change decide (0 < x ∧ 196609*x ≤ B) = false
    change B/196609 < x at far
    simp only [decide_eq_false_iff_not]
    omega
  | succ h ih =>
    have cash := base_le B (h+1)
    have fee : decide (0 < x ∧ 196609*x ≤ B) = false := by
      simp only [decide_eq_false_iff_not]; omega
    change (decide (0 < x ∧ 196609*x ≤ B) || search B h (2*x) ||
      (decide (x%3=2) && search B h ((2*x-1)/3))) = false
    rw [bound] at far
    rw [fee, ih (2*x) (by omega)]
    by_cases ph : x%3=2
    · rw [ih ((2*x-1)/3) (by omega)]
      simp
    · simp [ph]

private theorem multiple_empty (B h x : ℕ) (phase : x%3=0) (expensive : B/196609<x) :
    search B h x = false := by
  have fee : decide (0 < x ∧ 196609*x ≤ B) = false := by
    simp only [decide_eq_false_iff_not]; omega
  induction h generalizing x with
  | zero => exact fee
  | succ h ih =>
    change (decide (0 < x ∧ 196609*x ≤ B) || search B h (2*x) ||
      (decide (x%3=2) && search B h ((2*x-1)/3))) = false
    rw [fee, ih (2*x) (by omega) (by omega) (by simp only [decide_eq_false_iff_not]; omega)]
    simp [phase]

private def pruned (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ 196609*x ≤ B)
  | h+1, x =>
    if bound B (h+1) < x ∨ (x%3=0 ∧ B/196609<x) then false
    else decide (0 < x ∧ 196609*x ≤ B) || pruned B h (2*x) ||
      (decide (x%3=2) && pruned B h ((2*x-1)/3))

private theorem pruned_eq (B h x : ℕ) : pruned B h x = search B h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [pruned]
    split
    next blocked =>
      rcases blocked with far | ⟨phase, fee⟩
      · exact (far_empty B (h+1) x far).symm
      · exact (multiple_empty B (h+1) x phase fee).symm
    next =>
      change (_ || _ || (_ && _)) = (_ || _ || (_ && _))
      rw [ih,ih]
      rfl


private abbrev B : ℕ := 1084498718525976148134372298

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem inverse_miss : search B 90 B = false := by
  rw [← pruned_eq]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem bank_miss : TriplingExactWordDecision.bank B B = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem forward_miss : ResistantTwoBlockNative.forwardCheck B B = false := by
  decide +kernel

private theorem reject_lower {k c : ℕ} (coordinate : 10+144*k=c)
    (fw : ResistantTwoBlockNative.forwardCheck c c = false)
    (bk : TriplingExactWordDecision.bank c c = false)
    (short : search c (TriplingSymmetricResidual.clock c) c = false)
    (full : search c (c.log2+1) c = false) :
    TriplingFullHorizonResidual.test4 k = false := by
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [coordinate, fw, bk, short, full, Bool.false_or, Bool.false_and]


theorem residual : TriplingFullHorizonResidual.Residual4 1084498718525976148134372298 := by
  apply reject_lower (c := B) (by decide +kernel) forward_miss bank_miss
  · rw [show TriplingSymmetricResidual.clock B=90 by decide +kernel]
    exact inverse_miss
  · rw [show B.log2+1=90 by decide +kernel]
    exact inverse_miss

end CollatzConjecture.OneFamilySparseQ2Residual
