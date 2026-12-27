import Collatz.Community.Ledger.OneFamilySparseQ2Residual

/-! Two original Sparse ports are paid by one named ray-29 donor on a binary
progression of request 2. Retention is assumed on the general cofactor. -/

namespace CollatzConjecture.OneFamilySparseSignedShellPurchase

open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (Q)

def buyer (v : ℕ) : ℕ := 1240814209289534945403850 + (9 * 2^599) * v
def donor (v : ℕ) : ℕ := 10775653397183890 + (3^240 * 2^195) * v

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

theorem request_and_ray (v : ℕ) :
    buyer v = TriplingOneFamilySparseRequests.parent OneFamilySparseQ2Guard.originalRay
        (8414809904578551874 + 2^585 * v) ∧
    donor v = 5004055690642 + 2972033482752 * (3624 + (3^229 * 2^171) * v) := by
  change 1240814209289534945403850 + (9 * 2^599) * v =
    271306 + 147456 * (8414809904578551874 + 2^585 * v) ∧ _
  unfold donor
  constructor <;> omega

private theorem parallel_words (h k a b p q v : ℕ)
    (head : shortcutStep^[h] a = shortcutStep^[k] b)
    (slope : shortcutSlope h a * p = shortcutSlope k b * q) :
    shortcutStep^[h] (a + 2^h * (p * v)) = shortcutStep^[k] (b + 2^k * (q * v)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, head, ← Nat.mul_assoc,
    slope, Nat.mul_assoc]

theorem lower_contact (v : ℕ) :
    shortcutStep^[599] (buyer v) = shortcutStep^[195] (donor v) := by
  have buyer_form : buyer v = 1240814209289534945403850 + 2^599 * (9 * v) := by
    unfold buyer
    omega
  have donor_form : donor v = 10775653397183890 + 2^195 * (3^240 * v) := by
    unfold donor
    omega
  rw [buyer_form, donor_form]
  apply parallel_words <;> decide +kernel

theorem upper_contact (v : ℕ) :
    shortcutStep^[512] (9 * buyer v - 1) = shortcutStep^[108] (9 * donor v - 1) := by
  have buyer_form : 9 * buyer v - 1 = 11167327883605814508634649 +
      2^512 * ((81 * 2^87) * v) := by
    unfold buyer
    omega
  have donor_form : 9 * donor v - 1 = 96980880574655009 +
      2^108 * ((9 * 3^240 * 2^87) * v) := by
    unfold donor
    omega
  rw [buyer_form, donor_form]
  apply parallel_words <;> decide +kernel

theorem original_prices (v : ℕ) (retained : TriplingMersenneSupport.S (buyer v)) :
    V (buyer v) = buyer v ∧ V (donor v) = 9 * 196609 * donor v ∧
    65 * V (donor v) < V (buyer v) := by
  have hd : donor v % 144 = 82 := by unfold donor; omega
  have outside : ¬ TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests (donor v) = true := by
    intro member
    have := TriplingOneFamilySparseRequests.sparse_profile member
    omega
  have src : V (buyer v) = buyer v := TriplingOneFamilySparseRequests.rank_at_sparse retained
  have dst : V (donor v) = 9 * 196609 * donor v := by
    simp only [V, TriplingOneFamilySparseRequests.rank, ite_eq_right outside]
  refine ⟨src, dst, ?_⟩
  rw [src, dst]
  unfold buyer donor
  omega

theorem comparison_iff (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P (buyer v) ↔ Q P (donor v) := by
  have labels (h k x z : ℕ) (meet : shortcutStep^[h] x = shortcutStep^[k] z) : P x ↔ P z :=
    (label_iterate inv h x).trans ((Iff.of_eq (congrArg P meet)).trans (label_iterate inv k z).symm)
  have first := labels 599 195 (buyer v) (donor v) (lower_contact v)
  have second := labels 512 108 (9 * buyer v - 1) (9 * donor v - 1) (upper_contact v)
  exact ⟨fun q => first.symm.trans (q.trans second), fun q => first.trans (q.trans second.symm)⟩

theorem purchase (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (retained : TriplingMersenneSupport.S (buyer v))
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) := by
  have prices := (original_prices v retained).2.2
  apply (comparison_iff v inv).mpr
  exact below (donor v) (by unfold donor; omega) (by unfold donor; omega) (by omega)

theorem residual_step : OneFamilyResidual.StepOn
    (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ∃ v, B = buyer v) := by
  intro P inv B _ retained witnesses below
  obtain ⟨v, rfl⟩ := witnesses.2
  exact purchase v inv retained below

theorem base_retained : TriplingMersenneSupport.S (buyer 0) := by
  change TriplingOneFamilySparseRequests.sparse Nat.size TriplingMersenneSupport.paperRequests
    (TriplingOneFamilySparseRequests.parent OneFamilySparseQ2Guard.originalRay 8414809904578551874) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request OneFamilySparseQ2Guard.original_ray_mem
      (by decide +kernel) (by decide +kernel)
  decide +kernel

-- The landed parent's pruning lemmas are private. Recheck their proof bodies
-- here against the public search and residual definitions.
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


private abbrev baseBuyer : ℕ := 1240814209289534945403850

set_option maxRecDepth 65536 in
private theorem lower_inverse_miss : TriplingShortAncestorResidual.search baseBuyer 81 baseBuyer = false := by
  rw [← pruned_eq]
  decide +kernel

set_option maxRecDepth 65536 in
/-- At the least cofactor the original fourth residual really holds. -/
theorem base_residual : TriplingFullHorizonResidual.Residual4 (buyer 0) := by
  change TriplingFullHorizonResidual.Residual4 baseBuyer
  apply reject_lower (c := baseBuyer) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show TriplingSymmetricResidual.clock baseBuyer = 81 by decide +kernel]
    exact lower_inverse_miss
  · rw [show baseBuyer.log2 + 1 = 81 by decide +kernel]
    exact lower_inverse_miss

end CollatzConjecture.OneFamilySparseSignedShellPurchase
