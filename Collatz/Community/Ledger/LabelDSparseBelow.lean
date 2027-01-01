import Collatz.Community.Ledger.SparseMeetLocalization
import Collatz.Community.Ledger.StepOnSGateSplit

/-! # Per-label sparse Below from gates below (label D)

Part lean-68fd4eecac63, Lemma 1 of n-9c9b09ec7f (asked for by @mali; the divergence-gate
question of @svenullrich and @mali). This is `SparseMeetLocalization.below_aux` /
`below_of_meets` / `reach_below` with the earlier meetings `Meet c (9c-1)` replaced by the
per-label gates `P c ↔ P (9c-1)` at the earlier sparse parents `c < B`.

* `below_aux_of_gates`, `below_of_gates`: for `B` in `S` and a shortcut-invariant `P`, the gates of
  `P` at every sparse `0 < c < B` give the sparse Below
  `TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B`.
* `orbitBounded_below_of_D_gates`: for `P = StepOnSGateSplit.D`, under the same gates below `B`,
  every `y > 0` with `196609 * y ≤ B` has a bounded shortcut orbit.

This is a strength statement: it localizes the open divergence gate at `B` and proves no link. -/

namespace CollatzConjecture.LabelDSparseBelow

open TriplingOneFamilySparseRequests OriginalWalletGraph

theorem below_aux_of_gates {B : ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → (P c ↔ P (9*c-1))) :
    ∀ n, ∀ c, OneFamilyChainEndToEnd.V c = n → 0 < c → n < B → Q P c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc pc lt
    by_cases sc : TriplingMersenneSupport.S c
    · have Vc := V_sparse sc
      exact h c pc sc (by omega)
    · have below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P c := by
        intro c' pc' _ lt'
        exact ih (OneFamilyChainEndToEnd.V c') (by omega) c' rfl pc' (by omega)
      exact outside OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds hp pc (Bool.eq_false_iff.mpr sc) below

/-- **Per-label sparse Below from gates below.** -/
theorem below_of_gates {B : ℕ} (hB : TriplingMersenneSupport.S B)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → (P c ↔ P (9*c-1))) :
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B := by
  have VB := V_sparse hB
  intro c pc _ lt
  exact below_aux_of_gates hp h (OneFamilyChainEndToEnd.V c) c rfl pc (by omega)

/-- **Corollary (label D).** Under the divergence gates at the earlier sparse parents, every
`y > 0` with `196609 * y ≤ B` has a bounded shortcut orbit. -/
theorem orbitBounded_below_of_D_gates {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (h : ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B →
      (StepOnSGateSplit.D c ↔ StepOnSGateSplit.D (9*c-1)))
    (y : ℕ) (py : 0 < y) (cy : 196609*y ≤ B) : StepOnSGateSplit.OrbitBounded y := by
  have VB := V_sparse hB
  have e : StepOnSGateSplit.D y ↔ StepOnSGateSplit.D 1 :=
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds StepOnSGateSplit.D_step
      (below_of_gates hB StepOnSGateSplit.D_step h) py (le_of_le_of_eq cy VB.symm)
  by_contra hy
  exact (e.mp hy) StepOnSGateSplit.orbitBounded_one

#print axioms below_aux_of_gates
#print axioms below_of_gates
#print axioms orbitBounded_below_of_D_gates

end CollatzConjecture.LabelDSparseBelow
