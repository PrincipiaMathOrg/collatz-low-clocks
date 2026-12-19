import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.OneFamilyResidual

/-! # Phase steering union certificate (conditional): safe gate landings pay Step on `A ∩ Ph`

Family: tripling OneFamily sparse set `TriplingMersenneSupport.S` at the one-family rank
`OneFamilyChainEndToEnd.V` (`c` on `S`, `9 * 196609 * c` off `S`). This file is the generic
payment step behind `OneFamilyStepBridge.height11_stepOn`: a checked ternary certificate
(`OneFamilyTernaryGateReturn.run`) whose gates all land safely in `S` strictly below the
parent is paid in full by the sparse `TriplingAgreementBelowWith V P B` at that parent, via
`labels_of_sparse_below` (labels with `196609 * x ≤ B`) and `q_of_sparse_below` (comparisons
at sparse parents below `B`). Hence, for abstract predicates `A` and `Ph` parametrizing one
certificate progression, `OneFamilyResidual.StepOn (fun B => A B ∧ Ph B)` follows from the
certificate check, the progression parametrization, and the safe-landing hypothesis
`SafeGates` at every cofactor.

`SafeGates` is the BR-phase landing interface, stated as an explicit hypothesis and NOT
proved here: every gate the certificate actually uses (`Move.down`/`Move.up` in the move
list) lies in `S` and strictly below `B = 10 + 144 * val k t`. The concrete predicates `A`
and `Ph`, a concrete certificate beyond the landed height-11/12 patterns, and any proof of
`SafeGates` are missing interfaces; see the part note. Nothing about `S` membership is
proved here. -/

namespace CollatzConjecture.OneFamilyPhaseSteeringCriterion

/-- Safe landing at cofactor `t`: every gate used by the certificate lands in the sparse
set strictly below the parent `B = 10 + 144 * val k t`. This is the BR-phase hypothesis. -/
def SafeGates (k : ℕ × ℕ) (ms : List OneFamilyTernaryGateReturn.Move) (t : ℕ) : Prop :=
  ∀ j : ℕ × ℕ,
    (OneFamilyTernaryGateReturn.Move.down j ∈ ms ∨
      OneFamilyTernaryGateReturn.Move.up j ∈ ms) →
    TriplingMersenneSupport.S (10 + 144 * OneFamilyTernaryGateReturn.val j t) ∧
    (10 + 144 * OneFamilyTernaryGateReturn.val j t) <
      10 + 144 * OneFamilyTernaryGateReturn.val k t

/-- **Safe-landing criterion.** A checked certificate from `B` to `9 * B - 1` whose gates
land safely in `S` below `B` proves `Q P B` from the sparse Below at `B` alone. -/
theorem q_of_safe_gates {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ × ℕ) (ms : List OneFamilyTernaryGateReturn.Move)
    (hrun : OneFamilyTernaryGateReturn.run k ms
      (OneFamilyTernaryGateReturn.gateLo k) =
        some (OneFamilyTernaryGateReturn.gateHi k))
    (t : ℕ)
    (hB : TriplingMersenneSupport.S (10 + 144 * OneFamilyTernaryGateReturn.val k t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P
      (10 + 144 * OneFamilyTernaryGateReturn.val k t))
    (safe : SafeGates k ms t) :
    P (10 + 144 * OneFamilyTernaryGateReturn.val k t) ↔
      P (9 * (10 + 144 * OneFamilyTernaryGateReturn.val k t) - 1) := by
  refine OneFamilyStepBridge.q_of_cert_at hp k ms hrun t ?_ ?_
  · intro x px paid
    exact OneFamilyStepBridge.labels_of_sparse_below hp hB below px paid
  · intro j hj
    obtain ⟨hSj, hlt⟩ := safe j hj
    exact OneFamilyStepBridge.q_of_sparse_below hB hSj hlt below

/-- **Step on `A ∩ Ph`.** If `A B ∧ Ph B` always puts `B` on the certificate progression
`k` and every gate lands safely (`SafeGates`, the BR-phase hypothesis), then Step holds on
`A ∩ Ph` at the one-family rank. -/
theorem stepOn_safe {A Ph : ℕ → Prop} {k : ℕ × ℕ}
    {ms : List OneFamilyTernaryGateReturn.Move}
    (hrun : OneFamilyTernaryGateReturn.run k ms
      (OneFamilyTernaryGateReturn.gateLo k) =
        some (OneFamilyTernaryGateReturn.gateHi k))
    (hprog : ∀ B : ℕ, A B → Ph B →
      ∃ t, B = 10 + 144 * OneFamilyTernaryGateReturn.val k t)
    (bridge : ∀ t : ℕ, SafeGates k ms t) :
    OneFamilyResidual.StepOn (fun B => A B ∧ Ph B) := by
  intro P hp B _pB hS hAP below
  obtain ⟨t, rfl⟩ := hprog B hAP.1 hAP.2
  exact q_of_safe_gates hp k ms hrun t hS below (bridge t)

/-- **Official form.** With the complement of `A ∩ Ph` covered (`off`), the safe-landing
criterion gives Step on `S`, hence, with the landed root (`paperRoot`), the official
Collatz statement by `OneFamilyPaperSourceRule.official_of_stepOnS`. -/
theorem official_of_safe {A Ph : ℕ → Prop} {k : ℕ × ℕ}
    {ms : List OneFamilyTernaryGateReturn.Move}
    (hrun : OneFamilyTernaryGateReturn.run k ms
      (OneFamilyTernaryGateReturn.gateLo k) =
        some (OneFamilyTernaryGateReturn.gateHi k))
    (hprog : ∀ B : ℕ, A B → Ph B →
      ∃ t, B = 10 + 144 * OneFamilyTernaryGateReturn.val k t)
    (bridge : ∀ t : ℕ, SafeGates k ms t)
    (off : OneFamilyResidual.StepOn (fun c => ¬ (A c ∧ Ph c)))
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  OneFamilyPaperSourceRule.official_of_stepOnS
    (OneFamilyResidual.stepOnS_of_residual off (stepOn_safe hrun hprog bridge)) n hn

#print axioms q_of_safe_gates
#print axioms stepOn_safe
#print axioms official_of_safe

end CollatzConjecture.OneFamilyPhaseSteeringCriterion
