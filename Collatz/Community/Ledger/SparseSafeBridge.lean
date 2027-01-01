import Collatz.Community.Ledger.SparseLinearPurchase

/-! # Safe bridge horizon transport: `oorWitness` to the helper, and `Paid` for the buyer

Part lean-9e526291c378, Theorem 1 of n-e5bbfe3c23 / n-307fda89c7. Buyer `B = buyer k`, helper
`c = buyer v` with `0 < v`. A *safe bridge* of length `τ` is `T^τ(9c-1) = X k = 9B-1` with every
node before the hit `≥ 4c-1`. No tower or ternary shape is assumed.

* `oor_transport`: safe bridge + `v ≤ k` + `oorWitness B` ⟹ `oorWitness c`. Steps `< 2` come from
  `source`, steps `2 … τ+1` from the bridge, and the rest from the `oorWitness B` path. Because
  `size(4c-1) ≤ size(4B-1)`, no extra margin over `τ` is needed for the transport.
* `safe_bridge_paid`: if also `v < k`, `Small B`, and `c` has a contact at most `B/196609`, then
  `oorWitness c`, `S c`, `S B`, `V c = c < B = V B` and `Paid B`. `Paid c` is not used.
* `safe_bridge_paid_phase`: the lower cash follows from `2^77 ∣ tower k` and `2^77 ∣ tower v`.

`SparseGateSplice.gate_splice` is the case `τ = p+q+4` with the tower/ternary bridge.
-/

namespace CollatzConjecture.SparseSafeBridge
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGate881 (support)

set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

variable {k v τ : ℕ}

theorem oor_transport (vp : 0 < v) (vk : v ≤ k)
    (hit : shortcutStep^[τ] (9*buyer v-1) = X k)
    (safe : ∀ j < τ, 4*buyer v-1 ≤ shortcutStep^[j] (9*buyer v-1))
    (mem : oorWitness (buyer k)) : oorWitness (buyer v) := by
  obtain ⟨r, form, hit0, safe0⟩ := mem
  have sh : S0 v = 615+576*(v-1) := by unfold S0 buyer; omega
  have rel : S0 v ≤ 615+576*r := by
    have f := form
    unfold buyer at f
    unfold S0 buyer
    omega
  refine ⟨v-1, by unfold buyer; omega, by rw [←sh]; exact (source v).1, ?_⟩
  rw [←sh]
  intro j hi
  by_cases a : j < 2
  · exact (source v).2.2 j (by omega)
  by_cases c : j < τ+2
  · rw [show j = j-2+2 by omega, iterate_add_apply, (source v).1]
    exact safe _ (by omega)
  have sl : (S0 v).size ≤ (615+576*r).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe0 (j-(τ+2)+2) (by omega))
  rw [iterate_add_apply, hit0] at orig
  rw [show j = j-(τ+2)+(τ+2) by omega, iterate_add_apply, iterate_add_apply shortcutStep τ 2,
    (source v).1, hit]
  exact orig

theorem safe_bridge_paid (vp : 0 < v) (vk : v < k)
    (hit : shortcutStep^[τ] (9*buyer v-1) = X k)
    (safe : ∀ j < τ, 4*buyer v-1 ≤ shortcutStep^[j] (9*buyer v-1))
    (mem : oorWitness (buyer k)) (cashB : Small (buyer k))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer k) :
    oorWitness (buyer v) ∧ S (buyer v) ∧ S (buyer k) ∧
      V (buyer v) = buyer v ∧ V (buyer k) = buyer k ∧ buyer v < buyer k ∧ Paid (buyer k) := by
  have memc := oor_transport vp vk.le hit safe mem
  have sk := support mem
  have sv := support memc
  have vc : V (buyer v) = buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sv
  have vb : V (buyer k) = buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sk
  have lt : buyer v < buyer k := by unfold buyer; omega
  refine ⟨memc, sv, sk, vc, vb, lt, ?_⟩
  intro P inv below
  obtain ⟨i, ip, ic⟩ := cashB
  obtain ⟨j, jp, jc⟩ := cashC
  have gate := below (buyer v) (by unfold buyer; omega) (by unfold buyer; omega)
    (by rw [vc, vb]; exact lt)
  have cash : ∀ x, 0 < x → 196609*x ≤ buyer k → (P x ↔ P 1) := by
    intro x xp c
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (c.trans_eq vb.symm)
  have left := (label_iterate inv i (buyer k)).trans (cash _ ip ic)
  have right := (label_iterate inv j (buyer v)).trans (cash _ jp jc)
  have arm := label_iterate inv τ (9*buyer v-1)
  rw [hit] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

theorem safe_bridge_paid_phase (vp : 0 < v) (vk : v < k)
    (hit : shortcutStep^[τ] (9*buyer v-1) = X k)
    (safe : ∀ j < τ, 4*buyer v-1 ≤ shortcutStep^[j] (9*buyer v-1))
    (mem : oorWitness (buyer k)) (phaseB : 2^77 ∣ tower k) (phaseC : 2^77 ∣ tower v) :
    oorWitness (buyer v) ∧ S (buyer v) ∧ S (buyer k) ∧
      V (buyer v) = buyer v ∧ V (buyer k) = buyer k ∧ buyer v < buyer k ∧ Paid (buyer k) := by
  obtain ⟨j, jp, jc⟩ := SparseMixedPhase.deep phaseC
  have lt : buyer v < buyer k := by unfold buyer; omega
  exact safe_bridge_paid vp vk hit safe mem (SparseMixedPhase.deep phaseB) ⟨j, jp, jc.trans lt.le⟩

#print axioms oor_transport
#print axioms safe_bridge_paid
#print axioms safe_bridge_paid_phase
end CollatzConjecture.SparseSafeBridge
