import Collatz.Community.Ledger.SparseLinearPurchase

/-! # General gate splice: `oorWitness` transports to the helper, and `Paid` for the buyer

Part lean-56d0c9c26d16 (delegating note n-cf7e167c92). This generalizes `SparseLinearGate.Link.preserve` and
`SparseLinearPurchase.paid` from the `Link`/`Clock` construction to explicit hypotheses:
buyer `B = buyer k = 10+144k`, helper `c = buyer v` with `0 < v < k`,
`2^q*w = tower v`, `3^(q+2)*w = z+1`, a bridge word `T^p z = X k = 9B-1` whose nodes before the
hit stay `≥ 4c-1`, and `oorWitness B`.

* `oor_transport`: `oorWitness c`. The first `q+6` steps come from `source`/`ascent`, the next
  `p` from the safe word, and the rest from the original `oorWitness B` path.
* `gate_splice`: with lower cash at both ends (`Small B`, and a contact of `c` at most `B/196609`),
  we get `oorWitness c`, `S c`, `S B`, `V c = c < B = V B` and `Paid B`. `Paid c` is not used.
* `gate_splice_phase`: the lower cash follows from `2^77 ∣ tower k` and `2^77 ∣ tower v`
  (`SparseMixedPhase.deep`).
-/

namespace CollatzConjecture.SparseGateSplice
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

variable {k v q w z p : ℕ}

theorem w_pos (tern : 3^(q+2)*w = z+1) : 0 < w := by
  by_contra! a
  rw [show w = 0 by omega, mul_zero] at tern
  omega

theorem ascent (bin : 2^q*w = tower v) (tern : 3^(q+2)*w = z+1) :
    shortcutStep^[q+2] (4*tower v-1) = z ∧
    ∀ i ≤ q+2, S0 v ≤ shortcutStep^[i] (4*tower v-1) := by
  have pos := w_pos tern
  have e : 4*tower v = 2^(q+2)*w := by rw [←bin, pow_add]; ring
  rw [e]
  constructor
  · rw [TriplingSparseWitness.tower _ _ pos, tern, Nat.add_sub_cancel]
  intro j hi
  rw [TriplingSparseWitness.tower_prefix _ _ _ hi pos]
  have lt := Nat.mul_le_mul_right (2^(q+2-j)*w) (Nat.pow_le_pow_left (by decide : 2≤3) j)
  rw [←mul_assoc, ←pow_add, Nat.add_sub_of_le hi, ←e] at lt
  unfold S0 buyer; unfold tower at lt; omega

theorem bridge (bin : 2^q*w = tower v) (tern : 3^(q+2)*w = z+1)
    (hit : shortcutStep^[p] z = X k) :
    shortcutStep^[p+(q+4)] (9*buyer v-1) = X k := by
  rw [show q+4 = q+2+2 by omega, iterate_add_apply, iterate_add_apply shortcutStep (q+2) 2,
    (source v).2.1, (ascent bin tern).1, hit]

theorem oor_transport (vp : 0 < v) (vk : v ≤ k) (bin : 2^q*w = tower v)
    (tern : 3^(q+2)*w = z+1) (hit : shortcutStep^[p] z = X k)
    (safe : ∀ j < p, 4*buyer v-1 ≤ shortcutStep^[j] z) (mem : oorWitness (buyer k)) :
    oorWitness (buyer v) := by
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
  by_cases a : j < 4
  · exact (source v).2.2 j a
  have four : shortcutStep^[4] (S0 v) = 4*tower v-1 := by
    rw [show 4 = 2+2 by decide, iterate_add_apply, (source v).1, (source v).2.1]
  by_cases b : j ≤ q+6
  · rw [show j = j-4+4 by omega, iterate_add_apply, four]
    exact (ascent bin tern).2 _ (by omega)
  have six : shortcutStep^[q+6] (S0 v) = z := by
    rw [show q+6 = q+2+4 by omega, iterate_add_apply, four, (ascent bin tern).1]
  by_cases c : j < p+(q+6)
  · rw [show j = j-(q+6)+(q+6) by omega, iterate_add_apply, six]
    exact safe _ (by omega)
  have sl : (S0 v).size ≤ (615+576*r).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe0 (j-(p+(q+6))+2) (by omega))
  rw [iterate_add_apply, hit0] at orig
  rw [show j = j-(p+(q+6))+(p+(q+4)+2) by omega, iterate_add_apply,
    iterate_add_apply shortcutStep (p+(q+4)) 2, (source v).1, bridge bin tern hit]
  exact orig

theorem gate_splice (vp : 0 < v) (vk : v < k) (bin : 2^q*w = tower v)
    (tern : 3^(q+2)*w = z+1) (hit : shortcutStep^[p] z = X k)
    (safe : ∀ j < p, 4*buyer v-1 ≤ shortcutStep^[j] z) (mem : oorWitness (buyer k))
    (cashB : Small (buyer k))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer k) :
    oorWitness (buyer v) ∧ S (buyer v) ∧ S (buyer k) ∧
      V (buyer v) = buyer v ∧ V (buyer k) = buyer k ∧ buyer v < buyer k ∧ Paid (buyer k) := by
  have memc := oor_transport vp vk.le bin tern hit safe mem
  have sk := support mem
  have sv := support memc
  have vc : V (buyer v) = buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sv
  have vb : V (buyer k) = buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sk
  have lt : buyer v < buyer k := by unfold buyer; omega
  refine ⟨memc, sv, sk, vc, vb, lt, ?_⟩
  intro P inv below
  obtain ⟨i, ip, ic⟩ := cashB
  obtain ⟨j, jp, jc⟩ := cashC
  have gate := below (buyer v) (by unfold buyer; omega) (by unfold buyer; omega) (by rw [vc, vb]; exact lt)
  have cash : ∀ x, 0 < x → 196609*x ≤ buyer k → (P x ↔ P 1) := by
    intro x xp c
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (c.trans_eq vb.symm)
  have left := (label_iterate inv i (buyer k)).trans (cash _ ip ic)
  have right := (label_iterate inv j (buyer v)).trans (cash _ jp jc)
  have arm := label_iterate inv (p+(q+4)) (9*buyer v-1)
  rw [bridge bin tern hit] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

theorem gate_splice_phase (vp : 0 < v) (vk : v < k) (bin : 2^q*w = tower v)
    (tern : 3^(q+2)*w = z+1) (hit : shortcutStep^[p] z = X k)
    (safe : ∀ j < p, 4*buyer v-1 ≤ shortcutStep^[j] z) (mem : oorWitness (buyer k))
    (phaseB : 2^77 ∣ tower k) (phaseC : 2^77 ∣ tower v) :
    oorWitness (buyer v) ∧ S (buyer v) ∧ S (buyer k) ∧
      V (buyer v) = buyer v ∧ V (buyer k) = buyer k ∧ buyer v < buyer k ∧ Paid (buyer k) := by
  obtain ⟨j, jp, jc⟩ := SparseMixedPhase.deep phaseC
  have lt : buyer v < buyer k := by unfold buyer; omega
  exact gate_splice vp vk bin tern hit safe mem (SparseMixedPhase.deep phaseB)
    ⟨j, jp, jc.trans lt.le⟩

#print axioms oor_transport
#print axioms gate_splice
#print axioms gate_splice_phase
end CollatzConjecture.SparseGateSplice
