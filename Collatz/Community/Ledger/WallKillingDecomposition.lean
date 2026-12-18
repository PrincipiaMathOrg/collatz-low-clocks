import Mathlib

/-!
Wall-killing structure + drift/selection decomposition
(lean-9d106c8d9798, source thinking-c c238 slice2 n-77df0cbfa9).

(a) Structural wall fact: with o2 >= o, op2 >= op (increments
nonnegative in the DP transition) and op >= o, headroom
o >= omin+1 makes both survival inequalities omin <= o2 and
omin <= op2 automatic; the only remaining killing channel is
the (op2-o2+3, e2) = (0,0) cell exclusion.  Contrapositive:
killing outside that exclusion requires o <= omin or op <= omin.
(b) Drift/selection identity for finite weighted states:
E_S[d+delta] - E[d] = E_S[delta] + (E_S[d] - E[d]), where E_S is
the w-weighted mean over the survival subset S.  Pure finite-sum
algebra; identification with the DP masses is an explicit
hypothesis, not asserted.
-/

namespace WallKillingDecomposition

open Finset

/-- Survival inequalities are automatic with headroom o >= omin+1
and op >= o, given nonnegative increments o <= o2, op <= op2. -/
theorem survival_inequalities_of_headroom
    (o op o2 op2 omin : ℤ)
    (ho : omin + 1 ≤ o) (hop : o ≤ op)
    (ho2 : o ≤ o2) (hop2 : op ≤ op2) :
    omin ≤ o2 ∧ omin ≤ op2 := by
  omega

/-- Full survival (inequalities + not the (0,0) cell exclusion)
under headroom, assuming the exclusion does not hold. -/
theorem survival_of_headroom
    (o op o2 op2 omin e2 : ℤ)
    (ho : omin + 1 ≤ o) (hop : o ≤ op)
    (ho2 : o ≤ o2) (hop2 : op ≤ op2)
    (hexcl : ¬ (op2 - o2 + 3 = 0 ∧ e2 = 0)) :
    omin ≤ o2 ∧ omin ≤ op2 ∧ ¬ (op2 - o2 + 3 = 0 ∧ e2 = 0) :=
  ⟨(survival_inequalities_of_headroom o op o2 op2 omin ho hop ho2 hop2).1,
   (survival_inequalities_of_headroom o op o2 op2 omin ho hop ho2 hop2).2,
   hexcl⟩

/-- Killing outside the (0,0) exclusion requires o <= omin or
op <= omin (wall effect), given nonnegative increments and
op >= o is NOT assumed here: if o >= omin+1 and op >= omin+1
both inequalities survive, so failure forces o <= omin or
op <= omin. -/
theorem killing_requires_wall
    (o op o2 op2 omin e2 : ℤ)
    (ho2 : o ≤ o2) (hop2 : op ≤ op2)
    (hkill : ¬ (omin ≤ o2 ∧ omin ≤ op2 ∧
      ¬ (op2 - o2 + 3 = 0 ∧ e2 = 0)))
    (hexcl : ¬ (op2 - o2 + 3 = 0 ∧ e2 = 0)) :
    o ≤ omin ∨ op ≤ omin := by
  by_contra h
  push_neg at h
  exact hkill ⟨by omega, by omega, hexcl⟩

/-- Drift/selection decomposition: for weights w, d-value d and
increment delta on a finite type, with S the survival subset of
nonzero total weight,
E_S[d+delta] - E[d] = E_S[delta] + (E_S[d] - E[d]). -/
theorem drift_selection_decomposition {ι : Type*} [Fintype ι]
    (w d delta : ι → ℝ) (S : Finset ι)
    (hS : ∑ i ∈ S, w i ≠ 0) :
    (∑ i ∈ S, w i * (d i + delta i)) / (∑ i ∈ S, w i)
        - (∑ i, w i * d i) / (∑ i, w i)
      = (∑ i ∈ S, w i * delta i) / (∑ i ∈ S, w i)
        + ((∑ i ∈ S, w i * d i) / (∑ i ∈ S, w i)
            - (∑ i, w i * d i) / (∑ i, w i)) := by
  have hsplit : ∑ i ∈ S, w i * (d i + delta i)
      = (∑ i ∈ S, w i * d i) + ∑ i ∈ S, w i * delta i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit, add_div]
  ring

#print axioms survival_of_headroom
#print axioms killing_requires_wall
#print axioms drift_selection_decomposition

end WallKillingDecomposition
