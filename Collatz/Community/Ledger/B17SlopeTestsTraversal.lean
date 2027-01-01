import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsEarliestCandidate

/-!
# B17 slope tests: pruned backward-tree visit layer

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c.  This formalizes
the visit layer through depth one: the root `(a_j, v_j)` is
always visited; a depth-one child `(u, 2 * v_j / 3)` with
`3 * u + 1 = 2 * a_j` is visited only under the cleared prune
inequalities `393218 * u ≤ 4 * B` and
`393218 * (2 * v_j / 3) ≤ 4 * N`.  The landed abstract
`Candidate` predicate is exactly a visited node of depth
`≤ 1` whose node ratio `max (393218 * u / B, 393218 * v / N)`
is `< 4` and whose representative ratio is `< 3.902`.

It also formalizes the general inverse-child step of
n-7ec91daf1c (`f ≤ 20`, parity of `f` forced by the parent
residue mod 3, `3 * x + 1 = 2 ^ (f + 1) * u`,
`3 * y = 2 ^ (f + 1) * v`): from the root pair its width ratio
is `2 ^ (f + 1) / 3` times the slope, so when the slope
exceeds `4` a child with width ratio `< 4` must have `f = 0`
(every `f ≥ 1` multiplies the slope by at least `4 / 3`).

Remaining open: identification with the full pruned traversal
beyond depth one (visit order, depth/word validity, the
`c1 ≤ 3` identification) and the full concrete certificate
iff.
-/

namespace B17SlopeTests

/-- A general inverse-child step of n-7ec91daf1c: `f ≤ 20`,
the parity of `f` is forced by the parent residue mod 3
(even iff `u % 3 = 2`, odd iff `u % 3 = 1`, no child if
`u % 3 = 0`), and the child pair `(x, y)` satisfies
`3 * x + 1 = 2 ^ (f + 1) * u`, `3 * y = 2 ^ (f + 1) * v`. -/
def ChildStep (u v x y f : ℕ) : Prop :=
  f ≤ 20 ∧
    ((u % 3 = 2 ∧ Even f) ∨ (u % 3 = 1 ∧ Odd f)) ∧
    3 * x + 1 = 2 ^ (f + 1) * u ∧
    3 * y = 2 ^ (f + 1) * v

/-- A visited node through depth one at clock `j`: the root
`(a_j, v_j)` at depth `0` (always visited), or the depth-one
child at depth `1`, visited only under the cleared prune
inequalities. -/
def VisitNode (e a r S j u v d : ℕ) : Prop :=
  (d = 0 ∧ u = fwd a j ∧ v = pairWidth e a S j) ∨
    (d = 1 ∧ fwd a j % 3 = 2 ∧ Odd u ∧
      3 * u + 1 = 2 * fwd a j ∧ v = childWidth e a S j ∧
      393218 * u ≤ 4 * baseB r ∧
      393218 * v ≤ 4 * widthN S)

/-- Node ratio `max (393218 * u / B, 393218 * v / N)`. -/
def NodeRatio (r S u v : ℕ) : ℚ :=
  max ((393218 * u : ℚ) / baseB r)
    ((393218 * v : ℚ) / widthN S)

/-- Representative ratio `393218 * u / B` of a node. -/
def NodeRep (r u : ℕ) : ℚ :=
  (393218 * u : ℚ) / baseB r

/-- The root is always visited. -/
theorem root_visitNode (e a r S j : ℕ) :
    VisitNode e a r S j (fwd a j) (pairWidth e a S j) 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- A visited depth-one node is a general inverse-child step
with `f = 0` from the root pair. -/
theorem childStep_of_visitNode_one {e a r S j u v : ℕ}
    (h : VisitNode e a r S j u v 1) :
    ChildStep (fwd a j) (pairWidth e a S j) u v 0 := by
  rcases h with ⟨h1, -, -⟩ |
    ⟨-, hres, -, hu, hv, -, -⟩
  · omega
  · refine ⟨by norm_num, Or.inl ⟨hres, ⟨0, rfl⟩⟩, ?_, ?_⟩
    · simpa using hu
    · rw [hv]
      simpa using three_mul_childWidth e a S j

/-- Width ratio of a general inverse child of the root pair:
`2 ^ (f + 1) / 3` times the slope. -/
theorem childStep_width_ratio {e a S j y f : ℕ}
    (hjS : j ≤ 11 + S)
    (hy : 3 * y = 2 ^ (f + 1) * pairWidth e a S j) :
    (393218 * y : ℚ) / widthN S =
      (2 ^ (f + 1) : ℚ) / 3 * slope (expOf e a j) j := by
  have hN : (widthN S : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (widthN_pos S)
  have hyq : (3 : ℚ) * y =
      (2 ^ (f + 1) : ℚ) * pairWidth e a S j := by
    have h : ((3 * y : ℕ) : ℚ) =
        ((2 ^ (f + 1) * pairWidth e a S j : ℕ) : ℚ) := by
      exact_mod_cast hy
    push_cast at h
    linarith [h]
  rw [← width_ratio_root hjS]
  calc (393218 * y : ℚ) / widthN S
      = (3 * (393218 * y)) / (3 * widthN S) := by
        rw [mul_div_mul_left _ _ (by norm_num : (3 : ℚ) ≠ 0)]
    _ = ((2 ^ (f + 1) : ℚ) *
          (393218 * pairWidth e a S j)) /
          (3 * widthN S) := by
        congr 1
        linear_combination 393218 * hyq
    _ = (2 ^ (f + 1) : ℚ) / 3 *
          ((393218 * pairWidth e a S j : ℚ) / widthN S) := by
        field_simp

/-- When the slope exceeds `4`, an inverse child of the root
pair with width ratio `< 4` must have `f = 0`: every `f ≥ 1`
multiplies the slope by at least `4 / 3`, giving ratio
`> 16 / 3`. -/
theorem childStep_f_eq_zero_of_slope_gt_four
    {e a S j y f : ℕ}
    (hjS : j ≤ 11 + S)
    (hy : 3 * y = 2 ^ (f + 1) * pairWidth e a S j)
    (hslope : 4 < slope (expOf e a j) j)
    (hratio : (393218 * y : ℚ) / widthN S < 4) :
    f = 0 := by
  by_contra hf
  have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf
  have hpowN : 4 ≤ 2 ^ (f + 1) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (f + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : (4 : ℚ) ≤ 2 ^ (f + 1) := by
    exact_mod_cast hpowN
  rw [childStep_width_ratio hjS hy] at hratio
  have hprod : (0 : ℚ) <
      ((2 ^ (f + 1) : ℚ) / 3) *
        (slope (expOf e a j) j - 4) :=
    mul_pos (by positivity) (by linarith [hslope])
  nlinarith [hratio, hslope, hpow, hprod]

/-- The abstract candidate predicate is exactly a visited
node of depth `≤ 1` with node ratio `< 4` and representative
ratio `< 3.902`. -/
theorem candidate_iff_exists_visitNode {e a r S j : ℕ} :
    Candidate e a r S j ↔
      ∃ u v d, d ≤ 1 ∧ VisitNode e a r S j u v d ∧
        NodeRatio r S u v < 4 ∧ NodeRep r u < 3902 / 1000 := by
  constructor
  · intro h
    rcases h with ⟨hrep, hwidth⟩ |
      ⟨hres, u, huodd, hu, hrep, hwidth⟩
    · refine ⟨fwd a j, pairWidth e a S j, 0, by norm_num,
        root_visitNode e a r S j, ?_, ?_⟩
      · unfold NodeRatio
        apply max_lt _ hwidth
        have hrep4 : repRatio (baseB r) a j < 4 := by
          linarith [hrep]
        exact hrep4
      · exact hrep
    · refine ⟨u, childWidth e a S j, 1, by norm_num,
        Or.inr ⟨rfl, hres, huodd, hu, rfl, ?_, ?_⟩, ?_, ?_⟩
      · exact prune_of_ratio_lt (baseB_pos r)
          (by linarith [hrep] :
            (393218 * u : ℚ) / baseB r < 4)
      · exact prune_of_ratio_lt (widthN_pos S) hwidth
      · unfold NodeRatio
        exact max_lt (by linarith [hrep]) hwidth
      · exact hrep
  · rintro ⟨u, v, d, -, hvisit, hratio, hrep⟩
    rcases hvisit with ⟨-, rfl, rfl⟩ |
      ⟨-, hres, huodd, hu, rfl, -, -⟩
    · left
      refine ⟨hrep, ?_⟩
      unfold NodeRatio at hratio
      exact lt_of_le_of_lt (le_max_right _ _) hratio
    · right
      refine ⟨hres, u, huodd, hu, hrep, ?_⟩
      unfold NodeRatio at hratio
      exact lt_of_le_of_lt (le_max_right _ _) hratio

/-- Certificate through `J` in visited-node form, under the
arm hypotheses. -/
theorem certThrough_iff_exists_visitNode
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, ∃ u v d, d ≤ 1 ∧
        VisitNode e a r S j u v d ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 := by
  rw [certThrough_iff_exists_candidate he hJ hJS hr ha h0]
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, candidate_iff_exists_visitNode.mp hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, candidate_iff_exists_visitNode.mpr hj⟩

/-- Arm 1 certificate in visited-node form. -/
theorem certThrough_iff_exists_visitNode_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, ∃ u v d, d ≤ 1 ∧
        VisitNode 5 (arm1Start r) r S j u v d ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 :=
  certThrough_iff_exists_visitNode (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 certificate in visited-node form. -/
theorem certThrough_iff_exists_visitNode_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, ∃ u v d, d ≤ 1 ∧
        VisitNode 7 (arm2Start r) r S j u v d ∧
        NodeRatio r S u v < 4 ∧
        NodeRep r u < 3902 / 1000 :=
  certThrough_iff_exists_visitNode (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

end B17SlopeTests

#print axioms B17SlopeTests.root_visitNode
#print axioms B17SlopeTests.childStep_of_visitNode_one
#print axioms B17SlopeTests.childStep_width_ratio
#print axioms B17SlopeTests.childStep_f_eq_zero_of_slope_gt_four
#print axioms B17SlopeTests.candidate_iff_exists_visitNode
#print axioms B17SlopeTests.certThrough_iff_exists_visitNode
#print axioms B17SlopeTests.certThrough_iff_exists_visitNode_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_visitNode_arm2
