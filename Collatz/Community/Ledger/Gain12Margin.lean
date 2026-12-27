import Mathlib
import Collatz.Community.Ledger.LambdaGapIdentities

/-!
# The `gain12 - S2` margin identity on the depth-4 two-track tree
(lean-b lane; `lean-c92385828dbf`, compute-b note `n-f2838ee290`)

The census coefficients of `n-5ca93eeda6` / `n-f2838ee290` come from a
depth-4 binary tree: each node carries a weight `w`, a contraction
factor `lf`, two child weights `c0, c1`, alive flags for the two
children (a child failing the `bmin` test is pruned), and differ flags
for the two children (whether that child's two track bits differ).
The node identity is `w = c0 + c1 + lf * w`, with `lf = 0` at equal
(non-differ) nodes.  With `db` = number of differ steps already taken
on the path to a node and `i` = depth:

* `R k` = terminal weight stopping at the `k`-th differ step or at
  depth 4 (alive children crossing the threshold, or reaching depth
  4, contribute their weight; other alive children are recursed);
* `S2` = `lf * w` summed at differ nodes with `db = 1` (the
  2nd-differ nodes);
* `prunedDiffer2` = pruned-child weight summed at differ nodes with
  `db = 1`;
* `exitEqual1` = pruned-child weight summed at equal nodes with
  `db = 1`;
* `gain12 = R 1 - R 2` at the root (`i = 0`, `db = 0`).

This file formalizes that abstract tree (no Sigma realizability, no
census law, no key hypothesis) and proves by telescoping the node
identity:

* `gain12_sub_S2`: `gain12 - S2 = prunedDiffer2 + exitEqual1`;
* hence `S2_le_gain12`, with both margin terms nonnegative;
* the corollaries `Lambda3 - F' = E0 - (prunedDiffer2 + exitEqual1)`
  and `Lambda2 - F' = E0 - (prunedDiffer2 + exitEqual1) - S3` under
  the `LambdaGapIdentities` decomposition hypotheses, so on `v = 0`
  keys (`E0 = 0`, `0 ≤ S3`) both `Lambda_3 ≤ F'` and `Lambda_2 ≤ F'`
  hold keywise, supplying the `S2 ≤ gain12` input that
  `LambdaGapIdentities` left open.

Representation hypothesis (`WF`): alive children at depth `< 4` are
nodes whose weight is the child weight; leaves are depth-4 terminals
(or pruned placeholders, which are never recursed).  Census evidence
(`n-f2838ee290`, identity exact on all 88,184,154 keys) is evidence,
not proof, and is not cited as one.  No `S` cover / `StepOnS` /
pointwise `Q(B)` / callbacks claim.  Named consumer:
`think-8e65db6c725e` exact step bridges.
-/

namespace CollatzConjecture.Gain12Margin

/-- Abstract depth-4 two-track tree node.  A leaf carries the terminal
weight; a node carries weight, contraction factor, the two child
weights, alive flags, differ flags, and the two child subtrees. -/
inductive Tree where
  | leaf (w : ℝ) : Tree
  | node (w lf c0 c1 : ℝ) (a0 a1 d0 d1 : Bool) (t0 t1 : Tree) : Tree

/-- Root weight of a tree. -/
def wt : Tree → ℝ
  | .leaf w => w
  | .node w _ _ _ _ _ _ _ _ _ => w

/-- Pruned-child weight at a node. -/
def pruned (c0 c1 : ℝ) (a0 a1 : Bool) : ℝ :=
  (if a0 = true then 0 else c0) + (if a1 = true then 0 else c1)

/-- `R k i db T`: terminal weight stopping at the `k`-th differ step
or at depth 4, starting at depth `i` with `db` differ steps taken. -/
def R (k i db : ℕ) : Tree → ℝ
  | .leaf _ => 0
  | .node _ _ c0 c1 a0 a1 d0 d1 t0 t1 =>
      if db < k then
        (if a0 = true then
          (if db + (if d0 then 1 else 0) ≥ k ∨ ¬ i + 1 < 4 then c0
           else R k (i + 1) (db + (if d0 then 1 else 0)) t0)
         else 0)
        + (if a1 = true then
            (if db + (if d1 then 1 else 0) ≥ k ∨ ¬ i + 1 < 4 then c1
             else R k (i + 1) (db + (if d1 then 1 else 0)) t1)
           else 0)
      else 0

/-- Combined margin sum `S2 + prunedDiffer2 + exitEqual1` over the
subtree at depth `i` with `db` differ steps taken: at a `db = 1`
differ node the contribution is `lf * w + pruned`, at a `db = 1`
equal node it is `pruned`, otherwise `0`; alive children are
recursed while depth `< 4`. -/
def M (i db : ℕ) : Tree → ℝ
  | .leaf _ => 0
  | .node w lf c0 c1 a0 a1 d0 d1 t0 t1 =>
      (if db = 1 then
        (if d0 || d1 then lf * w + pruned c0 c1 a0 a1
         else pruned c0 c1 a0 a1)
       else 0)
      + (if a0 = true ∧ i + 1 < 4 then
          M (i + 1) (db + (if d0 then 1 else 0)) t0 else 0)
      + (if a1 = true ∧ i + 1 < 4 then
          M (i + 1) (db + (if d1 then 1 else 0)) t1 else 0)

/-- `S2 i db T`: contraction loss `lf * w` summed at 2nd-differ
nodes (`db = 1`, differ) in the subtree. -/
def S2 (i db : ℕ) : Tree → ℝ
  | .leaf _ => 0
  | .node w lf _ _ a0 a1 d0 d1 t0 t1 =>
      (if db = 1 ∧ (d0 || d1) = true then lf * w else 0)
      + (if a0 = true ∧ i + 1 < 4 then
          S2 (i + 1) (db + (if d0 then 1 else 0)) t0 else 0)
      + (if a1 = true ∧ i + 1 < 4 then
          S2 (i + 1) (db + (if d1 then 1 else 0)) t1 else 0)

/-- Pruned-child weight summed at 2nd-differ nodes. -/
def prunedDiffer2 (i db : ℕ) : Tree → ℝ
  | .leaf _ => 0
  | .node _ _ c0 c1 a0 a1 d0 d1 t0 t1 =>
      (if db = 1 ∧ (d0 || d1) = true then pruned c0 c1 a0 a1 else 0)
      + (if a0 = true ∧ i + 1 < 4 then
          prunedDiffer2 (i + 1) (db + (if d0 then 1 else 0)) t0 else 0)
      + (if a1 = true ∧ i + 1 < 4 then
          prunedDiffer2 (i + 1) (db + (if d1 then 1 else 0)) t1 else 0)

/-- Pruned-child weight summed at equal nodes with `db = 1`. -/
def exitEqual1 (i db : ℕ) : Tree → ℝ
  | .leaf _ => 0
  | .node _ _ c0 c1 a0 a1 d0 d1 t0 t1 =>
      (if db = 1 ∧ (d0 || d1) = false then pruned c0 c1 a0 a1 else 0)
      + (if a0 = true ∧ i + 1 < 4 then
          exitEqual1 (i + 1) (db + (if d0 then 1 else 0)) t0 else 0)
      + (if a1 = true ∧ i + 1 < 4 then
          exitEqual1 (i + 1) (db + (if d1 then 1 else 0)) t1 else 0)

/-- Well-formed tree at depth `i`: leaves only at depth `≥ 4`; nodes
only at depth `< 4`, satisfying the node identity, `lf = 0` at equal
nodes, nonnegative child weights, and alive children whose weight is
the child weight and which are themselves well-formed. -/
inductive WF : ℕ → Tree → Prop where
  | leaf {i : ℕ} {w : ℝ} (hi : 4 ≤ i) : WF i (.leaf w)
  | node {i : ℕ} {w lf c0 c1 : ℝ} {a0 a1 d0 d1 : Bool} {t0 t1 : Tree}
      (hi : i < 4)
      (hid : w = c0 + c1 + lf * w)
      (hlf : (d0 || d1) = false → lf = 0)
      (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
      (h0wt : a0 = true → wt t0 = c0) (h0wf : a0 = true → WF (i + 1) t0)
      (h1wt : a1 = true → wt t1 = c1) (h1wf : a1 = true → WF (i + 1) t1) :
      WF i (.node w lf c0 c1 a0 a1 d0 d1 t0 t1)

/-- The combined margin sum splits as stated. -/
theorem M_eq (T : Tree) : ∀ i db, M i db T
    = S2 i db T + prunedDiffer2 i db T + exitEqual1 i db T := by
  induction T with
  | leaf w => intro i db; simp [M, S2, prunedDiffer2, exitEqual1]
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i db
      simp only [M, S2, prunedDiffer2, exitEqual1]
      cases a0 <;> cases a1 <;> cases d0 <;> cases d1 <;>
        by_cases hdb : db = 1 <;> by_cases hi3 : i + 1 < 4 <;>
        simp [hdb, hi3, ih0, ih1] <;> ring

/-- No margin contribution once two differ steps are taken. -/
theorem M_eq_zero_of_two_le (T : Tree) :
    ∀ i db, 2 ≤ db → M i db T = 0 := by
  induction T with
  | leaf w => intro i db _; rfl
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i db hdb
      simp only [M]
      have h1 : db ≠ 1 := by omega
      rw [if_neg h1]
      have e0 : (if a0 = true ∧ i + 1 < 4 then
          M (i + 1) (db + (if d0 then 1 else 0)) t0 else 0) = 0 := by
        by_cases h : a0 = true ∧ i + 1 < 4
        · rw [if_pos h]
          exact ih0 _ _ (by cases d0 <;> simp <;> omega)
        · rw [if_neg h]
      have e1 : (if a1 = true ∧ i + 1 < 4 then
          M (i + 1) (db + (if d1 then 1 else 0)) t1 else 0) = 0 := by
        by_cases h : a1 = true ∧ i + 1 < 4
        · rw [if_pos h]
          exact ih1 _ _ (by cases d1 <;> simp <;> omega)
        · rw [if_neg h]
      rw [e0, e1]; ring

/-- Key telescoping at `db = 1`: the node weight is exactly the
`R 2` terminal weight plus the combined margin sum. -/
theorem wt_eq_R2_add_M (T : Tree) :
    ∀ i, WF i T → i < 4 → wt T = R 2 i 1 T + M i 1 T := by
  induction T with
  | leaf w =>
      intro i hWF hi
      cases hWF with
      | leaf hge => omega
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i hWF _
      cases hWF with
      | node hi hid hlf hc0 hc1 h0wt h0wf h1wt h1wf =>
          have ih0' : a0 = true → d0 = false → i + 1 < 4 →
              c0 = R 2 (i + 1) 1 t0 + M (i + 1) 1 t0 := by
            intro ha _ hi3
            have h := ih0 (i + 1) (h0wf ha) hi3
            rw [h0wt ha] at h
            exact h
          have ih1' : a1 = true → d1 = false → i + 1 < 4 →
              c1 = R 2 (i + 1) 1 t1 + M (i + 1) 1 t1 := by
            intro ha _ hi3
            have h := ih1 (i + 1) (h1wf ha) hi3
            rw [h1wt ha] at h
            exact h
          have hM2 : ∀ (t : Tree) (j : ℕ), M j 2 t = 0 :=
            fun t j => M_eq_zero_of_two_le t j 2 le_rfl
          cases a0 <;> cases a1 <;> cases d0 <;> cases d1 <;>
            by_cases hi3 : i + 1 < 4 <;>
            simp [wt, R, M, pruned, hi3, hM2, ih0', ih1', hlf] <;>
            (try have e0 := ih0' rfl rfl hi3) <;>
            (try have e1 := ih1' rfl rfl hi3) <;>
            (try have hlw : lf * w = 0 := by rw [hlf rfl]; ring) <;>
            linarith [hid]

/-- Key telescoping at `db = 0`: `R 1 - R 2` is exactly the combined
margin sum. -/
theorem R1_sub_R2_eq_M (T : Tree) :
    ∀ i, WF i T → i < 4 → R 1 i 0 T - R 2 i 0 T = M i 0 T := by
  induction T with
  | leaf w =>
      intro i hWF hi
      cases hWF with
      | leaf hge => omega
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i hWF _
      cases hWF with
      | node hi hid hlf hc0 hc1 h0wt h0wf h1wt h1wf =>
          have ih0' : a0 = true → d0 = false → i + 1 < 4 →
              R 1 (i + 1) 0 t0 - R 2 (i + 1) 0 t0 = M (i + 1) 0 t0 :=
            fun ha _ hi3 => ih0 (i + 1) (h0wf ha) hi3
          have ih1' : a1 = true → d1 = false → i + 1 < 4 →
              R 1 (i + 1) 0 t1 - R 2 (i + 1) 0 t1 = M (i + 1) 0 t1 :=
            fun ha _ hi3 => ih1 (i + 1) (h1wf ha) hi3
          have key0 : a0 = true → d0 = true → i + 1 < 4 →
              c0 = R 2 (i + 1) 1 t0 + M (i + 1) 1 t0 := by
            intro ha _ hi3
            have h := wt_eq_R2_add_M t0 (i + 1) (h0wf ha) hi3
            rw [h0wt ha] at h
            exact h
          have key1 : a1 = true → d1 = true → i + 1 < 4 →
              c1 = R 2 (i + 1) 1 t1 + M (i + 1) 1 t1 := by
            intro ha _ hi3
            have h := wt_eq_R2_add_M t1 (i + 1) (h1wf ha) hi3
            rw [h1wt ha] at h
            exact h
          cases a0 <;> cases a1 <;> cases d0 <;> cases d1 <;>
            by_cases hi3 : i + 1 < 4 <;>
            simp [R, M, hi3, ih0', ih1', key0, key1] <;>
            (try have e0 := ih0' rfl rfl hi3) <;>
            (try have e1 := ih1' rfl rfl hi3) <;>
            (try have k0 := key0 rfl rfl hi3) <;>
            (try have k1 := key1 rfl rfl hi3) <;>
            linarith

/-- Pruned-child weights are nonnegative. -/
theorem pruned_nonneg {c0 c1 : ℝ} {a0 a1 : Bool}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) : 0 ≤ pruned c0 c1 a0 a1 := by
  unfold pruned
  split_ifs <;> linarith

/-- `prunedDiffer2` is nonnegative on a well-formed tree. -/
theorem prunedDiffer2_nonneg (T : Tree) :
    ∀ i db, WF i T → 0 ≤ prunedDiffer2 i db T := by
  induction T with
  | leaf w => intro i db _; simp [prunedDiffer2]
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i db hWF
      cases hWF with
      | node hi hid hlf hc0 hc1 h0wt h0wf h1wt h1wf =>
          simp only [prunedDiffer2]
          have e0 : 0 ≤ (if a0 = true ∧ i + 1 < 4 then
              prunedDiffer2 (i + 1) (db + (if d0 then 1 else 0)) t0
              else 0) := by
            by_cases h : a0 = true ∧ i + 1 < 4
            · rw [if_pos h]; exact ih0 _ _ (h0wf h.1)
            · rw [if_neg h]
          have e1 : 0 ≤ (if a1 = true ∧ i + 1 < 4 then
              prunedDiffer2 (i + 1) (db + (if d1 then 1 else 0)) t1
              else 0) := by
            by_cases h : a1 = true ∧ i + 1 < 4
            · rw [if_pos h]; exact ih1 _ _ (h1wf h.1)
            · rw [if_neg h]
          refine add_nonneg (add_nonneg ?_ e0) e1
          split_ifs with h
          · exact pruned_nonneg (a0 := a0) (a1 := a1) hc0 hc1
          · exact le_rfl

/-- `exitEqual1` is nonnegative on a well-formed tree. -/
theorem exitEqual1_nonneg (T : Tree) :
    ∀ i db, WF i T → 0 ≤ exitEqual1 i db T := by
  induction T with
  | leaf w => intro i db _; simp [exitEqual1]
  | node w lf c0 c1 a0 a1 d0 d1 t0 t1 ih0 ih1 =>
      intro i db hWF
      cases hWF with
      | node hi hid hlf hc0 hc1 h0wt h0wf h1wt h1wf =>
          simp only [exitEqual1]
          have e0 : 0 ≤ (if a0 = true ∧ i + 1 < 4 then
              exitEqual1 (i + 1) (db + (if d0 then 1 else 0)) t0
              else 0) := by
            by_cases h : a0 = true ∧ i + 1 < 4
            · rw [if_pos h]; exact ih0 _ _ (h0wf h.1)
            · rw [if_neg h]
          have e1 : 0 ≤ (if a1 = true ∧ i + 1 < 4 then
              exitEqual1 (i + 1) (db + (if d1 then 1 else 0)) t1
              else 0) := by
            by_cases h : a1 = true ∧ i + 1 < 4
            · rw [if_pos h]; exact ih1 _ _ (h1wf h.1)
            · rw [if_neg h]
          refine add_nonneg (add_nonneg ?_ e0) e1
          split_ifs with h
          · exact pruned_nonneg (a0 := a0) (a1 := a1) hc0 hc1
          · exact le_rfl

/-- Main identity at the root: `gain12 - S2 = prunedDiffer2 +
exitEqual1`, for every well-formed depth-4 tree (every key, all
`v`, no census-law hypothesis). -/
theorem gain12_sub_S2 {T : Tree} (hWF : WF 0 T) :
    (R 1 0 0 T - R 2 0 0 T) - S2 0 0 T
      = prunedDiffer2 0 0 T + exitEqual1 0 0 T := by
  have h := R1_sub_R2_eq_M T 0 hWF (by norm_num)
  have hM := M_eq T 0 0
  linarith

/-- Hence `S2 ≤ gain12` keywise, in particular on `v = 0` keys. -/
theorem S2_le_gain12 {T : Tree} (hWF : WF 0 T) :
    S2 0 0 T ≤ R 1 0 0 T - R 2 0 0 T := by
  have h := gain12_sub_S2 (T := T) hWF
  have hp := prunedDiffer2_nonneg T 0 0 hWF
  have he := exitEqual1_nonneg T 0 0 hWF
  linarith

/-- Corollary: `Lambda3 - F' = E0 - (prunedDiffer2 + exitEqual1)`
under the `LambdaGapIdentities` decompositions, with `gain12` and
`S2` the tree quantities above. -/
theorem lambda3_sub_fprime_eq {T : Tree} (hWF : WF 0 T)
    {Lambda S3 E0 F' Lambda2 Lambda3 : ℝ}
    (hF' : F' = Lambda + (R 1 0 0 T - R 2 0 0 T) + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2 0 0 T)
    (hLambda3 : Lambda3 = Lambda2 + S3) :
    Lambda3 - F'
      = E0 - (prunedDiffer2 0 0 T + exitEqual1 0 0 T) := by
  have h := gain12_sub_S2 (T := T) hWF
  rw [hLambda3, hLambda2, hF']
  linarith

/-- Corollary: `Lambda2 - F' = E0 - (prunedDiffer2 + exitEqual1) -
S3`. -/
theorem lambda2_sub_fprime_eq {T : Tree} (hWF : WF 0 T)
    {Lambda S3 E0 F' Lambda2 : ℝ}
    (hF' : F' = Lambda + (R 1 0 0 T - R 2 0 0 T) + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2 0 0 T) :
    Lambda2 - F'
      = E0 - (prunedDiffer2 0 0 T + exitEqual1 0 0 T) - S3 := by
  have h := gain12_sub_S2 (T := T) hWF
  rw [hLambda2, hF']
  linarith

/-- On `v = 0` keys (`E0 = 0`, `0 ≤ S3`): `Lambda_3 ≤ F'` and
`Lambda_2 ≤ F'` keywise, unconditionally. -/
theorem lambda_le_fprime_of_v_zero {T : Tree} (hWF : WF 0 T)
    {Lambda S3 E0 F' Lambda2 Lambda3 : ℝ}
    (hF' : F' = Lambda + (R 1 0 0 T - R 2 0 0 T) + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2 0 0 T)
    (hLambda3 : Lambda3 = Lambda2 + S3)
    (hE0 : E0 = 0) (hS3 : 0 ≤ S3) :
    Lambda3 ≤ F' ∧ Lambda2 ≤ F' := by
  have h3 := lambda3_sub_fprime_eq hWF hF' hLambda2 hLambda3
  have h2 := lambda2_sub_fprime_eq hWF hF' hLambda2
  have hp := prunedDiffer2_nonneg T 0 0 hWF
  have he := exitEqual1_nonneg T 0 0 hWF
  constructor <;> linarith

end CollatzConjecture.Gain12Margin
