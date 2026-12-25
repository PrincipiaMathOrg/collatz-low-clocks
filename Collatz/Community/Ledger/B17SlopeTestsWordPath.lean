import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTraversal

/-!
# B17 slope tests: backward word paths

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`, children `x = ((u << (f+1)) - 1) / 3`,
`y = (v << (f+1)) / 3`, `f ≤ 20`, parity of `f` forced by
`u % 3`, non-root node visited only if `393218 * x ≤ 4 * B`
and `393218 * y ≤ 4 * N`).

This formalizes arbitrary finite `ChildStep` word paths beyond
the depth-one visit layer of `B17SlopeTestsTraversal`: for a
word `fs` of length `d` and total exponent
`F = ∑ (f + 1)`, the endpoint `(X, Y)` of a path from
`(u, v)` satisfies the exact cleared identities
`3 ^ d * Y = 2 ^ F * v` and
`3 ^ d * X + wordConst fs = 2 ^ F * u`.  Hence the endpoint
width ratio is `2 ^ F / 3 ^ d` times the root width ratio,
i.e. `2 ^ F / 3 ^ d` times the slope at the root pair.
Endpoint node ratio `< 4` gives both cleared prune
inequalities.  When the slope exceeds `4` and the endpoint
width ratio is `< 4`, necessarily `2 ^ F < 3 ^ d`; at the
traversal depth bound `d ≤ 10` this forces `F ≤ 15`.  The
abstract candidate is a word path of length `≤ 1` with node
ratio `< 4` and representative ratio `< 3.902`.

Remaining open: identification with the full pruned traversal
(visit order, intermediate-node prune along the path, the
`c1 ≤ 3` identification) and the full concrete certificate
iff.
-/

namespace B17SlopeTests

/-- A finite backward word path: a chain of `ChildStep`s
labelled by the list of `f` values. -/
inductive WordPath : ℕ → ℕ → List ℕ → ℕ → ℕ → Prop where
  | nil (u v : ℕ) : WordPath u v [] u v
  | cons {u v x y f : ℕ} {fs : List ℕ} {X Y : ℕ}
      (h : ChildStep u v x y f)
      (rest : WordPath x y fs X Y) :
      WordPath u v (f :: fs) X Y

/-- Total exponent `F = ∑ (f + 1)` of a word. -/
def wordExp (fs : List ℕ) : ℕ :=
  (fs.map (· + 1)).sum

/-- Constant term in the cleared representative identity. -/
def wordConst : List ℕ → ℕ
  | [] => 0
  | f :: fs => 3 * wordConst fs + 2 ^ wordExp fs

/-- Every label on a word path satisfies `f ≤ 20`. -/
theorem wordPath_f_le {u v : ℕ} {fs : List ℕ} {X Y f : ℕ}
    (h : WordPath u v fs X Y) (hf : f ∈ fs) : f ≤ 20 := by
  induction h with
  | nil => simp at hf
  | cons hstep _ ih =>
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hstep.1
      · exact ih hf

/-- Cleared width identity along a word path:
`3 ^ d * Y = 2 ^ F * v`. -/
theorem wordPath_width_eq {u0 v0 : ℕ} {word : List ℕ} {X0 Y0 : ℕ}
    (h : WordPath u0 v0 word X0 Y0) :
    3 ^ word.length * Y0 = 2 ^ wordExp word * v0 := by
  refine WordPath.rec
    (motive := fun u v word _ Y _ =>
      3 ^ word.length * Y = 2 ^ wordExp word * v) ?_ ?_ h
  · intro u v
    simp [wordExp]
  · intro u v x y f fs X Y hstep rest ih
    obtain ⟨-, -, -, hy⟩ := hstep
    show 3 ^ (fs.length + 1) * Y =
      2 ^ (f + 1 + wordExp fs) * v
    calc 3 ^ (fs.length + 1) * Y
        = 3 * (3 ^ fs.length * Y) := by ring
      _ = 3 * (2 ^ wordExp fs * y) := by rw [ih]
      _ = 2 ^ wordExp fs * (3 * y) := by ring
      _ = 2 ^ (f + 1 + wordExp fs) * v := by
          rw [hy, pow_add]; ring

/-- Cleared representative identity along a word path:
`3 ^ d * X + wordConst fs = 2 ^ F * u`. -/
theorem wordPath_rep_eq {u0 v0 : ℕ} {word : List ℕ} {X0 Y0 : ℕ}
    (h : WordPath u0 v0 word X0 Y0) :
    3 ^ word.length * X0 + wordConst word =
      2 ^ wordExp word * u0 := by
  refine WordPath.rec
    (motive := fun u v word X _ _ =>
      3 ^ word.length * X + wordConst word =
        2 ^ wordExp word * u) ?_ ?_ h
  · intro u v
    simp [wordExp, wordConst]
  · intro u v x y f fs X Y hstep rest ih
    obtain ⟨-, -, hx, -⟩ := hstep
    show 3 ^ (fs.length + 1) * X +
        (3 * wordConst fs + 2 ^ wordExp fs) =
      2 ^ (f + 1 + wordExp fs) * u
    calc 3 ^ (fs.length + 1) * X +
          (3 * wordConst fs + 2 ^ wordExp fs)
        = 3 * (3 ^ fs.length * X + wordConst fs) +
            2 ^ wordExp fs := by ring
      _ = 3 * (2 ^ wordExp fs * x) + 2 ^ wordExp fs := by
          rw [ih]
      _ = 2 ^ wordExp fs * (3 * x + 1) := by ring
      _ = 2 ^ (f + 1 + wordExp fs) * u := by
          rw [hx, pow_add]; ring

/-- Endpoint width ratio is `2 ^ F / 3 ^ d` times the
starting width ratio. -/
theorem wordPath_width_ratio {u v : ℕ} {fs : List ℕ}
    {X Y S : ℕ} (h : WordPath u v fs X Y) :
    (393218 * Y : ℚ) / widthN S =
      ((2 : ℚ) ^ wordExp fs / 3 ^ fs.length) *
        ((393218 * v : ℚ) / widthN S) := by
  have hN : (0 : ℚ) < widthN S := by
    exact_mod_cast widthN_pos S
  have hq : (3 : ℚ) ^ fs.length * Y =
      (2 : ℚ) ^ wordExp fs * v := by
    have h' := wordPath_width_eq h
    have h'' : ((3 ^ fs.length * Y : ℕ) : ℚ) =
        ((2 ^ wordExp fs * v : ℕ) : ℚ) := by
      exact_mod_cast h'
    push_cast at h''
    linarith [h'']
  field_simp
  linear_combination hq

/-- Endpoint width ratio from the root pair is
`2 ^ F / 3 ^ d` times the slope. -/
theorem wordPath_width_ratio_root {e a S j : ℕ}
    {fs : List ℕ} {X Y : ℕ} (hjS : j ≤ 11 + S)
    (h : WordPath (fwd a j) (pairWidth e a S j) fs X Y) :
    (393218 * Y : ℚ) / widthN S =
      ((2 : ℚ) ^ wordExp fs / 3 ^ fs.length) *
        slope (expOf e a j) j := by
  rw [wordPath_width_ratio h, width_ratio_root hjS]

/-- Endpoint node ratio `< 4` gives both cleared prune
inequalities. -/
theorem prune_of_nodeRatio_lt {r S u v : ℕ}
    (h : NodeRatio r S u v < 4) :
    393218 * u ≤ 4 * baseB r ∧
      393218 * v ≤ 4 * widthN S := by
  unfold NodeRatio at h
  exact ⟨prune_of_ratio_lt (baseB_pos r)
      (lt_of_le_of_lt (le_max_left _ _) h),
    prune_of_ratio_lt (widthN_pos S)
      (lt_of_le_of_lt (le_max_right _ _) h)⟩

/-- When the slope exceeds `4`, a word-path endpoint with
width ratio `< 4` must satisfy `2 ^ F < 3 ^ d`. -/
theorem wordPath_pow_lt_of_slope_gt_four {e a S j : ℕ}
    {fs : List ℕ} {X Y : ℕ} (hjS : j ≤ 11 + S)
    (h : WordPath (fwd a j) (pairWidth e a S j) fs X Y)
    (hslope : 4 < slope (expOf e a j) j)
    (hratio : (393218 * Y : ℚ) / widthN S < 4) :
    2 ^ wordExp fs < 3 ^ fs.length := by
  by_contra hle
  push Not at hle
  have hfactor : (1 : ℚ) ≤
      (2 : ℚ) ^ wordExp fs / 3 ^ fs.length := by
    rw [one_le_div (by positivity)]
    exact_mod_cast hle
  rw [wordPath_width_ratio_root hjS h] at hratio
  have hmul := mul_le_mul_of_nonneg_right hfactor
    (le_of_lt (lt_trans (by norm_num) hslope))
  simp only [one_mul] at hmul
  linarith [hratio, hslope, hmul]

/-- At traversal depth `d ≤ 10`, slope `> 4` and endpoint
width ratio `< 4` force total exponent `F ≤ 15`. -/
theorem wordPath_exp_le_of_slope_gt_four {e a S j : ℕ}
    {fs : List ℕ} {X Y : ℕ} (hjS : j ≤ 11 + S)
    (h : WordPath (fwd a j) (pairWidth e a S j) fs X Y)
    (hdepth : fs.length ≤ 10)
    (hslope : 4 < slope (expOf e a j) j)
    (hratio : (393218 * Y : ℚ) / widthN S < 4) :
    wordExp fs ≤ 15 := by
  have hlt := wordPath_pow_lt_of_slope_gt_four hjS h
    hslope hratio
  by_contra hge
  push Not at hge
  have h16 : 2 ^ 16 ≤ 2 ^ wordExp fs :=
    Nat.pow_le_pow_right (by norm_num) hge
  have h310 : 3 ^ fs.length ≤ 3 ^ 10 :=
    Nat.pow_le_pow_right (by norm_num) hdepth
  norm_num at h16 h310
  omega

/-- The abstract candidate is a word path of length `≤ 1`
from the root pair with node ratio `< 4` and representative
ratio `< 3.902`. -/
theorem candidate_exists_wordPath {e a r S j : ℕ}
    (h : Candidate e a r S j) :
    ∃ fs u v, fs.length ≤ 1 ∧
      WordPath (fwd a j) (pairWidth e a S j) fs u v ∧
      NodeRatio r S u v < 4 ∧
      NodeRep r u < 3902 / 1000 := by
  obtain ⟨u, v, d, -, hvisit, hratio, hrep⟩ :=
    candidate_iff_exists_visitNode.mp h
  rcases hvisit with ⟨rfl, rfl, rfl⟩ | hvisit
  · exact ⟨[], fwd a j, pairWidth e a S j, by norm_num,
      WordPath.nil _ _, hratio, hrep⟩
  · obtain ⟨rfl, hrest⟩ := hvisit
    exact ⟨[0], u, v, by norm_num,
      WordPath.cons
        (childStep_of_visitNode_one (Or.inr ⟨rfl, hrest⟩))
        (WordPath.nil u v), hratio, hrep⟩

end B17SlopeTests

#print axioms B17SlopeTests.wordPath_f_le
#print axioms B17SlopeTests.wordPath_width_eq
#print axioms B17SlopeTests.wordPath_rep_eq
#print axioms B17SlopeTests.wordPath_width_ratio
#print axioms B17SlopeTests.wordPath_width_ratio_root
#print axioms B17SlopeTests.prune_of_nodeRatio_lt
#print axioms B17SlopeTests.wordPath_pow_lt_of_slope_gt_four
#print axioms B17SlopeTests.wordPath_exp_le_of_slope_gt_four
#print axioms B17SlopeTests.candidate_exists_wordPath
