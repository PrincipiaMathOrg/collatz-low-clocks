import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsRepRatio

/-!
# B17 slope tests: the `N`-side candidate ratio

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the definitions in n-7ec91daf1c.  This discharges the
`N`-side candidate ratio and the `J ≤ 11 + S` range left
explicit in `B17SlopeTestsRepRatio`.

With `N = 9663676416 * 2 ^ S` and paired width
`v_j = 2 ^ (11 + S - j) * 3 ^ (e + o_j + 2)` at clock
`j ≤ 11 + S`, the root width ratio is exactly the slope:
`393218 * v_j / N = L_j`.  The depth-one child width
`2 * v_j / 3 = 2 ^ (11 + S - j + 1) * 3 ^ (e + o_j + 1)`
has width ratio `2 * L_j / 3`.  Hence at the earliest slope
hit through `J ≤ min (48, 11 + S)`, the root or depth-one
child candidate has both ratios `< 4`: representative ratio
`< 3.902` by `B17SlopeTestsRepRatio`, and width ratio
`L_j < 4` resp. `2 * L_j / 3 < 4`.  The cleared visit-prune
inequalities `393218 * u ≤ 4 * B` and `393218 * v ≤ 4 * N`
follow.

Remaining open: identification with the actual pruned
backward-tree traversal (visit order, depth/word validity
beyond depth one, `c1 ≤ 3` identification) and the full
certificate iff.
-/

namespace B17SlopeTests

/-- The width denominator `N(S)` of n-7ec91daf1c. -/
def widthN (S : ℕ) : ℕ :=
  9663676416 * 2 ^ S

/-- Paired width `v_j` at clock `j`. -/
def pairWidth (e a S j : ℕ) : ℕ :=
  2 ^ (11 + S - j) * 3 ^ (expOf e a j + 2)

/-- Depth-one child width `2 * v_j / 3`, in closed form. -/
def childWidth (e a S j : ℕ) : ℕ :=
  2 ^ (11 + S - j + 1) * 3 ^ (expOf e a j + 1)

theorem widthN_pos (S : ℕ) : 0 < widthN S := by
  unfold widthN
  positivity

theorem pairWidth_pos (e a S j : ℕ) :
    0 < pairWidth e a S j := by
  unfold pairWidth
  positivity

theorem childWidth_pos (e a S j : ℕ) :
    0 < childWidth e a S j := by
  unfold childWidth
  positivity

/-- The closed form really is `2 * v_j / 3`. -/
theorem three_mul_childWidth (e a S j : ℕ) :
    3 * childWidth e a S j = 2 * pairWidth e a S j := by
  unfold childWidth pairWidth
  rw [pow_succ, pow_succ]
  ring

/-- Cleared root width identity. -/
theorem pairWidth_cleared {e a S j : ℕ}
    (hj : j ≤ 11 + S) :
    393218 * pairWidth e a S j * 2 ^ (j + 19) =
      393218 * 3 ^ (expOf e a j) * widthN S := by
  unfold pairWidth widthN
  have h1 : (11 + S - j) + (j + 19) = S + 30 := by omega
  have h2 : 9663676416 = 9 * 2 ^ 30 := by norm_num
  calc 393218 * (2 ^ (11 + S - j) * 3 ^ (expOf e a j + 2)) *
        2 ^ (j + 19)
      = 393218 * 3 ^ (expOf e a j + 2) *
          2 ^ ((11 + S - j) + (j + 19)) := by
        rw [pow_add]
        ring
    _ = 393218 * 3 ^ (expOf e a j) * (9 * 2 ^ 30 * 2 ^ S) := by
        rw [h1, pow_add, pow_add]
        ring
    _ = 393218 * 3 ^ (expOf e a j) *
          (9663676416 * 2 ^ S) := by
        rw [h2]

/-- Root width ratio is exactly the slope. -/
theorem width_ratio_root {e a S j : ℕ}
    (hj : j ≤ 11 + S) :
    (393218 * pairWidth e a S j : ℚ) / widthN S =
      slope (expOf e a j) j := by
  have hN : (widthN S : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (widthN_pos S)
  have h2 : ((2 : ℚ) ^ (j + 19)) ≠ 0 := by positivity
  unfold slope
  rw [div_eq_div_iff hN h2]
  have h := pairWidth_cleared (e := e) (a := a) (S := S)
    (j := j) hj
  have h' : ((393218 * pairWidth e a S j *
      2 ^ (j + 19) : ℕ) : ℚ) =
      ((393218 * 3 ^ (expOf e a j) * widthN S : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith [h']

/-- Child width ratio is exactly `2 * L_j / 3`. -/
theorem width_ratio_child {e a S j : ℕ}
    (hj : j ≤ 11 + S) :
    (393218 * childWidth e a S j : ℚ) / widthN S =
      2 * slope (expOf e a j) j / 3 := by
  have hN : (widthN S : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (widthN_pos S)
  have h3 : (3 : ℚ) * childWidth e a S j =
      2 * pairWidth e a S j := by
    have h := three_mul_childWidth e a S j
    have h' : ((3 * childWidth e a S j : ℕ) : ℚ) =
        ((2 * pairWidth e a S j : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [h']
  have hroot := width_ratio_root (e := e) (a := a) (S := S)
    (j := j) hj
  field_simp
  field_simp at hroot
  nlinarith [h3, hroot]

/-- Cleared visit-prune inequality from a ratio bound. -/
theorem prune_of_ratio_lt {c d : ℕ} (hd : 0 < d)
    (h : (393218 * c : ℚ) / d < 4) :
    393218 * c ≤ 4 * d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd'] at h
  have hnat : 393218 * c < 4 * d := by
    exact_mod_cast h
  omega

/-- Earliest slope hit through `J ≤ min (48, 11 + S)`:
the root or depth-one child candidate has both ratios
`< 4`, with cleared visit-prune inequalities. -/
theorem exists_candidate_lt_four_of_certThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (h : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J,
      (slope (expOf e a j) j < 4 ∧
        repRatio (baseB r) a j < 3902 / 1000 ∧
        (393218 * pairWidth e a S j : ℚ) / widthN S < 4 ∧
        max (repRatio (baseB r) a j)
          ((393218 * pairWidth e a S j : ℚ) / widthN S) < 4 ∧
        393218 * fwd a j ≤ 4 * baseB r ∧
        393218 * pairWidth e a S j ≤ 4 * widthN S) ∨
      (fwd a j % 3 = 2 ∧ slope (expOf e a j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * fwd a j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000 ∧
          (393218 * childWidth e a S j : ℚ) / widthN S < 4 ∧
          max ((393218 * u : ℚ) / baseB r)
            ((393218 * childWidth e a S j : ℚ) /
              widthN S) < 4 ∧
          393218 * u ≤ 4 * baseB r ∧
          393218 * childWidth e a S j ≤ 4 * widthN S) := by
  obtain ⟨j, hjJ, hj⟩ :=
    exists_rep_lt_of_certThrough he hJ hr ha h0 h
  have hjS : j ≤ 11 + S := le_trans hjJ hJS
  refine ⟨j, hjJ, ?_⟩
  rcases hj with ⟨hroot, hrep⟩ |
    ⟨hres, hchild, u, huodd, hu, hrep⟩
  · left
    have hwidth :
        (393218 * pairWidth e a S j : ℚ) / widthN S < 4 := by
      rw [width_ratio_root hjS]
      exact hroot
    have hrep4 : repRatio (baseB r) a j < 4 := by
      linarith [hrep]
    refine ⟨hroot, hrep, hwidth, max_lt hrep4 hwidth, ?_,
      prune_of_ratio_lt (widthN_pos S) hwidth⟩
    have hrep' :
        (393218 * fwd a j : ℚ) / baseB r < 4 := hrep4
    exact prune_of_ratio_lt (baseB_pos r) hrep'
  · right
    have hwidth :
        (393218 * childWidth e a S j : ℚ) / widthN S < 4 := by
      rw [width_ratio_child hjS]
      linarith [hchild]
    have hrep4 : (393218 * u : ℚ) / baseB r < 4 := by
      linarith [hrep]
    exact ⟨hres, hchild, u, huodd, hu, hrep, hwidth,
      max_lt hrep4 hwidth,
      prune_of_ratio_lt (baseB_pos r) hrep4,
      prune_of_ratio_lt (widthN_pos S) hwidth⟩

theorem exists_candidate_lt_four_arm1 {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) J) :
    ∃ j ≤ J,
      (slope (expOf 5 (arm1Start r) j) j < 4 ∧
        repRatio (baseB r) (arm1Start r) j < 3902 / 1000 ∧
        (393218 * pairWidth 5 (arm1Start r) S j : ℚ) /
          widthN S < 4 ∧
        max (repRatio (baseB r) (arm1Start r) j)
          ((393218 * pairWidth 5 (arm1Start r) S j : ℚ) /
            widthN S) < 4 ∧
        393218 * fwd (arm1Start r) j ≤ 4 * baseB r ∧
        393218 * pairWidth 5 (arm1Start r) S j ≤
          4 * widthN S) ∨
      (fwd (arm1Start r) j % 3 = 2 ∧
        slope (expOf 5 (arm1Start r) j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧
          3 * u + 1 = 2 * fwd (arm1Start r) j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000 ∧
          (393218 * childWidth 5 (arm1Start r) S j : ℚ) /
            widthN S < 4 ∧
          max ((393218 * u : ℚ) / baseB r)
            ((393218 * childWidth 5 (arm1Start r) S j : ℚ) /
              widthN S) < 4 ∧
          393218 * u ≤ 4 * baseB r ∧
          393218 * childWidth 5 (arm1Start r) S j ≤
            4 * widthN S) :=
  exists_candidate_lt_four_of_certThrough (Or.inl rfl) hJ hJS
    hr (by unfold arm1Start; omega) (repQ_zero_arm1 hr) h

theorem exists_candidate_lt_four_arm2 {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) J) :
    ∃ j ≤ J,
      (slope (expOf 7 (arm2Start r) j) j < 4 ∧
        repRatio (baseB r) (arm2Start r) j < 3902 / 1000 ∧
        (393218 * pairWidth 7 (arm2Start r) S j : ℚ) /
          widthN S < 4 ∧
        max (repRatio (baseB r) (arm2Start r) j)
          ((393218 * pairWidth 7 (arm2Start r) S j : ℚ) /
            widthN S) < 4 ∧
        393218 * fwd (arm2Start r) j ≤ 4 * baseB r ∧
        393218 * pairWidth 7 (arm2Start r) S j ≤
          4 * widthN S) ∨
      (fwd (arm2Start r) j % 3 = 2 ∧
        slope (expOf 7 (arm2Start r) j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧
          3 * u + 1 = 2 * fwd (arm2Start r) j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000 ∧
          (393218 * childWidth 7 (arm2Start r) S j : ℚ) /
            widthN S < 4 ∧
          max ((393218 * u : ℚ) / baseB r)
            ((393218 * childWidth 7 (arm2Start r) S j : ℚ) /
              widthN S) < 4 ∧
          393218 * u ≤ 4 * baseB r ∧
          393218 * childWidth 7 (arm2Start r) S j ≤
            4 * widthN S) :=
  exists_candidate_lt_four_of_certThrough (Or.inr rfl) hJ hJS
    hr (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr) h

end B17SlopeTests

#print axioms B17SlopeTests.three_mul_childWidth
#print axioms B17SlopeTests.pairWidth_cleared
#print axioms B17SlopeTests.width_ratio_root
#print axioms B17SlopeTests.width_ratio_child
#print axioms B17SlopeTests.exists_candidate_lt_four_of_certThrough
#print axioms B17SlopeTests.exists_candidate_lt_four_arm1
#print axioms B17SlopeTests.exists_candidate_lt_four_arm2
