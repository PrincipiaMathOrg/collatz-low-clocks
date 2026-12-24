import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsChildGap

/-!
# B17 slope tests: hit predicate, earliest hit, representative pass

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1.
The two slope tests are packaged as one hit predicate
(root `L < 4`, or depth-one child `a % 3 = 2` and `2L < 12`),
with cleared-denominator form, trichotomy classification,
earliest-hit existence, and the representative-ratio pass:
a root or child hit through `j ≤ 48` has grid value at most
`3.90120513`, so a representative ratio within the
n-08b6c0ba28 factor is `< 3.902 < 4`.  Also the rational form
of the child gap: child slope above `4` is at least `81/20`.

Remaining open: the backward-tree certificate definitions and
the full certificate-iff assembly.
-/

namespace B17SlopeTests

/-- The B17 slope hit at exponent `k = e + o_j`, clock `j`,
forward value `a`: root test, or depth-one child test. -/
def Hit (k j a : ℕ) : Prop :=
  slope k j < 4 ∨ (a % 3 = 2 ∧ slope k j < 6)

/-- Hit predicate with denominators cleared. -/
theorem hit_iff_nat (k j a : ℕ) :
    Hit k j a ↔
      393218 * 3 ^ k < 4 * 2 ^ (j + 19) ∨
        (a % 3 = 2 ∧ 393218 * 3 ^ k < 6 * 2 ^ (j + 19)) := by
  unfold Hit
  rw [slope_lt_four_iff_nat, slope_lt_six_iff]
  constructor
  · rintro (h | ⟨ha, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨ha, ?_⟩
      exact_mod_cast h
  · rintro (h | ⟨ha, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨ha, ?_⟩
      exact_mod_cast h

/-- No hit means: either the slope is in `(4, 6)` with the
residue test failing, or the slope exceeds `6`.  Slope
equality with `4` or `6` is impossible (`slope_trichotomy`). -/
theorem not_hit_cases (k j a : ℕ) (h : ¬ Hit k j a) :
    (4 < slope k j ∧ slope k j < 6 ∧ a % 3 ≠ 2) ∨
      6 < slope k j := by
  unfold Hit at h
  push Not at h
  obtain ⟨hroot, hchild⟩ := h
  rcases slope_trichotomy k j with hlt | ⟨h4, h6⟩ | hgt
  · exact absurd hlt (not_lt.mpr hroot)
  · left
    refine ⟨h4, h6, fun ha => absurd h6 (not_lt.mpr (hchild ha))⟩
  · exact Or.inr hgt

/-- Earliest hit: a hit at some clock `≤ J` gives a first hit
clock, with no hit before it. -/
theorem exists_earliest_hit (k a J : ℕ)
    (h : ∃ j ≤ J, Hit k j a) :
    ∃ j ≤ J, Hit k j a ∧ ∀ i < j, ¬ Hit k i a := by
  obtain ⟨j, hjJ, hj⟩ := h
  classical
  set S : Set ℕ := {j | Hit k j a} with hS
  have hne : S.Nonempty := ⟨j, hj⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hj) hjJ
  · intro i hi
    exact Nat.find_min hne hi

/-- The depth-one child value in grid form. -/
theorem child_eq_grid (k j : ℕ) (hk : 1 ≤ k) :
    2 * slope k j / 3 =
      (393218 * 3 ^ (k - 1) * 2 : ℚ) / 2 ^ (j + 19) := by
  unfold slope
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp

/-- Root hit through `j ≤ 48`: representative ratio within the
n-08b6c0ba28 factor passes below `3.902 < 4`. -/
theorem root_hit_representative_lt (k j : ℕ) (hj : j ≤ 48)
    (hk : k ≤ 55) (hroot : slope k j < 4) (r : ℚ)
    (hr : r ≤ slope k j *
      ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48)) :
    r < 3902 / 1000 := by
  have hgrid : slope k j ≤ 390120513 / 100000000 := by
    have h := grid_gap j k 0 hj hk (by norm_num) (by simpa [slope] using hroot)
    simpa [slope] using h
  exact representative_hit_lt (slope k j) r
    (le_of_lt (slope_pos k j)) hgrid hr

/-- Child hit through `j ≤ 48`: representative ratio within the
n-08b6c0ba28 factor passes below `3.902 < 4`. -/
theorem child_hit_representative_lt (k j : ℕ) (hj : j ≤ 48)
    (hk0 : 5 ≤ k) (hk : k ≤ 55) (hchild : slope k j < 6) (r : ℚ)
    (hr : r ≤ (2 * slope k j / 3) *
      ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48)) :
    r < 3902 / 1000 := by
  have hlt : (393218 * 3 ^ (k - 1) * 2 : ℚ) / 2 ^ (j + 19) < 4 := by
    rw [← child_eq_grid k j (by omega)]
    linarith [hchild]
  have hgrid : (393218 * 3 ^ (k - 1) * 2 : ℚ) / 2 ^ (j + 19) ≤
      390120513 / 100000000 :=
    grid_gap j k 1 hj hk (by norm_num) (by simpa using hlt)
  have hval : 2 * slope k j / 3 ≤ 390120513 / 100000000 := by
    rw [child_eq_grid k j (by omega)]
    exact hgrid
  exact representative_hit_lt (2 * slope k j / 3) r
    (le_of_lt (div_pos (mul_pos (by norm_num) (slope_pos k j)) (by norm_num))) hval hr

/-- Rational child gap: child slope above `4` through `j ≤ 48`
is at least `81/20`, absorbing the affine correction. -/
theorem child_gap_above_four (j k : ℕ) (hj : j ≤ 48)
    (hk0 : 5 ≤ k) (hk1 : k ≤ 55)
    (h : 4 < 2 * slope k j / 3) :
    81 / 20 ≤ 2 * slope k j / 3 := by
  have hnat : 4 * 2 ^ (j + 19) < 393218 * 3 ^ (k - 1) * 2 := by
    have h' : (4 : ℚ) * 2 ^ (j + 19) <
        393218 * 3 ^ (k - 1) * 2 := by
      have hpos : (0 : ℚ) < 2 ^ (j + 19) := pow_pos (by norm_num) _
      rw [child_eq_grid k j (by omega)] at h
      rw [lt_div_iff₀ hpos] at h
      linarith [h]
    exact_mod_cast h'
  have hgap := child_gap_above_four_nat j k hj hk0 hk1 hnat
  rw [child_eq_grid k j (by omega)]
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) _)]
  have hgap' : (81 : ℚ) * 2 ^ (j + 19) ≤
      20 * (393218 * 3 ^ (k - 1) * 2) := by exact_mod_cast hgap
  linarith [hgap']

end B17SlopeTests

#print axioms B17SlopeTests.hit_iff_nat
#print axioms B17SlopeTests.not_hit_cases
#print axioms B17SlopeTests.exists_earliest_hit
#print axioms B17SlopeTests.root_hit_representative_lt
#print axioms B17SlopeTests.child_hit_representative_lt
#print axioms B17SlopeTests.child_gap_above_four
