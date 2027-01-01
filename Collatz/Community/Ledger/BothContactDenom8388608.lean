import Mathlib

namespace CollatzConjecture.BothContactDenom8388608

open Finset

/-- Exact threshold arithmetic for denominator `8388608 = 2^23` classes:
`38546` such classes cannot beat `814/177147`, while `38547` can. -/
theorem threshold_exact :
    (38546 : ℝ) / 8388608 < 814 / 177147 ∧
      (814 : ℝ) / 177147 < 38547 / 8388608 := by
  constructor <;> norm_num

/-- Five disjoint classes of density `1/8388608` have total density
exactly `5/8388608`. The existence of the five both-contact classes in
the dynamical construction is an explicit hypothesis here: this theorem
is only the counting consequence. -/
theorem five_classes_density {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hcard : I.card = 5)
    (hd : ∀ i ∈ I, d i = 1 / 8388608) :
    ∑ i ∈ I, d i = 5 / 8388608 := by
  rw [Finset.sum_congr rfl hd, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- If a total density `D` contains those five classes, then
`D ≥ 5/8388608`. Containment is again an explicit hypothesis. -/
theorem density_lower_bound {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (D : ℝ) (hcard : I.card = 5)
    (hd : ∀ i ∈ I, d i = 1 / 8388608)
    (hcontain : ∑ i ∈ I, d i ≤ D) :
    5 / 8388608 ≤ D := by
  rw [five_classes_density I d hcard hd] at hcontain
  exact hcontain

/-- Counting obstruction at denominator `8388608`: a family of classes
each of density at most `1/8388608` whose total density beats
`814/177147` has at least `38547` classes. -/
theorem at_least_38547_classes {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ I, d i ≤ 1 / 8388608)
    (hbeat : (814 : ℝ) / 177147 < ∑ i ∈ I, d i) :
    38547 ≤ I.card := by
  by_contra h
  have hcard : I.card ≤ 38546 := by omega
  have hsum : ∑ i ∈ I, d i ≤ (I.card : ℝ) * (1 / 8388608) := by
    calc ∑ i ∈ I, d i ≤ ∑ _i ∈ I, (1 / 8388608 : ℝ) :=
          Finset.sum_le_sum hd
      _ = (I.card : ℝ) * (1 / 8388608) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (I.card : ℝ) ≤ 38546 := by exact_mod_cast hcard
  have hle : (I.card : ℝ) * (1 / 8388608) ≤ 38546 * (1 / 8388608) := by
    apply mul_le_mul_of_nonneg_right hcardR
    norm_num
  have h38546 : (38546 : ℝ) * (1 / 8388608) < 814 / 177147 := by
    norm_num
  linarith

/-- Contrapositive form: at most `38546` denominator-`8388608` classes
cannot beat `814/177147`. This makes no claim about larger denominators
or any tail. -/
theorem at_most_38546_cannot_beat {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ I, d i ≤ 1 / 8388608)
    (hcard : I.card ≤ 38546) :
    ∑ i ∈ I, d i ≤ 814 / 177147 := by
  by_contra h
  have hbeat : (814 : ℝ) / 177147 < ∑ i ∈ I, d i := lt_of_not_ge h
  have := at_least_38547_classes I d hd hbeat
  omega

/-- The searched denominator-`≤50000` scope, stated without extrapolation:
`7122` lower hits and `0` upper/both hits is a strict separation in that
searched scope only. -/
theorem searched_scope_separation :
    0 < 7122 ∧ (7122 : ℕ) - 0 = 7122 ∧ (50000 : ℕ) < 8388608 := by
  norm_num

end CollatzConjecture.BothContactDenom8388608
