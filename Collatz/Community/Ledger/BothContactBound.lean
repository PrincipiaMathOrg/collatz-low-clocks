import Mathlib

namespace CollatzConjecture.BothContactBound

open Finset

/-- The lower-union density beats the threshold, exactly. -/
theorem lower_density_beats_threshold :
    (814 : ℝ) / 177147 < 19 / 4096 := by
  norm_num

/-- Counting core of the bounded both-contact exclusion: a family of
classes each of density at most `1/50000` whose total density beats
`814/177147` has at least `230` classes. (Exact threshold:
`50000 * 814 / 177147 = 229.75...`.) -/
theorem at_least_230_classes {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ I, d i ≤ 1 / 50000)
    (hbeat : (814 : ℝ) / 177147 < ∑ i ∈ I, d i) :
    230 ≤ I.card := by
  by_contra h
  have hcard : I.card ≤ 229 := by omega
  have hsum : ∑ i ∈ I, d i ≤ (I.card : ℝ) * (1 / 50000) := by
    calc ∑ i ∈ I, d i ≤ ∑ _i ∈ I, (1 / 50000 : ℝ) :=
          Finset.sum_le_sum hd
      _ = (I.card : ℝ) * (1 / 50000) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (I.card : ℝ) ≤ 229 := by exact_mod_cast hcard
  have hle : (I.card : ℝ) * (1 / 50000) ≤ 229 * (1 / 50000) := by
    apply mul_le_mul_of_nonneg_right hcardR
    norm_num
  have h229 : (229 : ℝ) * (1 / 50000) ≤ 814 / 177147 := by norm_num
  linarith

/-- Contrapositive form: with at most `229` classes of density at most
`1/50000`, the total density cannot beat `814/177147`. No claim is made
about classes of larger denominator (no tail impossibility). -/
theorem at_most_229_cannot_beat {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ I, d i ≤ 1 / 50000) (hcard : I.card ≤ 229) :
    ∑ i ∈ I, d i ≤ 814 / 177147 := by
  by_contra h
  have hbeat : (814 : ℝ) / 177147 < ∑ i ∈ I, d i := lt_of_not_ge h
  have := at_least_230_classes I d hd hbeat
  omega

/-- The searched-scope scalars as exact arithmetic: `7122` lower hits
with `0` upper hits is a strict separation in the searched scope only. -/
theorem searched_scope_separation : 0 < 7122 ∧ (7122 : ℕ) - 0 = 7122 := by
  constructor <;> norm_num

end CollatzConjecture.BothContactBound
