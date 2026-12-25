import Mathlib

namespace CollatzConjecture.FootSisterPhaseObstruction

open Finset

/-- The two lower-suffix families have `256 + 512 = 768` phases when
disjoint. Certification of the suffixes is an explicit hypothesis. -/
theorem phase_count {ι : Type*} [DecidableEq ι]
    (A B : Finset ι)
    (hA : A.card = 256) (hB : B.card = 512)
    (hdisj : Disjoint A B) :
    (A ∪ B).card = 768 := by
  rw [Finset.card_union_of_disjoint hdisj, hA, hB]

/-- Mixed-period contact separation: first upper contact at `j+11`
versus `j+7` is a four-clock gap, so no single uniform contact offset
serves both families. -/
theorem contact_gap {j : ℤ} :
    (j + 11) - (j + 7) = 4 ∧ j + 7 ≠ j + 11 := by
  constructor <;> omega

/-- No uniform independent-clock offset can equal both first-contact
offsets `11` and `7`. -/
theorem no_uniform_offset :
    ¬ ∃ c : ℤ, c = 11 ∧ c = 7 := by
  rintro ⟨c, h1, h2⟩
  omega

/-- The original footprint condition `v ≡ 0 [MOD 3^30]` in divisibility
form, with the exact modulus. -/
theorem footprint_modulus :
    3 ^ 30 = 205891132094649 := by
  norm_num

theorem footprint_dvd {v : ℤ} (hv : v % 3 ^ 30 = 0) :
    (3 : ℤ) ^ 30 ∣ v :=
  Int.dvd_of_emod_eq_zero hv

/-- Combined core: `768` disjoint phases, four-clock mixed-period gap,
and no uniform contact offset. Physical Paid certification and the
signed slope-gap necessity remain explicit external inputs. -/
theorem combined {ι : Type*} [DecidableEq ι]
    (A B : Finset ι)
    (hA : A.card = 256) (hB : B.card = 512)
    (hdisj : Disjoint A B) {j : ℤ} :
    (A ∪ B).card = 768 ∧ (j + 11) - (j + 7) = 4 ∧
      ¬ ∃ c : ℤ, c = 11 ∧ c = 7 :=
  ⟨phase_count A B hA hB hdisj, (contact_gap).1, no_uniform_offset⟩

end CollatzConjecture.FootSisterPhaseObstruction
