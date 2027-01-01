import Mathlib

namespace QBCdeaPerDelta21

/-- Per-delta CDEA thresholds `thr_D` for `D = 21..28`
(note n-cb4e40aa98), as exact rationals. -/
def thr : ℕ → ℚ
  | 21 => 2199023255552 / 21883795847181541845
  | 22 => 730300911083912361718 / 11014475430667850821404886149
  | 23 => 87960930222080 / 2954312627385996498771
  | 24 => 351843720888320 / 26588814042298154488299
  | 25 => 178422352085223600581506 / 21412141356069275470509684017727
  | 26 => 562949953421312 / 143579597031715559674869
  | 27 => 2251799813685248 / 1292216375818714827469725
  | 28 => 43602194613818556492418150 / 41625203075365774403942265180977613
  | _ => 0

theorem thr_pos (D : ℕ) (hD : 21 ≤ D ∧ D ≤ 28) : 0 < thr D := by
  obtain ⟨h1, h2⟩ := hD
  interval_cases D <;> norm_num [thr]

theorem thr_lt_two (D : ℕ) (hD : 21 ≤ D ∧ D ≤ 28) : thr D < 2 := by
  obtain ⟨h1, h2⟩ := hD
  interval_cases D <;> norm_num [thr]

/-- The thresholds strictly decrease across the table. -/
theorem thr_strictAnti :
    thr 28 < thr 27 ∧ thr 27 < thr 26 ∧ thr 26 < thr 25 ∧
    thr 25 < thr 24 ∧ thr 24 < thr 23 ∧ thr 23 < thr 22 ∧
    thr 22 < thr 21 := by
  norm_num [thr]

/-- Hence every threshold in the table is below `thr 21`, and the
admissible `c`-range `[thr D, 2)` is nonempty for each `D`. -/
theorem thr_range_nonempty (D : ℕ) (hD : 21 ≤ D ∧ D ≤ 28) :
    ∃ c : ℚ, thr D ≤ c ∧ c < 2 :=
  ⟨thr D, le_refl _, thr_lt_two D hD⟩

/-- Identification-hypothesis consumer.  The beta word values
(`v₀ = 0`, step `v ↦ (3^q v + c_t)/2`) and the paper proof
(n-cb4e40aa98) that CDEA is dominated by the ACDE/DEAC/EACD partners
once `c ≥ thr D` enter as the explicit hypothesis `hident`; this
file does not establish that identification.  Given it, for every
`D ∈ [21,28]`, every `delta ≥ D` and every `c` with
`thr D ≤ c < 2`, the CDEA value is at most the partner maximum.
Monotonicity of the table means the `D = 21` threshold is the
strongest hypothesis in the range. -/
theorem cdea_le_max_partners21
    (betaCDEA partnerMax : ℕ → ℚ → ℚ)
    (hident : ∀ D delta : ℕ, 21 ≤ D → D ≤ 28 → D ≤ delta →
      ∀ c : ℚ, thr D ≤ c → c < 2 →
        betaCDEA delta c ≤ partnerMax delta c)
    (D delta : ℕ) (hD : 21 ≤ D ∧ D ≤ 28) (hdelta : D ≤ delta)
    (c : ℚ) (hc : thr D ≤ c) (hc2 : c < 2) :
    betaCDEA delta c ≤ partnerMax delta c :=
  hident D delta hD.1 hD.2 hdelta c hc hc2

end QBCdeaPerDelta21
