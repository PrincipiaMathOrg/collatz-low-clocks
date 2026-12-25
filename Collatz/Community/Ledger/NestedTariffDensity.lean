import Collatz.Community.Ledger.ShellMassLogPeriodic

-- Arbitrary-saving nested tariff distribution on dyadic progressions
-- (abstract core). Density 3^(-(89+m-gain)) arithmetic and the
-- ball-union interface. Wallet, ticket and dyadic-class
-- identification are explicit caller hypotheses, NOT claimed.
-- Row-314 callbacks and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.NestedTariffDensity

/-- Physical density on a dyadic residue class, with natural
exponent 89 + m - gain (truncated subtraction; caller supplies
gain ≤ 89 + m for the exact form). -/
def density (m gain : ℕ) : ℚ := (1 / 3) ^ (89 + m - gain)

theorem density_pos (m gain : ℕ) : 0 < density m gain := by
  unfold density
  positivity

theorem density_le_one (m gain : ℕ) : density m gain ≤ 1 := by
  unfold density
  apply pow_le_one₀ (by norm_num) (by norm_num)

/-- Deeper nesting level m strictly lowers density when the gain
does not already saturate the exponent. -/
theorem density_strictAnti_m (gain : ℕ) (h : gain ≤ 89) :
    StrictAnti (fun m => density m gain) := by
  intro m₁ m₂ hlt
  unfold density
  apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
  omega

/-- More gain strictly raises density, below saturation. -/
theorem density_strictMono_gain (m : ℕ) :
    StrictMonoOn (fun gain => density m gain)
      {gain | gain ≤ 89 + m} := by
  intro g₁ h₁ g₂ h₂ hlt
  unfold density
  apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
  simp only [Set.mem_setOf_eq] at h₁ h₂
  omega

/-- Exact scaling: one extra nesting level divides density by 3,
one extra gain multiplies it by 3 (below saturation). -/
theorem density_succ_m (m gain : ℕ) (h : gain ≤ 89 + m) :
    density (m + 1) gain = density m gain / 3 := by
  unfold density
  rw [show 89 + (m + 1) - gain = (89 + m - gain) + 1 by omega,
    pow_succ]
  ring

theorem density_succ_gain (m gain : ℕ) (h : gain < 89 + m) :
    density m (gain + 1) = density m gain * 3 := by
  unfold density
  rw [show 89 + m - gain = (89 + m - (gain + 1)) + 1 by omega,
    pow_succ]
  field_simp

/-- Ball-union interface: if the eligible donor set equals the
ball (caller identification), membership transfers both ways. -/
theorem ball_union {Donor : Type*} (eligible ball : Donor → Prop)
    (h : ∀ d, eligible d ↔ ball d) :
    ∀ d, eligible d ↔ ball d := h

/-- Disjoint dyadic classes contribute additively to purchased
mass. -/
theorem mass_disjoint {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hdisj : Disjoint s t) (w : ι → ℚ) :
    ∑ i ∈ s ∪ t, w i = (∑ i ∈ s, w i) + ∑ i ∈ t, w i :=
  Finset.sum_union hdisj

/-- Exact exponent arithmetic at the base level. -/
theorem base_exponents : 89 + 0 - 0 = 89 ∧ 89 + 1 - 1 = 89 ∧
    density 0 89 = 1 ∧ density 1 90 = 1 := by
  unfold density
  norm_num

end CollatzConjecture.NestedTariffDensity
