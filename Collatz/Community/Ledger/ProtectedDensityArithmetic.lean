import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ProtectedDensityArithmetic

/-- Total odd density at `J = 5k`, with `k+1` forced odds and `o` post odds,
is below `0.62 = 31/50` iff `o < 2.1k - 1 = 21k/10 - 1`. -/
theorem total_density_iff {k o : ℕ} (hk : 0 < k) :
    ((k + 1 + o : ℚ) / (5 * k) < 31 / 50) ↔
      (o : ℚ) < 21 * k / 10 - 1 := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  constructor
  · intro h; rw [div_lt_iff₀ (by positivity : (0:ℚ) < 5 * k)] at h; linarith
  · intro h; rw [div_lt_iff₀ (by positivity : (0:ℚ) < 5 * k)]; linarith

/-- The total-density hypothesis implies post density below `0.525 = 21/40`
on the exact remaining `4k-1` steps. -/
theorem post_density_of_total {k o : ℕ} (hk : 0 < k)
    (h : (k + 1 + o : ℚ) / (5 * k) < 31 / 50) :
    (o : ℚ) / (4 * k - 1) < 21 / 40 := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have ho : (o : ℚ) < 21 * k / 10 - 1 := (total_density_iff hk).mp h
  have hk1 : (1:ℚ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by linarith : (0:ℚ) < 4 * k - 1)]
  linarith

/-- Exact post-density threshold on `4k-1` steps. This is strictly weaker
than `o < 21k/10 - 1` in general. -/
theorem post_density_iff {k o : ℕ} (hk : 0 < k) :
    ((o : ℚ) / (4 * k - 1) < 21 / 40) ↔
      (o : ℚ) < 21 * k / 10 - 21 / 40 := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hk1 : (1:ℚ) ≤ k := by exact_mod_cast hk
  constructor
  · intro h; rw [div_lt_iff₀ (by linarith : (0:ℚ) < 4 * k - 1)] at h; linarith
  · intro h; rw [div_lt_iff₀ (by linarith : (0:ℚ) < 4 * k - 1)]; linarith

/-- Boundary counterexample to the converse with denominator `4k-1`:
`k=6, o=12` has post density `12/23 < 21/40`, but total density
`19/30` is not below `31/50`, and `o < 21k/10-1` fails. -/
theorem post_density_not_total_counterexample :
    ((12 : ℚ) / (4 * 6 - 1) < 21 / 40) ∧
    ¬ ((6 + 1 + 12 : ℚ) / (5 * 6) < 31 / 50) ∧
    ¬ ((12 : ℚ) < 21 * 6 / 10 - 1) := by
  norm_num

/-- If post density is instead measured over `4k` steps, its exact threshold
is `o < 21k/10`, again weaker by `1` than the total-density threshold. -/
theorem post_density_four_k_iff {k o : ℕ} (hk : 0 < k) :
    ((o : ℚ) / (4 * k) < 21 / 40) ↔ (o : ℚ) < 21 * k / 10 := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  constructor
  · intro h; rw [div_lt_iff₀ (by positivity : (0:ℚ) < 4 * k)] at h; linarith
  · intro h; rw [div_lt_iff₀ (by positivity : (0:ℚ) < 4 * k)]; linarith

/-- Explicit eventual hypothesis form: existence of `K0` such that every
`k ≥ K0` satisfies the exact total-density threshold. This packages the
hypothesis only; it does not prove it for any protected orbit. -/
def EventualProtectedDensity (o : ℕ → ℕ) : Prop :=
  ∃ K0, ∀ k ≥ K0, (o k : ℚ) < 21 * k / 10 - 1

theorem eventual_iff_total_density {o : ℕ → ℕ} :
    EventualProtectedDensity o ↔
      ∃ K0, ∀ k ≥ K0, 0 < k →
        ((k + 1 + o k : ℚ) / (5 * k) < 31 / 50) := by
  constructor
  · rintro ⟨K0, hK⟩
    exact ⟨K0, fun k hk hkpos => (total_density_iff hkpos).mpr (hK k hk)⟩
  · rintro ⟨K0, hK⟩
    refine ⟨max K0 1, fun k hk => ?_⟩
    have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right K0 1) hk)
    exact (total_density_iff hkpos).mp (hK k (le_trans (le_max_left K0 1) hk) hkpos)

end ProtectedDensityArithmetic
