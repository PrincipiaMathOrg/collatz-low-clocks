import Mathlib

/-!
# Height-one additive original payment: abstract core

Part `lean-41d2493f5b53`.  Abstract clock/residue core: for
`K ≥ 240` the signed donor clock `K - 117` is positive, the owner
clock `K + 225` exceeds it by exactly `342`, the whole-subprogression
Paid bound `K + 5923 + 144 * s` exceeds the owner clock by
`5698 + 144 * s` and dominates the certified explicit subclass
clock `K + 511`; the grade-1 fee-cap residue `320914 mod 419904`
is even and below the modulus; the two controller grades satisfy
`156 = 42 + 114`; a failure count bounded by a constant has
density tending to zero.

Explicit remaining, not proved here: grade-1 fee cap, dyadic
shell, controllers at grades 42 and 156, whole physical
subprogression Paid instantiation, and the PairedWalkDensity /
odd-unit marginal failure limit, toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace HeightOneAdditiveCore

open Filter Topology

/-- Donor clock positivity at `K ≥ 240`. -/
theorem donor_clock_pos {K : ℤ} (hK : 240 ≤ K) : 0 < K - 117 := by
  omega

/-- Owner-minus-donor clock gap is exactly `342`. -/
theorem owner_donor_gap (K : ℤ) : (K + 225) - (K - 117) = 342 := by
  ring

/-- Paid bound exceeds owner clock by `5698 + 144 * s`. -/
theorem paid_bound_gap (K s : ℤ) :
    (K + 5923 + 144 * s) - (K + 225) = 5698 + 144 * s := by ring

/-- Certified explicit subclass clock `K + 511` is dominated by
the whole-subprogression Paid bound for `s ≥ 0`. -/
theorem subclass_le_paid_bound {K s : ℤ} (hs : 0 ≤ s) :
    K + 511 ≤ K + 5923 + 144 * s := by omega

/-- Paid bound is additive in `K`: increasing `K` by `t` increases
the bound by exactly `t` (no growing slope grade). -/
theorem paid_bound_additive (K s t : ℤ) :
    (K + t + 5923 + 144 * s) - (K + 5923 + 144 * s) = t := by ring

/-- Fee-cap residue facts: even, below modulus, and the modulus
factors as `419904 = 64 * 6561 = 2^6 * 3^8`. -/
theorem residue_facts :
    320914 % 419904 = 320914 ∧ Even 320914 ∧
      419904 = 2 ^ 6 * 3 ^ 8 := by
  refine ⟨by norm_num, ⟨160457, by norm_num⟩, by norm_num⟩

/-- Controller grade relation. -/
theorem controller_grades : 156 = 42 + 114 ∧ 42 < 156 := by
  constructor <;> norm_num

/-- Odd `s`-bit class: `s` odd gives `144 * s ≡ 144 [MOD 288]`. -/
theorem odd_s_mod {s : ℤ} (hs : Odd s) :
    144 * s ≡ 144 [ZMOD 288] := by
  obtain ⟨m, hm⟩ := hs
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-m, by omega⟩

/-- Uniform density consequence core: a failure count bounded by
a constant `C` has density tending to zero. -/
theorem failure_density_zero {fail : ℕ → ℝ} {C : ℝ}
    (hbound : ∀ n, |fail n| ≤ C) :
    Tendsto (fun n : ℕ => fail n / n) atTop (𝓝 0) := by
  have hC : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat C
  apply squeeze_zero_norm' _ hC
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hbound n) hnR.le

end HeightOneAdditiveCore
