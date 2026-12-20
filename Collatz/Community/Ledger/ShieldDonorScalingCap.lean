import Mathlib

/-!
Shield-donor scaling cap and slope forcing (lean-ea7773d23279, n-684b9da5f3).

Staged abstract slice:
(1) Restricting a density-1 donor to a subprogression `z = a mod k` admits
    absolute z-density at most `1/k`; beating `814/177147` forces `k <= 217`
    since `814*217 = 176638 < 177147 < 177452 = 814*218`.
(2) Single-contact affine donor/buyer slope equality
    `3^oq * S / 2^q = 3^op * t / 2^p` forces the cross-multiplied identity
    and the ratio `S/t = 2^(q-p) * 3^(op-oq)`; admitted h-density is at
    most admitted z-density divided by the h-slope `s = S/288`.
(3) The candidate donor `C(z) = 424 + 576*z` satisfies
    `C(z) = 40 + 64*(6+9*z)`, `C(z) % 9 = 1`, `C(z) % 576 = 424`,
    `C(z) % 64 = 40` for all `z`.

Connection: toward `noDivergentOrbit`/`noNontrivialCycle` via row-314
Q(B) at Row314ResidualBuyerRank.rank. This file does NOT establish the
concrete Shield/Foot/Keep predicates for `C(z)`, any contact existence or
non-existence, callbacks, or ChartAsk; those remain for the concrete stage.
-/

namespace ShieldDonorScalingCap

/-- Beating the cap `814/177147` with density `1/k` forces `k <= 217`. -/
theorem cap_le_of_density_gt {k : ℕ} (hk : 0 < k)
    (h : (814 : ℚ) / 177147 < 1 / (k : ℚ)) : k ≤ 217 := by
  by_contra hcon
  push_neg at hcon
  have hk218 : (218 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hcon
  have h1 : (1 : ℚ) / (k : ℚ) ≤ 1 / 218 :=
    one_div_le_one_div_of_le (by norm_num) hk218
  have h2 : (1 : ℚ) / 218 ≤ 814 / 177147 := by norm_num
  linarith

/-- At `k >= 218` the restricted density `1/k` does not beat the cap. -/
theorem density_le_of_cap_ge {k : ℕ} (hk : 218 ≤ k) :
    (1 : ℚ) / (k : ℚ) ≤ 814 / 177147 := by
  have hk218 : (218 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have h1 : (1 : ℚ) / (k : ℚ) ≤ 1 / 218 :=
    one_div_le_one_div_of_le (by norm_num) hk218
  have h2 : (1 : ℚ) / 218 ≤ 814 / 177147 := by norm_num
  linarith

/-- The cap threshold is sharp at the integer level:
`1/217` beats `814/177147` and `1/218` does not. -/
theorem cap_threshold_sharp :
    (814 : ℚ) / 177147 < 1 / 217 ∧ (1 : ℚ) / 218 ≤ 814 / 177147 := by
  constructor <;> norm_num

/-- Slope equality at clocks `(p, q)` with odd-counts `(op, oq)`,
cross-multiplied: `3^oq * S * 2^p = 3^op * t * 2^q`. -/
theorem slope_cross {S t : ℚ} {p q op oq : ℕ}
    (h : (3 : ℚ) ^ oq * S / 2 ^ q = 3 ^ op * t / 2 ^ p) :
    (3 : ℚ) ^ oq * S * 2 ^ p = 3 ^ op * t * 2 ^ q := by
  have h2p : ((2 : ℚ) ^ p) ≠ 0 := pow_ne_zero p (by norm_num)
  have h2q : ((2 : ℚ) ^ q) ≠ 0 := pow_ne_zero q (by norm_num)
  field_simp at h
  linear_combination h

/-- Slope forcing: `S/t = 2^(q-p) * 3^(op-oq)` as rational powers. -/
theorem slope_ratio {S t : ℚ} (ht : t ≠ 0) {p q op oq : ℕ}
    (h : (3 : ℚ) ^ oq * S / 2 ^ q = 3 ^ op * t / 2 ^ p) :
    S / t = (2 : ℚ) ^ ((q : ℤ) - p) * 3 ^ ((op : ℤ) - oq) := by
  have hcross := slope_cross h
  have h2p : ((2 : ℚ) ^ p) ≠ 0 := pow_ne_zero p (by norm_num)
  have h3oq : ((3 : ℚ) ^ oq) ≠ 0 := pow_ne_zero oq (by norm_num)
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0),
    zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  field_simp
  linear_combination hcross

/-- Admitted h-density is at most admitted z-density over the h-slope. -/
theorem h_density_le {dh dz s : ℚ} (hs : 0 < s) (h : dh * s ≤ dz) :
    dh ≤ dz / s :=
  (le_div_iff₀ hs).mpr h

/-- Depth-12 illustration: h-slope `2^23 * 3^12 = 4458050224128` and the
admitted h-density `(814/177147)/4458050224128 < 2.3e-15`. -/
theorem depth12_slope : (2 : ℕ) ^ 23 * 3 ^ 12 = 4458050224128 := by norm_num

theorem depth12_density :
    ((814 : ℚ) / 177147) / 4458050224128 < 23 / 10 ^ 16 := by norm_num

/-- The candidate Shield donor `C(z) = 424 + 576*z`. -/
def donorC (z : ℕ) : ℕ := 424 + 576 * z

/-- `C(z)` is the `40 + 64*w` family at `w = 6 + 9*z`. -/
theorem donorC_eq (z : ℕ) : donorC z = 40 + 64 * (6 + 9 * z) := by
  unfold donorC
  ring

theorem donorC_mod_nine (z : ℕ) : donorC z % 9 = 1 := by
  unfold donorC
  omega

theorem donorC_mod_576 (z : ℕ) : donorC z % 576 = 424 := by
  unfold donorC
  omega

theorem donorC_mod_64 (z : ℕ) : donorC z % 64 = 40 := by
  unfold donorC
  omega

end ShieldDonorScalingCap
