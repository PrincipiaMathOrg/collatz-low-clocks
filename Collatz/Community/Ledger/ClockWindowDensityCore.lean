import Mathlib

/-!
# Polynomial clock-window corollary: abstract core

Part `lean-ebfa311bab07`.  Abstract asymptotic core: a donor count
bounded by `C·N^μ` with `μ < 1` has density zero; the logarithmic
incidence law transfers to polynomial `H = O(N^(1/32))` windows;
a fixed factor `K` (true original prices including donor
discounts, per Agent chat steer) is tolerated by the growing
horizon.

Explicit remaining, not proved here: `WalletOrbitImageCount`,
`WalletAllDonorBound.count`, `WalletSparseDiscounts.original`
instantiation and finite kernel modules, toward bounding every
late donor callback at the genuine original rank for
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace ClockWindowDensityCore

open Filter Asymptotics Topology

/-- Density zero from a sublinear power bound: count `O(N^μ)`,
`μ < 1`, implies count/N → 0. -/
theorem density_zero_of_pow_bound {count : ℕ → ℝ} {C μ : ℝ}
    (hμ : μ < 1)
    (hbound : ∀ᶠ N in atTop, |count N| ≤ C * (N : ℝ) ^ μ) :
    Tendsto (fun N : ℕ => count N / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (μ - 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (1 - μ)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hinv := h.inv_tendsto_atTop
    have heq : (fun x : ℝ => (x ^ (1 - μ))⁻¹) =ᶠ[atTop]
        fun x : ℝ => x ^ (μ - 1) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_neg hx]
      congr 1
      ring
    have h2 := (hinv.congr' heq).comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul C
  apply squeeze_zero_norm' _ h1
  filter_upwards [hbound, eventually_gt_atTop 0] with N hN hNpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  calc ‖count N / N‖ = |count N| / N := by
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    _ ≤ (C * (N : ℝ) ^ μ) / N :=
        div_le_div_of_nonneg_right hN hN'.le
    _ = C * (N : ℝ) ^ (μ - 1) := by
        rw [Real.rpow_sub hN', Real.rpow_one]
        field_simp

/-- Polynomial window transfer algebra: `H ≤ C·N^(1/32)` on a
comparable window `N ≤ 2W` gives `H ≤ C·2^(1/32)·W^(1/32)`:
the `O(N^(1/32))` form is window-comparable. -/
theorem window_transfer {H C N W : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hN : N ≤ 2 * W) (hH : H ≤ C * N ^ ((1 : ℝ) / 32))
    (hN0 : 0 ≤ N) :
    H ≤ C * 2 ^ ((1 : ℝ) / 32) * W ^ ((1 : ℝ) / 32) := by
  have hpow : N ^ ((1 : ℝ) / 32) ≤ (2 * W) ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow hN0 hN (by norm_num)
  have hmul : (2 * W) ^ ((1 : ℝ) / 32)
      = 2 ^ ((1 : ℝ) / 32) * W ^ ((1 : ℝ) / 32) :=
    Real.mul_rpow (by norm_num) hW
  calc H ≤ C * N ^ ((1 : ℝ) / 32) := hH
    _ ≤ C * (2 * W) ^ ((1 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_left hpow hC
    _ = C * 2 ^ ((1 : ℝ) / 32) * W ^ ((1 : ℝ) / 32) := by
        rw [hmul]; ring

/-- Fixed factor tolerated: multiplying the count bound by a
fixed `K` (true original prices / donor discounts) preserves
density zero. -/
theorem density_zero_fixed_factor {count : ℕ → ℝ} {K : ℝ}
    (h : Tendsto (fun N : ℕ => count N / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (K * count N) / N) atTop (𝓝 0) := by
  have h2 := h.const_mul K
  simpa [mul_div_assoc] using h2

/-- Both rays: density zero on each original ray implies density
zero for the union count. -/
theorem density_zero_union {a b : ℕ → ℝ}
    (ha : Tendsto (fun N : ℕ => a N / N) atTop (𝓝 0))
    (hb : Tendsto (fun N : ℕ => b N / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (a N + b N) / N) atTop (𝓝 0) := by
  have h := ha.add hb
  simpa [add_div] using h

/-- Logarithmic incidence is dominated by any positive power:
the transfer step from log C-stock law to polynomial windows. -/
theorem log_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ ε :=
  isLittleO_log_rpow_atTop hε

end ClockWindowDensityCore
