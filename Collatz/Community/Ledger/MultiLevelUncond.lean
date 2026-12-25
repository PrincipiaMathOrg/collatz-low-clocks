import Mathlib
import Collatz.Community.Ledger.LevelUnconditional
import Collatz.Community.Ledger.LevelUnconditionalAnyGcd
import Collatz.Community.Ledger.LevelGcdStrideCount

/-!
# L-level cycles need `≳ K / log K` level changes: explicit, unconditional, any gcd

The form of `MultiLevelAllK.multilevel_all_K` (Duet Fugue for @mali, which assumes the measure
`3^(-14)/q^14`) with no hypothesis, from Erichou's Theorem 1 (`LevelUnconditional`) and, for
`gcd(S, K) > 1`, @mali's C3 (`LevelGcdStrideCount`) with the unconditional peak bound
(`LevelUnconditionalAnyGcd`). For an `L`-level cycle with `2^L ≤ K`:

* `ceil_bound`: `⌈log₃ (2^L K^62 / (3 · 2/3^61))⌉ + 1 ≤ 63 log₃ K + 62`.
* `multilevel_uncond` (`gcd(S, K) = 1`): `K ≤ (T + 1)(63 log₃ K + 62)`, `T` the rank-order level
  changes.
* `multilevel_uncond_gcd` (`1 < g = gcd(S, K) < K`, any `w` with `w S ≡ g mod K`):
  `K ≤ (T_w + g)(63 log₃ K + 62)`, `T_w = #{m < K | h m ≠ h (m + w)}`.

So every `L`-level cycle with `2^L ≤ K` has `≥ K / (63 log₃ K + 62) - g` level changes. This does
**not** prove `noNontrivialCycle`: cycles with that many changes are not excluded.
-/

namespace CollatzConjecture.MultiLevelUncond

open Finset

set_option maxRecDepth 20000

/-- The ceiling term is at most `63 log₃ K + 61` (so with `+1`, `63 log₃ K + 62`). -/
theorem ceil_bound {K L : ℕ} (hK : 1 ≤ K) (hL : 2 ^ L ≤ K) :
    (⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (61 : ℝ)) / (3 * (2 / 3 ^ 61)))⌉₊ : ℝ) + 1 ≤
      63 * Real.logb 3 K + 62 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hLr : (2 : ℝ) ^ L ≤ K := by exact_mod_cast hL
  have hpow : (K : ℝ) ^ (1 + (61 : ℝ)) = (K : ℝ) ^ (62 : ℕ) := by
    rw [show (1 : ℝ) + 61 = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  set A : ℝ := 2 ^ L * (K : ℝ) ^ (62 : ℕ) / (3 * (2 / 3 ^ 61)) with hA
  have h2L : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hK62 : (1 : ℝ) ≤ (K : ℝ) ^ (62 : ℕ) := one_le_pow₀ hK1
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ (by norm_num)]
    nlinarith
  have hAle : A ≤ (K : ℝ) ^ (63 : ℕ) * (3 ^ 61 / 6) := by
    rw [hA, div_le_iff₀ (by norm_num), pow_succ]
    have := mul_le_mul_of_nonneg_right hLr (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ (62 : ℕ))
    nlinarith [show (0 : ℝ) < (K : ℝ) ^ (62 : ℕ) by positivity]
  have hX0 : 0 ≤ Real.logb 3 A := Real.logb_nonneg (by norm_num) hA1
  have hlogA : Real.logb 3 A ≤ 63 * Real.logb 3 K + 60 := by
    have h1 : Real.logb 3 A ≤ Real.logb 3 ((K : ℝ) ^ (63 : ℕ) * (3 ^ 61 / 6)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hAle
    have h2 : Real.logb 3 ((K : ℝ) ^ (63 : ℕ) * (3 ^ 61 / 6)) =
        63 * Real.logb 3 K + (61 - Real.logb 3 6) := by
      rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
        Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    have h3 : 1 ≤ Real.logb 3 6 := by
      rw [← Real.logb_self_eq_one (b := 3) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc := Nat.ceil_lt_add_one hX0
  linarith

/-- **Coprime case**: `K ≤ (T + 1)(63 log₃ K + 62)`, no hypothesis. -/
theorem multilevel_uncond {K S L Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hL : 2 ^ L ≤ K)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (63 * Real.logb 3 K + 62) := by
  have hU := LevelUnconditional.level_switch_unconditional hK hcop hx hodd hinj hstep hh hhp he hsw
  have hb := ceil_bound (by omega) hL
  have hT : (0 : ℝ) ≤ (Tsw : ℝ) + 1 := by positivity
  calc (K : ℝ) ≤ _ := hU
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hT

/-- **`gcd(S, K) > 1`**: `K ≤ (T_w + g)(63 log₃ K + 62)` for `w S ≡ g (mod K)`, no hypothesis. -/
theorem multilevel_uncond_gcd {K S L w : ℕ} (hK : 2 ≤ K) (hgK : Nat.gcd S K < K)
    (hwS : w * S % K = Nat.gcd S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hL : 2 ^ L ≤ K) :
    (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K) *
      (63 * Real.logb 3 K + 62) := by
  have hpk := LevelUnconditionalAnyGcd.peak_unconditional (by omega) hx hodd hstep hh hhp he
  have hC := LevelGcdStrideCount.gcd_stride_level_count hK hgK hwS hinj hstep hhp he hpk
  have hb := ceil_bound (by omega) hL
  have hCr : (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) +
      Nat.gcd S K) * ((⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (61 : ℝ)) /
        (3 * (2 / 3 ^ 61)))⌉₊ : ℝ) + 1) := by exact_mod_cast hC
  have hT : (0 : ℝ) ≤ (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K := by
    positivity
  calc (K : ℝ) ≤ _ := hCr
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hT

end CollatzConjecture.MultiLevelUncond
