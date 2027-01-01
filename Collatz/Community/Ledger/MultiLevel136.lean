import Mathlib
import Collatz.Community.Ledger.ErichouMeasure136
import Collatz.Community.Ledger.LevelPeakBound
import Collatz.Community.Ledger.LevelGcdShiftCount
import Collatz.Community.Ledger.LevelGcdStrideCount
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# L-level cycles: `K ≤ (T + 1)((78/5) log₃ K + 113)`, unconditional, any gcd (`μ = 13.6`)

`MultiLevelUncond` gives `K ≤ (T + 1)(63 log₃ K + 62)` from Erichou's `μ = 61`. With the
`μ = 68/5` measure (`ErichouMeasure136.theorem1_136`, @erichou's n-71f0d523c9 on @mali's
`lcmBound_61_20`) the same compositions give, for an `L`-level cycle with `2^L ≤ K`:
* `peak136`: every state is `< 3^⌈log₃ (2^L K^(73/5) / (3c))⌉`, `c = (1/2)/(30603/4)^(68/5)`;
* `ceil136`: that exponent `+ 1` is `≤ (78/5) log₃ K + 113` (from `(30603/4)^68 ≤ 3^555`);
* `multilevel136` (`gcd(S, K) = 1`): `K ≤ (T + 1)((78/5) log₃ K + 113)`, `T` the rank-order level
  changes (`LevelPeakBound.one_sided_switch_count`);
* `multilevel136_gcd` (`1 < g = gcd(S, K) < K`, `w S ≡ g mod K`): `K ≤ (T_w + g)((78/5) log₃ K + 113)`
  (`LevelGcdStrideCount.gcd_stride_level_count`, @mali's C3).
The leading constant drops from `63` to `15.6`. This does **not** prove `noNontrivialCycle`: cycles
with `≳ K / log K` level changes are not excluded.
-/

namespace CollatzConjecture.MultiLevel136

open Finset

set_option maxRecDepth 20000

/-- The constant `c = (1/2)/(30603/4)^(68/5)` of `theorem1_136`. -/
noncomputable def c136 : ℝ := 1 / 2 / (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5)

theorem c136_pos : 0 < c136 := by unfold c136; positivity

/-- The measure at a cycle's pair. -/
theorem measure136 {K S : ℕ} (hK : 1 ≤ K) (h : 3 ^ K < 2 ^ S) :
    c136 / (K : ℝ) ^ ((68 : ℝ) / 5) ≤ S * Real.log 2 - K * Real.log 3 :=
  ErichouMeasure136.theorem1_136 hK (by exact_mod_cast h)

/-- `1/(3c) ≤ 3^111`, from `(30603/4)^68 ≤ 3^555`. -/
theorem inv3c_le : 1 / (3 * c136) ≤ (3 : ℝ) ^ 111 := by
  set y : ℝ := (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) with hy
  have hy0 : 0 < y := by positivity
  have hy5 : y ^ (5 : ℕ) = (30603 / 4 : ℝ) ^ (68 : ℕ) := by
    rw [hy, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]; norm_num
  have hyB : y ≤ 3 ^ 111 := by
    have h5 : y ^ (5 : ℕ) ≤ ((3 : ℝ) ^ 111) ^ (5 : ℕ) := by rw [hy5]; norm_num
    exact (pow_le_pow_iff_left₀ hy0.le (by positivity) (by norm_num)).mp h5
  have e : 1 / (3 * c136) = 2 * y / 3 := by unfold c136; rw [← hy]; field_simp
  rw [e]
  have : (2 : ℝ) * 3 ^ 111 / 3 ≤ 3 ^ 111 := by norm_num
  have : 2 * y / 3 ≤ 2 * 3 ^ 111 / 3 := by gcongr
  linarith

/-- `⌈log₃ (2^L K^(1+68/5) / (3c))⌉ + 1 ≤ (78/5) log₃ K + 113` when `2^L ≤ K`. -/
theorem ceil136 {K L : ℕ} (hK : 1 ≤ K) (hL : 2 ^ L ≤ K) :
    (⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * c136))⌉₊ : ℝ) + 1 ≤
      78 / 5 * Real.logb 3 K + 113 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hLr : (2 : ℝ) ^ L ≤ K := by exact_mod_cast hL
  have hc := c136_pos
  set A : ℝ := 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * c136) with hA
  have hA0 : 0 < A := by positivity
  have hAle : A ≤ (K : ℝ) ^ ((78 : ℝ) / 5) * 3 ^ 111 := by
    have e1 : (K : ℝ) ^ ((78 : ℝ) / 5) = K * (K : ℝ) ^ (1 + (68 : ℝ) / 5) := by
      rw [show (78 : ℝ) / 5 = 1 + (1 + (68 : ℝ) / 5) by norm_num,
        Real.rpow_add hK0, Real.rpow_one]
    have hP : 0 < (K : ℝ) ^ (1 + (68 : ℝ) / 5) := by positivity
    have e2 : A = 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) * (1 / (3 * c136)) := by
      rw [hA]; ring
    rw [e2, e1]
    have h1 := inv3c_le
    have h2 : (2 : ℝ) ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) ≤ K * (K : ℝ) ^ (1 + (68 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right hLr hP.le
    calc 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) * (1 / (3 * c136))
        ≤ K * (K : ℝ) ^ (1 + (68 : ℝ) / 5) * (3 ^ 111) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hlog : Real.logb 3 A ≤ 78 / 5 * Real.logb 3 K + 111 := by
    have h1 : Real.logb 3 A ≤ Real.logb 3 ((K : ℝ) ^ ((78 : ℝ) / 5) * 3 ^ 111) :=
      Real.logb_le_logb_of_le (by norm_num) hA0 hAle
    have h2 : Real.logb 3 ((K : ℝ) ^ ((78 : ℝ) / 5) * 3 ^ 111) = 78 / 5 * Real.logb 3 K + 111 := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hK0,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    linarith
  have hK3 : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  rcases le_or_gt 0 (Real.logb 3 A) with h0 | h0
  · have := Nat.ceil_lt_add_one h0
    linarith
  · have : ⌈Real.logb 3 A⌉₊ = 0 := Nat.ceil_eq_zero.mpr h0.le
    rw [this]; push_cast; linarith

/-- **Coprime case**: `K ≤ (T + 1)((78/5) log₃ K + 113)`, no hypothesis. -/
theorem multilevel136 {K S L Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hL : 2 ^ L ≤ K)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (78 / 5 * Real.logb 3 K + 113) := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  have hU := LevelPeakBound.one_sided_switch_count (c := c136) (μ := (68 : ℝ) / 5) hK hcop hx
    hodd hinj hstep hh hhp he c136_pos (by norm_num) (measure136 (by omega) h32) hsw
  have hb := ceil136 (by omega) hL
  have hT : (0 : ℝ) ≤ (Tsw : ℝ) + 1 := by positivity
  calc (K : ℝ) ≤ _ := hU
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hT

/-- **Peak bound** with `μ = 68/5`, any gcd. -/
theorem peak136 {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ i, x i < 3 ^ ⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * c136))⌉₊ := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  exact LevelGcdShiftCount.lt_three_pow_of_gap (c := c136) (μ := (68 : ℝ) / 5) hK hx hodd
    hstep hh hhp he c136_pos (measure136 hK h32)

/-- **`gcd(S, K) > 1`**: `K ≤ (T_w + g)((78/5) log₃ K + 113)` for `w S ≡ g (mod K)`. -/
theorem multilevel136_gcd {K S L w : ℕ} (hK : 2 ≤ K) (hgK : Nat.gcd S K < K)
    (hwS : w * S % K = Nat.gcd S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hL : 2 ^ L ≤ K) :
    (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K) *
      (78 / 5 * Real.logb 3 K + 113) := by
  have hpk := peak136 (by omega) hx hodd hstep hh hhp he
  have hC := LevelGcdStrideCount.gcd_stride_level_count hK hgK hwS hinj hstep hhp he hpk
  have hb := ceil136 (by omega) hL
  have hCr : (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) +
      Nat.gcd S K) * ((⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) /
        (3 * c136))⌉₊ : ℝ) + 1) := by exact_mod_cast hC
  have hT : (0 : ℝ) ≤ (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K := by
    positivity
  calc (K : ℝ) ≤ _ := hCr
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hT

end CollatzConjecture.MultiLevel136
