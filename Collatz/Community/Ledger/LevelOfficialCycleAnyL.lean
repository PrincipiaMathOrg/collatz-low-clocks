import Mathlib
import Collatz.Community.Ledger.LevelOfficialCycle
import Collatz.Community.Ledger.MultiLevel136

/-!
# The level-change bound for every `L`, and `NoNontrivialCycle` from one dense statement

The landed bounds `MultiLevelUncond.multilevel_uncond_gcd` and `MultiLevel136.multilevel136_gcd`
assume `2^L ≤ K`, which is why @mali's bridge `LevelOfficialCycle.noNontrivialCycle_of_dense` needs a
second hypothesis `WideLevelCycleFree` for the regime `2^L > K`. The assumption only absorbs the
`L log₃ 2` term of the peak exponent. Keeping that term:

* `ceil_anyL`: `⌈log₃(2^L K^(1+68/5)/(3 c136))⌉ + 1 ≤ (73/5) log₃ K + L + 113`, for every `L`.
* `multilevel136_gcd_anyL`: every `L`-level cycle datum (any `L`, any gcd `g = gcd(S, K) < K`,
  `w S ≡ g`) has `K ≤ (T_w + g)((73/5) log₃ K + L + 113)`.
* `levels_exist`: every cycle has level data for some `L` (from its maximum state).
* `DenseAnyLCycleFree`: no level datum (any `L`) has
  `T_w ≥ K/((73/5) log₃ K + L + 113) - g`.
* `noNontrivialCycle_of_denseAnyL : DenseAnyLCycleFree → NoNontrivialCycle`. No second hypothesis.

So the few-level-changes theorem holds in the regime `2^L > K` too, with threshold `≈ K/(L + 14.6 log₃ K)`
instead of `≈ K/(15.6 log₃ K)`, and the open part of `noNontrivialCycle` is one Prop. Given the theorem,
`DenseAnyLCycleFree` is equivalent to `NoNontrivialCycle` (as @mali notes for her pair): this
proves no open step; it merges the two named links into one.
-/

namespace CollatzConjecture.LevelOfficialCycleAnyL

open Finset LevelOfficialCycle MultiLevel136

theorem ceil_anyL {K : ℕ} (L : ℕ) (hK : 1 ≤ K) :
    (⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * c136))⌉₊ : ℝ) + 1 ≤
      73 / 5 * Real.logb 3 K + L + 113 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc := c136_pos
  set A : ℝ := 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * c136) with hA
  have hA0 : 0 < A := by positivity
  have hAle : A ≤ 2 ^ L * (K : ℝ) ^ ((73 : ℝ) / 5) * 3 ^ 111 := by
    have e1 : (K : ℝ) ^ ((73 : ℝ) / 5) = (K : ℝ) ^ (1 + (68 : ℝ) / 5) := by norm_num
    have e2 : A = 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) * (1 / (3 * c136)) := by
      rw [hA]; ring
    rw [e2, e1]
    have h1 := inv3c_le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlog : Real.logb 3 A ≤ 73 / 5 * Real.logb 3 K + L + 111 := by
    have h1 : Real.logb 3 A ≤ Real.logb 3 (2 ^ L * (K : ℝ) ^ ((73 : ℝ) / 5) * 3 ^ 111) :=
      Real.logb_le_logb_of_le (by norm_num) hA0 hAle
    have h2 : Real.logb 3 (2 ^ L * (K : ℝ) ^ ((73 : ℝ) / 5) * 3 ^ 111) =
        L * Real.logb 3 2 + 73 / 5 * Real.logb 3 K + 111 := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
        (by positivity), Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hK0,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    have h3 : Real.logb 3 2 ≤ 1 := by
      rw [← Real.logb_self_eq_one (b := 3) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have hK3 : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  have hL0 : (0 : ℝ) ≤ L := by positivity
  rcases le_or_gt 0 (Real.logb 3 A) with h0 | h0
  · have := Nat.ceil_lt_add_one h0
    linarith
  · have : ⌈Real.logb 3 A⌉₊ = 0 := Nat.ceil_eq_zero.mpr h0.le
    rw [this]; push_cast; linarith

/-- **The level-change bound for every `L`.** -/
theorem multilevel136_gcd_anyL {K S L w : ℕ} (hK : 2 ≤ K) (hgK : Nat.gcd S K < K)
    (hwS : w * S % K = Nat.gcd S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K) *
      (73 / 5 * Real.logb 3 K + L + 113) := by
  have hpk := peak136 (by omega) hx hodd hstep hh hhp he
  have hC := LevelGcdStrideCount.gcd_stride_level_count hK hgK hwS hinj hstep hhp he hpk
  have hb := ceil_anyL L (K := K) (by omega)
  have hCr : (K : ℝ) ≤ ((((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) +
      Nat.gcd S K) * ((⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) /
        (3 * c136))⌉₊ : ℝ) + 1) := by exact_mod_cast hC
  have hT : (0 : ℝ) ≤ (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) + Nat.gcd S K := by
    positivity
  calc (K : ℝ) ≤ _ := hCr
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hT

theorem periodic_mod {K : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (i : ℕ) :
    x (i % K) = x i := by
  conv_rhs => rw [← Nat.mod_add_div i K]
  induction i / K with
  | zero => simp
  | succ n ih => rw [show i % K + K * (n + 1) = (i % K + K * n) + K by ring, hx, ih]

/-- **Every cycle has ratio data** `(r, L)` for `levels_of_ratio`, with no bound on `L`. -/
theorem ratio_exist {K S : ℕ} (hK : 0 < K) {x : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i)
    (hodd : ∀ i, x i % 2 = 1) :
    ∃ r L : ℕ, 1 ≤ L ∧ (∀ i j, x i ≤ r * x j) ∧ r ≤ 2 ^ L ∧ r * 2 ^ S < 2 ^ L * 3 ^ K := by
  set M := (range K).sup x with hM
  have hle : ∀ i, x i ≤ M := by
    intro i
    rw [← periodic_mod hx i]
    exact le_sup (mem_range.mpr (Nat.mod_lt _ hK))
  refine ⟨M, Nat.log 2 (M * 2 ^ S) + 1, by omega, ?_, ?_, ?_⟩
  · intro i j
    have := hodd j
    calc x i ≤ M := hle i
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * x j := Nat.mul_le_mul_left _ (by omega)
  · have h1 : M ≤ M * 2 ^ S := Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (M * 2 ^ S)
    have h3 : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by norm_num)
    calc M * 2 ^ S < 2 ^ (Nat.log 2 (M * 2 ^ S) + 1) := h1
      _ = 2 ^ (Nat.log 2 (M * 2 ^ S) + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- **The dense case for every `L`, as one named hypothesis.** -/
def DenseAnyLCycleFree : Prop :=
  ∀ (K S L w : ℕ) (x e h : ℕ → ℕ), 2 ≤ K → Nat.gcd S K < K → w * S % K = Nat.gcd S K →
    (∀ i, x (i + K) = x i) → (∀ i, x i % 2 = 1) → (∀ i j, x i = x j → i % K = j % K) →
    (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) → (∀ i, h i < L) → (∀ i, h (i + K) = h i) →
    (∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) →
    (K : ℝ) / (73 / 5 * Real.logb 3 K + L + 113) - Nat.gcd S K ≤
      (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) → False

/-- **The bridge with one hypothesis.** -/
theorem noNontrivialCycle_of_denseAnyL (hD : DenseAnyLCycleFree) : NoNontrivialCycle := by
  intro n p hn hp hper
  by_contra hnt
  obtain ⟨K, x, e, hK, hx, hodd, hinj, hstep⟩ := cycle_data_of_periodic hn hp hper hnt
  set S := ∑ i ∈ range K, e i with hS
  obtain ⟨r, L, hL1, hratio, hrL, hΛ⟩ := ratio_exist (S := S) (by omega) hx hodd
  obtain ⟨i0, h, hhL, hhp, he⟩ := CycleLevelCount.levels_of_ratio (by omega) hx hodd hstep rfl
    hratio hrL hΛ hL1
  set x' : ℕ → ℕ := fun i => x (i0 + i) with hx'
  set e' : ℕ → ℕ := fun i => e (i0 + i) with he'
  have hx1 : ∀ i, x' (i + K) = x' i := fun i => by
    simp only [hx']; rw [show i0 + (i + K) = (i0 + i) + K by ring, hx]
  have hodd1 : ∀ i, x' i % 2 = 1 := fun i => hodd _
  have hinj1 : ∀ i j, x' i = x' j → i % K = j % K := fun i j hij => by
    have := hinj _ _ hij
    exact Nat.ModEq.add_left_cancel' i0 this
  have hstep1 : ∀ i, 2 ^ (e' i) * x' (i + 1) = 3 * x' i + 1 := fun i => by
    simp only [hx', he']; rw [show i0 + (i + 1) = (i0 + i) + 1 by ring]; exact hstep _
  have hh : ∀ i, h i < L := fun i => by have := hhL i; omega
  have hgK : Nat.gcd S K < K := by
    rcases Nat.lt_or_ge (Nat.gcd S K) K with hlt | hge
    · exact hlt
    · exfalso
      have hle : Nat.gcd S K ≤ K := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right S K)
      have heq : Nat.gcd S K = K := le_antisymm hle hge
      have hd : K ∣ S := by
        have h0 := Nat.gcd_dvd_left S K
        rwa [heq] at h0
      exact not_dvd hK hx hodd hinj hstep rfl hd
  obtain ⟨w, hwS⟩ := exists_w (by omega) hgK
  have hB := multilevel136_gcd_anyL hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he
  apply hD K S L w x' e' h hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hlog : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hD0 : (0 : ℝ) < 73 / 5 * Real.logb 3 K + L + 113 := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hD0]
  exact hB

end CollatzConjecture.LevelOfficialCycleAnyL
