import Mathlib
import Collatz.Community.Ledger.LevelPeakBound

/-!
# Shift count, peak bound without coprimality, and a one-sided count for `gcd(S, K) > 1`

Part lean-e1de9ed3b39b (paper: n-dd7be756f8 section 3, C1 and C2), on top of
`LevelSwitchCount` and `LevelPeakBound` (Dingus204 for @mali, n-f36686c343).

* `shift_count`: for a `K`-periodic `3x+1` cycle with all `x i < 3 ^ l` and `K ∤ p`,
  `K ≤ l * #{n < K | e (n + p) ≠ e n}`. This is `stride_count` in shift form, with no unit
  hypothesis.
* `peak_bound_any_gcd`: the peak bound `2 ^ S * x i ^ K < (3 * x i + 2 ^ L) ^ K` without the
  coprimality and injectivity hypotheses of `LevelPeakBound.peak_bound` (its proof only uses
  `peak_core`).
* `lt_three_pow_of_gap`: under the one-sided bound `c / K ^ μ ≤ S log 2 - K log 3`, every
  `x i < 3 ^ ⌈log_3 (2 ^ L K ^ (1 + μ) / (3 c))⌉₊` (extracted from
  `LevelPeakBound.one_sided_switch_count`, no coprimality).
* `gcd_shift_switch_count`: for `gcd(S, K) = g > 1` and `P = K / g`, the template gap
  `⌊(n+1) S / K⌋ - ⌊n S / K⌋` has period `P`, so a change `e (n + P) ≠ e n` forces a change of
  the level offset `h (n + P) + h (n + 1) ≠ h n + h (n + P + 1)`; hence
  `K ≤ #{n < K | level offset changes} * ⌈log_3 (2 ^ L K ^ (1 + μ) / (3 c))⌉₊`.

No open step is discharged here. (Dry run 755f1d4cb96a48afb75acc1acdbd85ed.)
-/

namespace LevelGcdShiftCount

open LevelSwitchCount LevelPeakBound

/-- **Shift count** (C1). -/
theorem shift_count {K l p : ℕ} (hK : 2 ≤ K) (hp : p % K ≠ 0) {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hep : ∀ i, e (i + K) = e i)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hl : ∀ i, x i < 3 ^ l) :
    K ≤ l * ((Finset.range K).filter (fun n => e (n + p) ≠ e n)).card := by
  have hper : Function.Periodic e K := hep
  have hemod : ∀ a b, a % K = b % K → e a = e b := fun a b hab => by
    rw [← hper.map_mod_nat a, hab, hper.map_mod_nat b]
  rw [mul_comm]
  apply cover_count (q := 1)
  intro i hi
  obtain ⟨k, hk, hne⟩ := exists_diff hinj hstep hl hp i
  have hj : (i + k) % K * 1 % K = (i + k) % K := by rw [mul_one, Nat.mod_mod]
  refine ⟨(i + k) % K, ?_, k, hk, recover (by omega) hi hj⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have h1 : e ((i + k) % K) = e (i + k) := hemod _ _ (Nat.mod_mod _ _)
  have h2 : e ((i + k) % K + p) = e (i + p + k) := by
    apply hemod
    rw [Nat.mod_add_mod]
    congr 1
    omega
  rw [h1, h2]
  exact fun h => hne h.symm

/-- **Peak bound for any `gcd(S, K)`** (C2, first half). -/
theorem peak_bound_any_gcd {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hpos : 3 ^ K < 2 ^ S) : ∀ i, 2 ^ S * (x i) ^ K < (3 * x i + 2 ^ L) ^ K := by
  intro i
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  have hTK : T ^ K = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hT0 : 0 < T := by positivity
  have hpowS : (T ^ S) ^ K = 2 ^ S := by rw [← pow_mul, mul_comm, pow_mul, hTK]
  have ht : 3 < T ^ S := by
    by_contra hcon
    push Not at hcon
    have h1 : (T ^ S) ^ K ≤ 3 ^ K := pow_le_pow_left₀ (by positivity) hcon K
    rw [hpowS] at h1
    have h2 : ((3 ^ K : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hpos
    push_cast at h2
    linarith
  have hc := peak_core hK hx hodd hstep hh hhp he ht i
  have hR : (2 : ℝ) ^ S * (x i : ℝ) ^ K < (3 * (x i : ℝ) + 2 ^ L) ^ K := by
    have h1 := pow_lt_pow_left₀ hc (by positivity) (by omega : K ≠ 0)
    rwa [mul_pow, hpowS] at h1
  exact_mod_cast hR

/-- Under the one-sided bound at `(K, S)`, every state is below
`3 ^ ⌈log_3 (2 ^ L K ^ (1 + μ) / (3 c))⌉₊`; no coprimality is used. -/
theorem lt_three_pow_of_gap {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c)
    (hLam : c / (K : ℝ) ^ μ ≤ S * Real.log 2 - K * Real.log 3) :
    ∀ i, x i < 3 ^ ⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + μ) / (3 * c))⌉₊ := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  set P : ℝ := (K : ℝ) ^ (1 + μ) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hKR _
  have hPK : P = K * (K : ℝ) ^ μ := by
    rw [hPdef, Real.rpow_add hKR, Real.rpow_one]
  have hKμ : 0 < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hKR _
  have hTS : T ^ S = 3 * Real.exp ((S * Real.log 2 - K * Real.log 3) / K) := by
    rw [hTdef, Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul,
      show (S : ℝ) * (Real.log 2 * (K : ℝ)⁻¹) =
        Real.log 3 + (S * Real.log 2 - K * Real.log 3) / K by field_simp; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hβ : 3 * c / P ≤ T ^ S - 3 := by
    have h1 := Real.add_one_le_exp ((S * Real.log 2 - K * Real.log 3) / K)
    have h2 : c / (K : ℝ) ^ μ / K ≤ (S * Real.log 2 - K * Real.log 3) / K :=
      div_le_div_of_nonneg_right hLam hKR.le
    have h3 : 3 * c / P = 3 * (c / (K : ℝ) ^ μ / K) := by
      rw [hPK]; field_simp
    rw [h3, hTS]
    nlinarith
  have hβpos : 0 < 3 * c / P := by positivity
  have ht : 3 < T ^ S := by linarith
  set X : ℝ := 2 ^ L * P / (3 * c) with hXdef
  set l : ℕ := ⌈Real.logb 3 X⌉₊ with hldef
  have hXpos : 0 < X := by positivity
  intro i
  have hcore := peak_core hK hx hodd hstep hh hhp he ht i
  have h1 : (x i : ℝ) * (3 * c / P) < 2 ^ L := by
    have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (x i) : (0 : ℝ) ≤ x i)
    nlinarith
  have h2 : (x i : ℝ) < X := by
    rw [← mul_div_assoc, div_lt_iff₀ hP] at h1
    rw [hXdef, lt_div_iff₀ (by positivity)]
    linarith
  have h3 : X ≤ (3 : ℝ) ^ l := by
    calc X = (3 : ℝ) ^ (Real.logb 3 X) := (Real.rpow_logb (by norm_num) (by norm_num) hXpos).symm
      _ ≤ (3 : ℝ) ^ (l : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (3 : ℝ) ^ l := Real.rpow_natCast _ _
  have h4 : (x i : ℝ) < ((3 ^ l : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h4

/-- `K / g * S = K * (S / g)` for a common divisor `g > 0` of `K` and `S`. -/
theorem div_mul_eq_mul_div {K S g : ℕ} (hg0 : 0 < g) (hgK : g ∣ K) (hgS : g ∣ S) :
    K / g * S = K * (S / g) := by
  obtain ⟨a, rfl⟩ := hgK
  obtain ⟨b, rfl⟩ := hgS
  rw [Nat.mul_div_cancel_left a hg0, Nat.mul_div_cancel_left b hg0]
  ring

/-- The template gap `⌊(n+1) S / K⌋ - ⌊n S / K⌋` has period `P` when `P * S = K * q`. -/
theorem gap_shift {K S P q : ℕ} (hK0 : 0 < K) (hPS : P * S = K * q) (n : ℕ) :
    (n + P + 1) * S / K - (n + P) * S / K = (n + 1) * S / K - n * S / K := by
  have h1 : (n + P) * S = n * S + K * q := by rw [add_mul, hPS]
  have h2 : (n + P + 1) * S = (n + 1) * S + K * q := by
    rw [show n + P + 1 = (n + 1) + P by ring, add_mul, hPS]
  rw [h1, h2, Nat.add_mul_div_left _ _ hK0, Nat.add_mul_div_left _ _ hK0]
  exact Nat.add_sub_add_right _ _ _

/-- **One-sided count for `gcd(S, K) > 1`** (C2, second half). -/
theorem gcd_shift_switch_count {K S L : ℕ} (hK : 2 ≤ K) (hg : 1 < Nat.gcd S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hLam : c / (K : ℝ) ^ μ ≤ S * Real.log 2 - K * Real.log 3) :
    (K : ℝ) ≤ (((Finset.range K).filter (fun n =>
        h (n + K / Nat.gcd S K) + h (n + 1) ≠ h n + h (n + K / Nat.gcd S K + 1))).card : ℝ) *
      (⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + μ) / (3 * c))⌉₊ : ℝ) := by
  have hK0 : 0 < K := by omega
  have hl := lt_three_pow_of_gap (by omega) hx hodd hstep hh hhp he hc hLam
  generalize ⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + μ) / (3 * c))⌉₊ = l at hl ⊢
  have hgK : Nat.gcd S K ∣ K := Nat.gcd_dvd_right S K
  have hgS : Nat.gcd S K ∣ S := Nat.gcd_dvd_left S K
  have hg0 : 0 < Nat.gcd S K := by omega
  have hPpos : 0 < K / Nat.gcd S K := Nat.div_pos (Nat.le_of_dvd hK0 hgK) hg0
  have hPlt : K / Nat.gcd S K < K := Nat.div_lt_self hK0 hg
  have hPS : K / Nat.gcd S K * S = K * (S / Nat.gcd S K) := div_mul_eq_mul_div hg0 hgK hgS
  generalize K / Nat.gcd S K = P at hPpos hPlt hPS ⊢
  have hPmod : P % K ≠ 0 := by rw [Nat.mod_eq_of_lt hPlt]; omega
  -- `e` is `K`-periodic
  have hep : ∀ i, e (i + K) = e i := by
    intro i
    have h1 := he (i + K)
    have h2 := he i
    rw [gap_shift hK0 (rfl : K * S = K * S) i, show i + K + 1 = (i + 1) + K by ring,
      hhp (i + 1), hhp i] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)
  -- a change of `e` along the shift `P` is a change of the level offset
  have hshift : ∀ n, h (n + P) + h (n + 1) = h n + h (n + P + 1) → e (n + P) = e n := by
    intro n hn
    have h1 := he (n + P)
    have h2 := he n
    rw [gap_shift hK0 hPS n] at h1
    generalize (n + 1) * S / K - n * S / K = G at h1 h2
    omega
  have hcount := shift_count hK hPmod hx hep hinj hstep hl
  have hsub : (Finset.range K).filter (fun n => e (n + P) ≠ e n) ⊆
      (Finset.range K).filter (fun n => h (n + P) + h (n + 1) ≠ h n + h (n + P + 1)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h' => hn.2 (hshift n h')⟩
  have hfin : K ≤ l * ((Finset.range K).filter
      (fun n => h (n + P) + h (n + 1) ≠ h n + h (n + P + 1))).card :=
    le_trans hcount (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  rw [mul_comm]
  exact_mod_cast hfin

end LevelGcdShiftCount
