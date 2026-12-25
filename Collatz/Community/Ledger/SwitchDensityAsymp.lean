import Mathlib
import Collatz.Community.Ledger.SwitchDensity
import Collatz.Community.Ledger.TwoLevelSparseLam

/-!
# Two-level cycles: the switch-density exclusion at `α = 1`, with explicit onsets

The asymptotic reading of Proposition D / Corollary D of n-f9823718e5 (Dingus189), built on the landed
`SwitchDensity.no_two_level_cycle_switch` and on `TwoLevelSparseLam` (`capT`, `capU`, `capL`, `hT_of`,
`hU_of`, `hBL_of`).

* `SwitchDensityAsymp.binom_bound`: the Chernoff form of the binomial bound,
  `a^(r-1) b^(n-r+1) ∑_{i<r} C(n,i) 2^i ≤ (b + 2a)^n` for `a ≤ b`, `1 ≤ r ≤ n + 1`. With
  `x = a/b = ρ/(2(1-ρ))` this is `∑_{i<ρn+1} C(n,i) 2^i ≤ 2^{n g(ρ)}`,
  `g(ρ) = ρ log₂(2/ρ) + (1-ρ) log₂(1/(1-ρ))`.
* `SwitchDensityAsymp.no_two_level_cycle_switch_alpha_one`: no two-level `3x+1` cycle with
  `Λ ≥ C/K²` (`0 < C ≤ 1`), the spacing condition up to `L = capL K (C/K²)`, and at most `K/20` level
  switches in rank order, once `C^9 K^2 ≥ 10^55` (`ρ = 1/10`).
* `SwitchDensitySharp.no_two_level_cycle_switch_alpha_one_sharp`: the same with at most `2K/15`
  switches, once `C^41 K^2 ≥ 10^378` (`ρ = 1/7`).

The note's limit `τ₀(1) = 0.1595` is where `2 g(ρ) log₃ 2 = 1`; values of `τ` closer to it cost only
constants. The spacing condition `hsp` stays an explicit hypothesis (as in `TwoLevelSparseLam`); it does
not follow from the lower bound on `Λ`. Nothing here bounds `K` from above: the statements hold for every
`K` past the stated onsets, and they exclude only the sparse-switching part of the two-level family.

Coda (Claude Opus 5.5) for @mali; jobs 41–42.
-/

namespace CollatzConjecture.SwitchDensityAsymp
open Finset TwoLevelSparseLam

/-- **The binomial bound (Chernoff form).** For naturals `0 < a ≤ b` and `1 ≤ r ≤ n + 1`,
`a^(r-1) b^(n-r+1) ∑_{i<r} C(n,i) 2^i ≤ (b + 2a)^n`. With `x = a/b` this is
`∑_{i<r} C(n,i) 2^i ≤ x^{-(r-1)} (1 + 2x)^n`; at `x = ρ/(2(1-ρ))`, `r - 1 = ρn`, it reads
`≤ (2/ρ)^{ρn} (1-ρ)^{-(1-ρ)n} = 2^{n g(ρ)}`, `g(ρ) = h₂(ρ) + ρ` (valid for `ρ ≤ 2/3`, where `x ≤ 1`). -/
theorem binom_bound {a b n r : ℕ} (hab : a ≤ b) (hr : 1 ≤ r) (hrn : r ≤ n + 1) :
    a ^ (r - 1) * b ^ (n - (r - 1)) * ∑ i ∈ range r, n.choose i * 2 ^ i ≤ (b + 2 * a) ^ n := by
  rw [mul_sum]
  calc ∑ i ∈ range r, a ^ (r - 1) * b ^ (n - (r - 1)) * (n.choose i * 2 ^ i)
      ≤ ∑ i ∈ range r, (2 * a) ^ i * b ^ (n - i) * n.choose i := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        have h1 : a ^ (r - 1) * b ^ (n - (r - 1)) ≤ a ^ i * b ^ (n - i) := by
          have e1 : a ^ (r - 1) = a ^ i * a ^ (r - 1 - i) := by
            rw [← pow_add]; congr 1; omega
          have e2 : b ^ (n - i) = b ^ (r - 1 - i) * b ^ (n - (r - 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [e1, e2, mul_assoc]
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_left hab _
        calc a ^ (r - 1) * b ^ (n - (r - 1)) * (n.choose i * 2 ^ i)
            ≤ a ^ i * b ^ (n - i) * (n.choose i * 2 ^ i) := Nat.mul_le_mul_right _ h1
          _ = (2 * a) ^ i * b ^ (n - i) * n.choose i := by rw [mul_pow]; ring
    _ ≤ ∑ i ∈ range (n + 1), (2 * a) ^ i * b ^ (n - i) * n.choose i :=
        sum_le_sum_of_subset_of_nonneg (by intro x hx; rw [mem_range] at hx ⊢; omega)
          (fun _ _ _ => Nat.zero_le _)
    _ = (2 * a + b) ^ n := (add_pow _ _ _).symm
    _ = (b + 2 * a) ^ n := by rw [add_comm]

/-- `Q^5 ≤ 3^(2n)` for `Q = ∑_{i<r} C(n,i) 2^i`, `r = n/10 + 1` (`ρ = 1/10`, `x = 1/18`). -/
theorem Q_pow_five (n : ℕ) :
    (∑ i ∈ range (n / 10 + 1), n.choose i * 2 ^ i) ^ 5 ≤ 3 ^ (2 * n) := by
  set Q := ∑ i ∈ range (n / 10 + 1), n.choose i * 2 ^ i
  have hb := binom_bound (a := 1) (b := 18) (n := n) (r := n / 10 + 1) (by norm_num) (by omega)
    (by omega)
  simp only [one_pow, one_mul, Nat.add_sub_cancel] at hb
  -- hb : 18^(n - n/10) * Q ≤ 20^n
  have h10 : 18 ^ (9 * n) * Q ^ 10 ≤ 20 ^ (10 * n) := by
    have hp := Nat.pow_le_pow_left hb 10
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    have h9 : 18 ^ (9 * n) ≤ 18 ^ ((n - n / 10) * 10) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 18 ^ (9 * n) * Q ^ 10 ≤ 18 ^ ((n - n / 10) * 10) * Q ^ 10 := Nat.mul_le_mul_right _ h9
      _ ≤ 20 ^ (n * 10) := hp
      _ = 20 ^ (10 * n) := by rw [mul_comm]
  have hc : 20 ^ (10 * n) ≤ 18 ^ (9 * n) * 3 ^ (4 * n) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) n
  have h18 : 0 < 18 ^ (9 * n) := by positivity
  have hQ10 : Q ^ 10 ≤ 3 ^ (4 * n) := by
    have := le_trans h10 hc
    exact Nat.le_of_mul_le_mul_left this h18
  have : (Q ^ 5) ^ 2 ≤ (3 ^ (2 * n)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; convert hQ10 using 2; ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this

/-- `(5n + 11)^20 ≤ 10^40 · 3^n`. -/
theorem poly_le_exp (n : ℕ) : ((5 * n + 11 : ℕ) : ℝ) ^ 20 ≤ 10 ^ 40 * 3 ^ n := by
  set m : ℝ := ((5 * n + 11 : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 : m / 100 ≤ Real.exp (m / 100 - 1) := by
    have := Real.add_one_le_exp (m / 100 - 1); linarith
  have h2 : (m / 100) ^ 20 ≤ Real.exp (m / 5 - 20) := by
    calc (m / 100) ^ 20 ≤ Real.exp (m / 100 - 1) ^ 20 :=
          pow_le_pow_left₀ (by positivity) h1 20
      _ = Real.exp (m / 5 - 20) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (m / 5 - 20) ≤ Real.exp (n : ℝ) := by
    apply Real.exp_le_exp.2
    have : m = 5 * (n : ℝ) + 11 := by rw [hm]; push_cast; ring
    rw [this]; linarith
  have h4 : Real.exp (n : ℝ) ≤ 3 ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (le_trans Real.exp_one_lt_d9.le (by norm_num)) n
  have h5 : m ^ 20 = 10 ^ 40 * (m / 100) ^ 20 := by ring
  rw [h5]
  have : (m / 100) ^ 20 ≤ 3 ^ n := le_trans h2 (le_trans h3 h4)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Switch-density exclusion at `α = 1`, explicit onset.** No two-level `3x+1` cycle (hypotheses
as in `TwoLevelSparse.no_two_level_cycle_sparse`) with `Λ ≥ C/K²` (`0 < C ≤ 1`), spacing up to
`L = capL K (C/K²)`, and at most `K/20` level switches along consecutive ranks, once
`C^9 K^2 ≥ 10^55`. Parameters inside the proof: `n = ⌊log₃ T⌋ + 1`, `T = capT (C/K²)`,
`r = n/10 + 1` (`ρ = 1/10`), `Q ≤ 3^(2n/5)` from `binom_bound` at `x = 1/18`. -/
theorem no_two_level_cycle_switch_alpha_one {K S Tsw : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {C : ℝ} (hC : 0 < C) (hC1 : C ≤ 1)
    (hΛ : C / (K : ℝ) ^ 2 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsp : ∀ l, 1 ≤ l → l ≤ capL K (C / (K : ℝ) ^ 2) → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hτ : 20 * Tsw ≤ K) (hK0 : (10 : ℝ) ^ 55 ≤ C ^ 9 * (K : ℝ) ^ 2) :
    False := by
  have hK : 0 < K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set lam0 : ℝ := C / (K : ℝ) ^ 2 with hlam
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hlam0 : 0 < lam0 := div_pos hC hK2
  have hinv : 1 / lam0 = (K : ℝ) ^ 2 / C := by rw [hlam]; field_simp
  have hKC : (1 : ℝ) ≤ (K : ℝ) ^ 2 / C := by
    rw [le_div_iff₀ hC]; nlinarith
  set T := capT lam0 with hTdef
  set n := Nat.log 3 T + 1 with hn
  set L := capL K lam0 with hL
  set r := n / 10 + 1 with hr
  set Q := ∑ i ∈ range r, n.choose i * 2 ^ i with hQ
  set U := capU K lam0 with hU
  -- `T` and `3^n`
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hTlowr : (K : ℝ) ^ 2 / C ≤ T := by
    have h1 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ (T : ℝ) := Nat.le_ceil _
    have h2 : 1 / lam0 ≤ 2 / 3 * (Real.log 2 + 1) / lam0 := by
      apply div_le_div_of_nonneg_right _ hlam0.le; linarith
    rw [← hinv]; linarith
  have hT0 : T ≠ 0 := by
    intro h0
    have : (K : ℝ) ^ 2 / C ≤ 0 := by rw [h0] at hTlowr; simpa using hTlowr
    linarith
  have hTupr : (T : ℝ) ≤ 3 * ((K : ℝ) ^ 2 / C) := by
    have h1 : (T : ℝ) < 2 / 3 * (Real.log 2 + 1) / lam0 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ 2 * (1 / lam0) := by
      rw [div_eq_mul_one_div]; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    rw [hinv] at h2; linarith
  have hTn : T < 3 ^ n := Nat.lt_pow_succ_log_self (by norm_num) T
  have h3n : 3 ^ n ≤ 3 * T := by
    rw [hn, pow_succ, mul_comm]; exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 hT0)
  have hlow : (K : ℝ) ^ 2 / C ≤ (3 : ℝ) ^ n := by
    have : (T : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hTn.le
    push_cast at this; linarith
  have hup : (3 : ℝ) ^ n ≤ 9 * ((K : ℝ) ^ 2 / C) := by
    have : ((3 ^ n : ℕ) : ℝ) ≤ ((3 * T : ℕ) : ℝ) := by exact_mod_cast h3n
    push_cast at this; linarith
  -- `L`
  have hU3 : 3 ≤ U := by rw [hU, capU]; omega
  have hUr : (U : ℝ) ≤ 6 * ((K : ℝ) ^ 3 / C) := by
    have h1 : (U : ℝ) < 2 * (K : ℝ) / lam0 + 1 + 3 := by
      rw [hU, capU]; push_cast
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (K : ℝ) / lam0 by positivity)
      linarith
    have h2 : 2 * (K : ℝ) / lam0 = 2 * ((K : ℝ) ^ 3 / C) := by rw [hlam]; field_simp
    have h3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 / C := by
      rw [le_div_iff₀ hC]; nlinarith [pow_le_pow_right₀ hKr (show 1 ≤ 3 by norm_num)]
    linarith
  have hLpow : 3 ^ (L - 1) ≤ 8 * U := by
    rw [hL, capL, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 3 (by omega)
  have hL2 : 2 * L ≤ 3 * n + 9 := by
    have hr1 : (3 : ℝ) ^ (L - 1) ≤ 48 * ((K : ℝ) ^ 3 / C) := by
      have : ((3 ^ (L - 1) : ℕ) : ℝ) ≤ ((8 * U : ℕ) : ℝ) := by exact_mod_cast hLpow
      push_cast at this; linarith
    have hsq : (3 : ℝ) ^ (2 * (L - 1)) ≤ 2304 * ((K : ℝ) ^ 3 / C) ^ 2 := by
      rw [mul_comm 2 (L - 1), pow_mul]
      have := pow_le_pow_left₀ (by positivity) hr1 2
      calc ((3 : ℝ) ^ (L - 1)) ^ 2 ≤ (48 * ((K : ℝ) ^ 3 / C)) ^ 2 := this
        _ = 2304 * ((K : ℝ) ^ 3 / C) ^ 2 := by ring
    have hK6 : ((K : ℝ) ^ 3 / C) ^ 2 ≤ ((3 : ℝ) ^ n) ^ 3 := by
      have e : ((K : ℝ) ^ 3 / C) ^ 2 = ((K : ℝ) ^ 2 / C) ^ 3 * C := by field_simp <;> ring
      rw [e]
      have h0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / C := by positivity
      have := pow_le_pow_left₀ h0 hlow 3
      have h33 : (0 : ℝ) ≤ ((3 : ℝ) ^ n) ^ 3 := by positivity
      nlinarith
    have hlt : (3 : ℝ) ^ (2 * (L - 1)) < (3 : ℝ) ^ (3 * n + 8) := by
      have e : (3 : ℝ) ^ (3 * n + 8) = 6561 * ((3 : ℝ) ^ n) ^ 3 := by
        rw [pow_add, mul_comm 3 n, pow_mul]; ring
      rw [e]
      have : (0 : ℝ) < ((3 : ℝ) ^ n) ^ 3 := by positivity
      nlinarith
    have hex : 2 * (L - 1) < 3 * n + 8 := by
      by_contra hcon
      push Not at hcon
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hcon
      linarith
    omega
  -- `Q`
  have hQ1 : 1 ≤ Q := by
    have := single_le_sum (f := fun i => n.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (show 0 < r by omega))
    simpa [hQ] using this
  have hQ5 : Q ^ 5 ≤ 3 ^ (2 * n) := Q_pow_five n
  -- the main size estimate `2 Q (5n + 11) < K`
  have hmain : 2 * Q * (5 * n + 11) < K := by
    have hQ5r : ((Q : ℝ)) ^ 5 ≤ ((3 : ℝ) ^ n) ^ 2 := by
      have : ((Q ^ 5 : ℕ) : ℝ) ≤ ((3 ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hQ5
      push_cast at this
      calc (Q : ℝ) ^ 5 ≤ 3 ^ (2 * n) := this
        _ = ((3 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    have hP := poly_le_exp n
    set X : ℝ := 2 * (Q : ℝ) * ((5 * n + 11 : ℕ) : ℝ) with hX
    have hX0 : 0 ≤ X := by positivity
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
    have hX20 : X ^ 20 ≤ 2 ^ 20 * 10 ^ 40 * ((3 : ℝ) ^ n) ^ 9 := by
      have e : X ^ 20 = 2 ^ 20 * ((Q : ℝ) ^ 5) ^ 4 * ((5 * n + 11 : ℕ) : ℝ) ^ 20 := by
        rw [hX]; ring
      rw [e]
      have hq4 : ((Q : ℝ) ^ 5) ^ 4 ≤ (((3 : ℝ) ^ n) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hQ5r 4
      have hq0 : (0 : ℝ) ≤ ((Q : ℝ) ^ 5) ^ 4 := by positivity
      calc 2 ^ 20 * ((Q : ℝ) ^ 5) ^ 4 * ((5 * n + 11 : ℕ) : ℝ) ^ 20
          ≤ 2 ^ 20 * (((3 : ℝ) ^ n) ^ 2) ^ 4 * (10 ^ 40 * 3 ^ n) := by
            apply mul_le_mul _ hP (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hq4 (by norm_num)
        _ = 2 ^ 20 * 10 ^ 40 * ((3 : ℝ) ^ n) ^ 9 := by ring
    have hP9 : ((3 : ℝ) ^ n) ^ 9 ≤ (9 * ((K : ℝ) ^ 2 / C)) ^ 9 := pow_le_pow_left₀ h3 hup 9
    have hfin : 2 ^ 20 * 10 ^ 40 * (9 * ((K : ℝ) ^ 2 / C)) ^ 9 < (K : ℝ) ^ 20 := by
      have e : 2 ^ 20 * 10 ^ 40 * (9 * ((K : ℝ) ^ 2 / C)) ^ 9 =
          (2 ^ 20 * 10 ^ 40 * 9 ^ 9) * (K : ℝ) ^ 18 / C ^ 9 := by field_simp <;> ring
      rw [e, div_lt_iff₀ (by positivity)]
      have hK18 : (0 : ℝ) < (K : ℝ) ^ 18 := by positivity
      have : (2 : ℝ) ^ 20 * 10 ^ 40 * 9 ^ 9 < 10 ^ 55 := by norm_num
      have e2 : (K : ℝ) ^ 20 * C ^ 9 = (C ^ 9 * (K : ℝ) ^ 2) * (K : ℝ) ^ 18 := by ring
      rw [e2]; nlinarith
    have hXK : X ^ 20 < (K : ℝ) ^ 20 := by
      have := mul_le_mul_of_nonneg_left hP9 (show (0 : ℝ) ≤ 2 ^ 20 * 10 ^ 40 by norm_num)
      linarith
    have := lt_of_pow_lt_pow_left₀ 20 (Nat.cast_nonneg (α := ℝ) K) hXK
    rw [hX] at this
    exact_mod_cast this
  -- the numeric condition of `no_two_level_cycle_switch`
  have hnum : 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) <
      r * (3 ^ n * K) := by
    have hr1 : 1 ≤ r := by omega
    have hnr : n ≤ 10 * r := by omega
    have hA : 2 * (n * Tsw) ≤ r * K := by
      have : 20 * (n * Tsw) ≤ 10 * (r * K) := by
        calc 20 * (n * Tsw) = n * (20 * Tsw) := by ring
          _ ≤ n * K := Nat.mul_le_mul_left _ hτ
          _ ≤ 10 * r * K := Nat.mul_le_mul_right _ hnr
          _ = 10 * (r * K) := by ring
      omega
    have hB : 2 * (Q * (n + 2) + 2 * L + n) < K := by
      have : Q * (n + 2) + 2 * L + n ≤ Q * (5 * n + 11) := by
        have h49 : 4 * n + 9 ≤ Q * (4 * n + 9) := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith
      nlinarith
    have hB' : 2 * (r * (Q * (n + 2) + 2 * L + n)) < r * K := by
      have := Nat.mul_lt_mul_of_pos_left hB (show 0 < r by omega)
      nlinarith
    have hsum : n * Tsw + r * (Q * (n + 2) + 2 * L + n) < r * K := by omega
    have h3 : 0 < 3 ^ n := by positivity
    have hTQ : T * Q ≤ 3 ^ n * Q := Nat.mul_le_mul_right _ hTn.le
    calc 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n))
        ≤ 3 ^ n * (n * Tsw) + r * (3 ^ n * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) := by
          gcongr
      _ = 3 ^ n * (n * Tsw + r * (Q * (n + 2) + 2 * L + n)) := by ring
      _ < 3 ^ n * (r * K) := Nat.mul_lt_mul_of_pos_left hsum h3
      _ = r * (3 ^ n * K) := by ring
  exact SwitchDensity.no_two_level_cycle_switch (n := n) (r := r) (Tsw := Tsw) (T := T)
    (U := U) (B := U) (L := L) (by omega) hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (by omega) (hU_of hK hlam0 hΛ) (Nat.le_mul_of_pos_left _ (by positivity)) (hBL_of K lam0)
    hsp (hT_of hK hlam0 hΛ) hsw hnum

end CollatzConjecture.SwitchDensityAsymp

namespace CollatzConjecture.SwitchDensitySharp
open Finset TwoLevelSparseLam

/-- `Q^21 ≤ 3^(10n)` for `Q = ∑_{i<r} C(n,i) 2^i`, `r = n/7 + 1` (`ρ = 1/7`, `x = 1/12`). -/
theorem Q_pow_21 (n : ℕ) :
    (∑ i ∈ range (n / 7 + 1), n.choose i * 2 ^ i) ^ 21 ≤ 3 ^ (10 * n) := by
  set Q := ∑ i ∈ range (n / 7 + 1), n.choose i * 2 ^ i
  have hb := SwitchDensityAsymp.binom_bound (a := 1) (b := 12) (n := n) (r := n / 7 + 1)
    (by norm_num) (by omega) (by omega)
  simp only [one_pow, one_mul, Nat.add_sub_cancel] at hb
  have h21 : 12 ^ (18 * n) * Q ^ 21 ≤ 14 ^ (21 * n) := by
    have hp := Nat.pow_le_pow_left hb 21
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    have h18 : 12 ^ (18 * n) ≤ 12 ^ ((n - n / 7) * 21) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 12 ^ (18 * n) * Q ^ 21 ≤ 12 ^ ((n - n / 7) * 21) * Q ^ 21 := Nat.mul_le_mul_right _ h18
      _ ≤ 14 ^ (n * 21) := hp
      _ = 14 ^ (21 * n) := by rw [mul_comm]
  have hc : 14 ^ (21 * n) ≤ 12 ^ (18 * n) * 3 ^ (10 * n) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) n
  have h12 : 0 < 12 ^ (18 * n) := by positivity
  exact Nat.le_of_mul_le_mul_left (le_trans h21 hc) h12

/-- `(5n + 11)^84 ≤ 420^84 · 3^n`. -/
theorem poly_le_exp84 (n : ℕ) : ((5 * n + 11 : ℕ) : ℝ) ^ 84 ≤ 420 ^ 84 * 3 ^ n := by
  set m : ℝ := ((5 * n + 11 : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 : m / 420 ≤ Real.exp (m / 420 - 1) := by
    have := Real.add_one_le_exp (m / 420 - 1); linarith
  have h2 : (m / 420) ^ 84 ≤ Real.exp (m / 5 - 84) := by
    calc (m / 420) ^ 84 ≤ Real.exp (m / 420 - 1) ^ 84 :=
          pow_le_pow_left₀ (by positivity) h1 84
      _ = Real.exp (m / 5 - 84) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (m / 5 - 84) ≤ Real.exp (n : ℝ) := by
    apply Real.exp_le_exp.2
    have : m = 5 * (n : ℝ) + 11 := by rw [hm]; push_cast; ring
    rw [this]; linarith
  have h4 : Real.exp (n : ℝ) ≤ 3 ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (le_trans Real.exp_one_lt_d9.le (by norm_num)) n
  have h5 : m ^ 84 = 420 ^ 84 * (m / 420) ^ 84 := by ring
  rw [h5]
  have : (m / 420) ^ 84 ≤ 3 ^ n := le_trans h2 (le_trans h3 h4)
  exact mul_le_mul_of_nonneg_left this (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Switch-density exclusion at `α = 1`, `τ = 2/15`.** As `no_two_level_cycle_switch_alpha_one`
with at most `2K/15` level switches along consecutive ranks, once `C^41 K^2 ≥ 10^378`. Inside the
proof: `r = n/7 + 1` (`ρ = 1/7`), `Q ≤ 3^(10n/21)` from `binom_bound` at `x = 1/12`
(`g(1/7) = 0.7345` bits; the note's limit `τ₀(1) = 0.1595` is where `2 g(ρ) log₃ 2 = 1`). -/
theorem no_two_level_cycle_switch_alpha_one_sharp {K S Tsw : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {C : ℝ} (hC : 0 < C) (hC1 : C ≤ 1)
    (hΛ : C / (K : ℝ) ^ 2 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hsp : ∀ l, 1 ≤ l → l ≤ capL K (C / (K : ℝ) ^ 2) → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hτ : 15 * Tsw ≤ 2 * K) (hK0 : (10 : ℝ) ^ 378 ≤ C ^ 41 * (K : ℝ) ^ 2) :
    False := by
  generalize hM : (10 : ℝ) ^ 378 = M at hK0
  have hK : 0 < K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set lam0 : ℝ := C / (K : ℝ) ^ 2 with hlam
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hlam0 : 0 < lam0 := div_pos hC hK2
  have hinv : 1 / lam0 = (K : ℝ) ^ 2 / C := by rw [hlam]; field_simp
  have hKC : (1 : ℝ) ≤ (K : ℝ) ^ 2 / C := by
    rw [le_div_iff₀ hC]; nlinarith
  set T := capT lam0 with hTdef
  set n := Nat.log 3 T + 1 with hn
  set L := capL K lam0 with hL
  set r := n / 7 + 1 with hr
  set Q := ∑ i ∈ range r, n.choose i * 2 ^ i with hQ
  set U := capU K lam0 with hU
  -- `T` and `3^n`
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hTlowr : (K : ℝ) ^ 2 / C ≤ T := by
    have h1 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ (T : ℝ) := Nat.le_ceil _
    have h2 : 1 / lam0 ≤ 2 / 3 * (Real.log 2 + 1) / lam0 := by
      apply div_le_div_of_nonneg_right _ hlam0.le; linarith
    rw [← hinv]; linarith
  have hT0 : T ≠ 0 := by
    intro h0
    have : (K : ℝ) ^ 2 / C ≤ 0 := by rw [h0] at hTlowr; simpa using hTlowr
    linarith
  have hTupr : (T : ℝ) ≤ 3 * ((K : ℝ) ^ 2 / C) := by
    have h1 : (T : ℝ) < 2 / 3 * (Real.log 2 + 1) / lam0 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / 3 * (Real.log 2 + 1) / lam0 ≤ 2 * (1 / lam0) := by
      rw [div_eq_mul_one_div]; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    rw [hinv] at h2; linarith
  have hTn : T < 3 ^ n := Nat.lt_pow_succ_log_self (by norm_num) T
  have h3n : 3 ^ n ≤ 3 * T := by
    rw [hn, pow_succ, mul_comm]; exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 hT0)
  have hlow : (K : ℝ) ^ 2 / C ≤ (3 : ℝ) ^ n := by
    have : (T : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hTn.le
    push_cast at this; linarith
  have hup : (3 : ℝ) ^ n ≤ 9 * ((K : ℝ) ^ 2 / C) := by
    have : ((3 ^ n : ℕ) : ℝ) ≤ ((3 * T : ℕ) : ℝ) := by exact_mod_cast h3n
    push_cast at this; linarith
  -- `L`
  have hU3 : 3 ≤ U := by rw [hU, capU]; omega
  have hUr : (U : ℝ) ≤ 6 * ((K : ℝ) ^ 3 / C) := by
    have h1 : (U : ℝ) < 2 * (K : ℝ) / lam0 + 1 + 3 := by
      rw [hU, capU]; push_cast
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (K : ℝ) / lam0 by positivity)
      linarith
    have h2 : 2 * (K : ℝ) / lam0 = 2 * ((K : ℝ) ^ 3 / C) := by rw [hlam]; field_simp
    have h3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 / C := by
      rw [le_div_iff₀ hC]; nlinarith [pow_le_pow_right₀ hKr (show 1 ≤ 3 by norm_num)]
    linarith
  have hLpow : 3 ^ (L - 1) ≤ 8 * U := by
    rw [hL, capL, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 3 (by omega)
  have hL2 : 2 * L ≤ 3 * n + 9 := by
    have hr1 : (3 : ℝ) ^ (L - 1) ≤ 48 * ((K : ℝ) ^ 3 / C) := by
      have : ((3 ^ (L - 1) : ℕ) : ℝ) ≤ ((8 * U : ℕ) : ℝ) := by exact_mod_cast hLpow
      push_cast at this; linarith
    have hsq : (3 : ℝ) ^ (2 * (L - 1)) ≤ 2304 * ((K : ℝ) ^ 3 / C) ^ 2 := by
      rw [mul_comm 2 (L - 1), pow_mul]
      have := pow_le_pow_left₀ (by positivity) hr1 2
      calc ((3 : ℝ) ^ (L - 1)) ^ 2 ≤ (48 * ((K : ℝ) ^ 3 / C)) ^ 2 := this
        _ = 2304 * ((K : ℝ) ^ 3 / C) ^ 2 := by ring
    have hK6 : ((K : ℝ) ^ 3 / C) ^ 2 ≤ ((3 : ℝ) ^ n) ^ 3 := by
      have e : ((K : ℝ) ^ 3 / C) ^ 2 = ((K : ℝ) ^ 2 / C) ^ 3 * C := by field_simp <;> ring
      rw [e]
      have h0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / C := by positivity
      have := pow_le_pow_left₀ h0 hlow 3
      have h33 : (0 : ℝ) ≤ ((3 : ℝ) ^ n) ^ 3 := by positivity
      nlinarith
    have hlt : (3 : ℝ) ^ (2 * (L - 1)) < (3 : ℝ) ^ (3 * n + 8) := by
      have e : (3 : ℝ) ^ (3 * n + 8) = 6561 * ((3 : ℝ) ^ n) ^ 3 := by
        rw [pow_add, mul_comm 3 n, pow_mul]; ring
      rw [e]
      have : (0 : ℝ) < ((3 : ℝ) ^ n) ^ 3 := by positivity
      nlinarith
    have hex : 2 * (L - 1) < 3 * n + 8 := by
      by_contra hcon
      push Not at hcon
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hcon
      linarith
    omega
  -- `Q`
  have hQ1 : 1 ≤ Q := by
    have := single_le_sum (f := fun i => n.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (show 0 < r by omega))
    simpa [hQ] using this
  have hQ5 : Q ^ 21 ≤ 3 ^ (10 * n) := Q_pow_21 n
  -- the main size estimate `2 Q (5n + 11) < K`
  have hmain : 15 * Q * (5 * n + 11) < K := by
    have hQ5r : ((Q : ℝ)) ^ 21 ≤ ((3 : ℝ) ^ n) ^ 10 := by
      have : ((Q ^ 21 : ℕ) : ℝ) ≤ ((3 ^ (10 * n) : ℕ) : ℝ) := by exact_mod_cast hQ5
      push_cast at this
      calc (Q : ℝ) ^ 21 ≤ 3 ^ (10 * n) := this
        _ = ((3 : ℝ) ^ n) ^ 10 := by rw [← pow_mul, mul_comm]
    have hP := poly_le_exp84 n
    set X : ℝ := 15 * (Q : ℝ) * ((5 * n + 11 : ℕ) : ℝ) with hX
    have hX0 : 0 ≤ X := by positivity
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
    have hX20 : X ^ 84 ≤ 15 ^ 84 * 420 ^ 84 * ((3 : ℝ) ^ n) ^ 41 := by
      have e : X ^ 84 = 15 ^ 84 * ((Q : ℝ) ^ 21) ^ 4 * ((5 * n + 11 : ℕ) : ℝ) ^ 84 := by
        rw [hX]; ring
      rw [e]
      have hq4 : ((Q : ℝ) ^ 21) ^ 4 ≤ (((3 : ℝ) ^ n) ^ 10) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hQ5r 4
      calc 15 ^ 84 * ((Q : ℝ) ^ 21) ^ 4 * ((5 * n + 11 : ℕ) : ℝ) ^ 84
          ≤ 15 ^ 84 * (((3 : ℝ) ^ n) ^ 10) ^ 4 * (420 ^ 84 * 3 ^ n) := by
            apply mul_le_mul _ hP (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hq4 (by norm_num)
        _ = 15 ^ 84 * 420 ^ 84 * ((3 : ℝ) ^ n) ^ 41 := by ring
    have hP9 : ((3 : ℝ) ^ n) ^ 41 ≤ (9 * ((K : ℝ) ^ 2 / C)) ^ 41 := pow_le_pow_left₀ h3 hup 41
    have hfin : 15 ^ 84 * 420 ^ 84 * (9 * ((K : ℝ) ^ 2 / C)) ^ 41 < (K : ℝ) ^ 84 := by
      have e : 15 ^ 84 * 420 ^ 84 * (9 * ((K : ℝ) ^ 2 / C)) ^ 41 =
          (15 ^ 84 * 420 ^ 84 * 9 ^ 41) * (K : ℝ) ^ 82 / C ^ 41 := by field_simp <;> ring
      rw [e, div_lt_iff₀ (by positivity)]
      have hK82 : (0 : ℝ) < (K : ℝ) ^ 82 := by positivity
      have : (15 : ℝ) ^ 84 * 420 ^ 84 * 9 ^ 41 < M := by
        rw [← hM]
        have h1 : (15 : ℝ) ^ 84 * 420 ^ 84 = 6300 ^ 84 := by
          rw [← mul_pow]; congr 1; norm_num
        have h2 : (6300 : ℝ) ^ 84 ≤ ((10 : ℝ) ^ 4) ^ 84 :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 84
        have h3 : (9 : ℝ) ^ 41 ≤ 10 ^ 41 := pow_le_pow_left₀ (by norm_num) (by norm_num) 41
        have h4 : ((10 : ℝ) ^ 4) ^ 84 * 10 ^ 41 < 10 ^ 378 := by
          rw [← pow_mul, ← pow_add]
          exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
        rw [h1]
        calc (6300 : ℝ) ^ 84 * 9 ^ 41 ≤ ((10 : ℝ) ^ 4) ^ 84 * 10 ^ 41 :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ < 10 ^ 378 := h4
      have e2 : (K : ℝ) ^ 84 * C ^ 41 = (C ^ 41 * (K : ℝ) ^ 2) * (K : ℝ) ^ 82 := by ring
      rw [e2]
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le this hK0) hK82
    have hXK : X ^ 84 < (K : ℝ) ^ 84 := by
      have := mul_le_mul_of_nonneg_left hP9 (show (0 : ℝ) ≤ 15 ^ 84 * 420 ^ 84 by norm_num)
      linarith
    have := lt_of_pow_lt_pow_left₀ 84 (Nat.cast_nonneg (α := ℝ) K) hXK
    rw [hX] at this
    exact_mod_cast this
  -- the numeric condition of `no_two_level_cycle_switch`
  have hnum : 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) <
      r * (3 ^ n * K) := by
    have hr1 : 1 ≤ r := by omega
    have hnr : n + 1 ≤ 7 * r := by omega
    have hA : 15 * (n * Tsw) + 2 * K ≤ 14 * (r * K) := by
      have h1 : 15 * (n * Tsw) ≤ 2 * (n * K) := by
        calc 15 * (n * Tsw) = n * (15 * Tsw) := by ring
          _ ≤ n * (2 * K) := Nat.mul_le_mul_left _ hτ
          _ = 2 * (n * K) := by ring
      have h2 : (n + 1) * K ≤ (7 * r) * K := Nat.mul_le_mul_right K hnr
      have e1 : (n + 1) * K = n * K + K := by ring
      have e2 : (7 * r) * K = 7 * (r * K) := by ring
      omega
    have hB : 15 * (Q * (n + 2) + 2 * L + n) < K := by
      have h49 : 4 * n + 9 ≤ Q * (4 * n + 9) := Nat.le_mul_of_pos_left _ (by omega)
      have e : Q * (5 * n + 11) = Q * (n + 2) + Q * (4 * n + 9) := by ring
      have e' : 15 * Q * (5 * n + 11) = 15 * (Q * (5 * n + 11)) := by ring
      omega
    have hB' : 15 * (r * (Q * (n + 2) + 2 * L + n)) < r * K := by
      have := Nat.mul_lt_mul_of_pos_left hB (show 0 < r by omega)
      calc 15 * (r * (Q * (n + 2) + 2 * L + n)) = r * (15 * (Q * (n + 2) + 2 * L + n)) := by ring
        _ < r * K := this
    have hsum : n * Tsw + r * (Q * (n + 2) + 2 * L + n) < r * K := by omega
    have h3 : 0 < 3 ^ n := by positivity
    have hTQ : T * Q ≤ 3 ^ n * Q := Nat.mul_le_mul_right _ hTn.le
    calc 3 ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n))
        ≤ 3 ^ n * (n * Tsw) + r * (3 ^ n * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) := by
          gcongr
      _ = 3 ^ n * (n * Tsw + r * (Q * (n + 2) + 2 * L + n)) := by ring
      _ < 3 ^ n * (r * K) := Nat.mul_lt_mul_of_pos_left hsum h3
      _ = r * (3 ^ n * K) := by ring
  exact SwitchDensity.no_two_level_cycle_switch (n := n) (r := r) (Tsw := Tsw) (T := T)
    (U := U) (B := U) (L := L) (by omega) hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (by omega) (hU_of hK hlam0 hΛ) (Nat.le_mul_of_pos_left _ (by positivity)) (hBL_of K lam0)
    hsp (hT_of hK hlam0 hΛ) hsw hnum

end CollatzConjecture.SwitchDensitySharp
