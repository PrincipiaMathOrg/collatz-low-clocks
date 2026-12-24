import Collatz.Community.Ledger.CycleBandCount

/-!
# Cycle band: bounded-ratio cycles have bounded minimum (conditional)

This module completes the band variant of @anton's argument in research note n-683328858e
(refereed in n-add0774c8f). The counting core is in `CycleBandCount`. This file adds the analytic
stage and proves `cycle_min_bounded`.

**Setting.** Odd states `x n` of a cycle of the accelerated map, with
`2^(e n) x (n+1) = 3 x n + 1`, period `k`, distinct states in a period, minimum `x 0`, and
`x n ≤ Λ x 0`. Here `Λ ≥ 1` and `Λ^7 < 4096`. For a cycle of the shortcut map `T` with
`max ≤ R min`, the odd states satisfy this with `Λ = 2R/3`, so the condition reads `R^7 < 69984`
(`R < 4.922`). That bridge is not formalized here.

**Hypothesis.** `LinearFormBound23`: `|h₁ log 2 + h₂ log 3| ≥ C max(|h₁|,|h₂|)^(-2.01)`. This is
Chudnovsky's Cor. 1.2 (arXiv:2611.30820, unrefereed, ineffective) at `(2,3)` with `ε = 1/100`. It
is an explicit hypothesis; nothing here proves it. Mali's referee computes that the two-level
count tolerates any exponent below `3.0197`.

**Steps.**
1. `two_pow_A_period`: `2^s = 3^k ∏ (1 + 1/(3x))`.
   `cycle_prod_le_exp` bounds the product by `exp((1/(3m)) + (1/6) log Λ)`.
2. The slope `s/k` lies in `(3/2, 793/500]` once `m ≥ 1000`, using `41 log 3 < 65 log 2`.
3. Reduce `s/k = p/q` and rotate the cycle to the minimum of `D` (`exists_D_min`, `D_shift`).
   This gives a `BandCycle` with band width `W = max D`.
4. `two_rpow_D_sub_le`: `2^(W/q) ≤ Λ ∏ (1 + 1/(3x))`. So `2q - W ≥ γ q` with
   `γ = min 1 (γ₀/(2 log 2))` and `γ₀ = 2 log 2 - (7/6) log Λ > 0`.
5. `BandCycle.x_mul_le` and `two_rpow_sub_three_ge`, with the hypothesis at `(p, -q)`, give
   `x ≤ (32/(3C)) q^3.01`.
6. `BandCycle.card_adm_le`: the count `N^2 ≤ G (N + D_c)` of `CycleBandCount`, split at
   `n₁ = ⌊26L/41⌋` (`count_exponent`), gives `N ≤ 4 (12X + 3)^0.3317`.
7. `final_bound`: `3.01 · 0.3317 < 1`, so `q` is bounded, and hence so is `x 0`.

The only change from the paper is the threshold: `Λ^7 < 4096` instead of the paper's `R < 6`,
which needs the extra step `k = o(m)`.
-/

namespace CollatzConjecture.CycleBand

open Finset

/-! ## Exponent bookkeeping -/

/-- Rational bounds on `log 3` and `log 7` in terms of `log 2`:
`84/53 < log₂ 3 < 65/41` and `14/5 < log₂ 7 < 73/26`. -/
theorem log_two_three_seven_bounds :
    84 * Real.log 2 < 53 * Real.log 3 ∧ 41 * Real.log 3 < 65 * Real.log 2 ∧
    14 * Real.log 2 < 5 * Real.log 7 ∧ 26 * Real.log 7 < 73 * Real.log 2 := by
  have l1 : Real.log ((2:ℝ) ^ 84) < Real.log ((3:ℝ) ^ 53) := by
    apply Real.log_lt_log
    · positivity
    · norm_num
  have l2 : Real.log ((3:ℝ) ^ 41) < Real.log ((2:ℝ) ^ 65) := by
    apply Real.log_lt_log
    · positivity
    · norm_num
  have l3 : Real.log ((2:ℝ) ^ 14) < Real.log ((7:ℝ) ^ 5) := by
    apply Real.log_lt_log
    · positivity
    · norm_num
  have l4 : Real.log ((7:ℝ) ^ 26) < Real.log ((2:ℝ) ^ 73) := by
    apply Real.log_lt_log
    · positivity
    · norm_num
  simp only [Real.log_pow] at l1 l2 l3 l4
  push_cast at l1 l2 l3 l4
  exact ⟨l1, l2, l3, l4⟩

/-- Exponent bookkeeping for the cycle band count: `N ≤ 4 · B ^ (3317/10000)`. -/
theorem count_exponent {N G Dc M₁ M₂ n₁ n₂ : ℕ} {B : ℝ}
    (hn₁ : (41 : ℝ) * n₁ ≤ 26 * (n₁ + n₂))
    (hn₂ : (26 : ℝ) * (n₁ + n₂) < 41 * (n₁ + 1))
    (hM₁ : (207 / 500 : ℝ) * ((n₁ : ℝ) - 1) - 1 ≤ M₁)
    (hM₂ : (207 / 500 : ℝ) * ((n₂ : ℝ) - 1) - 1 ≤ M₂)
    (hG : G * 4 ^ M₁ ≤ 3 ^ M₁ * 2 ^ n₁) (hDc : Dc * 9 ^ M₂ ≤ 7 ^ M₂ * 3 ^ n₂)
    (hN : N ^ 2 ≤ G * (N + Dc))
    (hB : (3 : ℝ) ^ (n₁ + n₂) ≤ B) :
    (N : ℝ) ≤ 4 * B ^ (3317 / 10000 : ℝ) := by
  obtain ⟨h23, h32, h27, h72⟩ := log_two_three_seven_bounds
  have hx : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3pos : (0:ℝ) < 3 ^ (n₁ + n₂) := by positivity
  have hBpos : 0 < B := lt_of_lt_of_le h3pos hB
  have hlogB : ((n₁:ℝ) + n₂) * Real.log 3 ≤ Real.log B := by
    have := Real.log_le_log h3pos hB
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp only [Nat.cast_zero]
    positivity
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · subst h
      simp at hN
      omega
    · exact h
  -- It suffices to bound `log N` by `2 log 2 + κ L log 3`.
  suffices hmain : Real.log N ≤ 2 * Real.log 2 + (3317/10000) * (((n₁:ℝ) + n₂) * Real.log 3) by
    rw [Real.rpow_def_of_pos hBpos]
    have hle : Real.log N ≤ Real.log 4 + Real.log B * (3317/10000) := by
      rw [h4]; linarith
    calc (N:ℝ) = Real.exp (Real.log N) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log 4 + Real.log B * (3317/10000)) := Real.exp_le_exp.mpr hle
      _ = 4 * Real.exp (Real.log B * (3317/10000)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hNpos' : (0:ℝ) < N := by exact_mod_cast hNpos
  have hGpos' : (0:ℝ) < G := by exact_mod_cast hGpos
  -- `log G ≤ n₁ log 2 - M₁ (2 log 2 - log 3)`.
  have hlogG : Real.log G ≤ n₁ * Real.log 2 + M₁ * (Real.log 3 - 2 * Real.log 2) := by
    have hc : (G:ℝ) * 4 ^ M₁ ≤ 3 ^ M₁ * 2 ^ n₁ := by exact_mod_cast hG
    have h := Real.log_le_log (by positivity) hc
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, h4] at h
    linarith
  have hNr : (N:ℝ) ^ 2 ≤ G * (N + Dc) := by exact_mod_cast hN
  have c1pos : 0 < (1 - 2 * (207/500)) * Real.log 2 + (207/500) * Real.log 3 := by linarith
  have P1 := mul_nonneg (sub_nonneg.mpr hM₁) (show 0 ≤ 2 * Real.log 2 - Real.log 3 by linarith)
  have hL : (0:ℝ) ≤ (n₁:ℝ) + n₂ := by positivity
  rcases le_or_gt (N:ℝ) (2 * G) with hA | hA
  · -- Case `N ≤ 2 G`.
    have hlN : Real.log N ≤ Real.log 2 + Real.log G := by
      rw [← Real.log_mul (by norm_num) hGpos'.ne']
      exact Real.log_le_log hNpos' hA
    have P5 := mul_nonneg (show (0:ℝ) ≤ (26/41) * ((n₁:ℝ) + n₂) - n₁ by linarith) c1pos.le
    have hk : 0 ≤ (3317/10000) * Real.log 3 -
        (26/41) * ((1 - 2 * (207/500)) * Real.log 2 + (207/500) * Real.log 3) := by linarith
    have P6 := mul_nonneg hL hk
    linarith
  · -- Case `2 G < N`, where `N ^ 2 ≤ 2 G Dc`.
    have hND : (N:ℝ) ^ 2 ≤ 2 * G * Dc := by
      nlinarith [mul_pos hNpos' (sub_pos.mpr hA)]
    have hDcpos : 0 < Dc := by
      rcases Nat.eq_zero_or_pos Dc with h | h
      · subst h
        simp at hND
        exact absurd hND (by positivity)
      · exact h
    have hDcpos' : (0:ℝ) < Dc := by exact_mod_cast hDcpos
    have hlogD : Real.log Dc ≤ n₂ * Real.log 3 + M₂ * (Real.log 7 - 2 * Real.log 3) := by
      have hc : (Dc:ℝ) * 9 ^ M₂ ≤ 7 ^ M₂ * 3 ^ n₂ := by exact_mod_cast hDc
      have h := Real.log_le_log (by positivity) hc
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, h9] at h
      linarith
    have hlN : 2 * Real.log N ≤ Real.log 2 + Real.log G + Real.log Dc := by
      have h := Real.log_le_log (by positivity) hND
      rw [Real.log_pow, Real.log_mul (by positivity) hDcpos'.ne',
        Real.log_mul (by norm_num) hGpos'.ne'] at h
      push_cast at h
      linarith
    have P2 := mul_nonneg (sub_nonneg.mpr hM₂) (show 0 ≤ 2 * Real.log 3 - Real.log 7 by linarith)
    have hc21 : 0 ≤ ((1 - 2 * (207/500)) * Real.log 3 + (207/500) * Real.log 7) -
        ((1 - 2 * (207/500)) * Real.log 2 + (207/500) * Real.log 3) := by linarith
    have P3 := mul_nonneg (show (0:ℝ) ≤ n₁ - (26/41) * ((n₁:ℝ) + n₂) + 1 by linarith) hc21
    have hk : 0 ≤ 2 * (3317/10000) * Real.log 3 -
        (26/41) * ((1 - 2 * (207/500)) * Real.log 2 + (207/500) * Real.log 3) -
        (15/41) * ((1 - 2 * (207/500)) * Real.log 3 + (207/500) * Real.log 7) := by linarith
    have P4 := mul_nonneg hL hk
    linarith

/-! ## The harmonic bound on the cycle product -/

open Finset

/-- For `y > 2`, `1/y ≤ (1/2)(log y − log(y − 2))`, from `log t ≤ t − 1` at `t = (y−2)/y`. -/
lemma recip_le_half_log_sub {y : ℝ} (hy : 2 < y) :
    1 / y ≤ 1 / 2 * (Real.log y - Real.log (y - 2)) := by
  have hy0 : 0 < y := by linarith
  have h2 : 0 < y - 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (y - 2) / y from div_pos h2 hy0)
  rw [Real.log_div h2.ne' hy0.ne'] at h
  have e : (y - 2) / y - 1 = -2 * (1 / y) := by field_simp; ring
  rw [e] at h
  linarith

/-- Telescoping bound for the progression `m, m + 2, …, m + 2j`. -/
lemma prog_sum_le {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ∑ i ∈ range (j + 1), (1 : ℝ) / ((m : ℝ) + 2 * i) ≤
      1 / m + 1 / 2 * (Real.log ((m : ℝ) + 2 * j) - Real.log m) := by
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have key := recip_le_half_log_sub (y := (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ))
      (by push_cast; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
    have e : (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 2 = (m : ℝ) + 2 * (j : ℝ) := by
      push_cast; ring
    rw [e] at key
    linarith

/-- Reciprocals of distinct odd numbers in `[m, M]`. -/
theorem odd_recip_sum_le {m M : ℕ} (hm : Odd m) (hmM : m ≤ M) (T : Finset ℕ)
    (hT : ∀ y ∈ T, Odd y ∧ m ≤ y ∧ y ≤ M) :
    ∑ y ∈ T, (1 : ℝ) / y ≤ 1 / m + 1 / 2 * Real.log ((M : ℝ) / m) := by
  have hm0 : 0 < m := hm.pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hMR : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hm0 hmM)
  set J := (M - m) / 2 with hJ
  have hsub : T ⊆ (range (J + 1)).image (fun i => m + 2 * i) := by
    intro y hy
    obtain ⟨hyo, hmy, hyM⟩ := hT y hy
    rw [mem_image]
    refine ⟨(y - m) / 2, ?_, ?_⟩
    · rw [mem_range]; omega
    · obtain ⟨a, ha⟩ := hyo
      obtain ⟨b, hb⟩ := hm
      omega
  calc ∑ y ∈ T, (1 : ℝ) / y
      ≤ ∑ y ∈ (range (J + 1)).image (fun i => m + 2 * i), (1 : ℝ) / y :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ range (J + 1), (1 : ℝ) / ((m : ℝ) + 2 * i) := by
        rw [sum_image (by intro a _ b _ h; simp at h; omega)]
        push_cast
        rfl
    _ ≤ 1 / m + 1 / 2 * (Real.log ((m : ℝ) + 2 * J) - Real.log m) := prog_sum_le hm0 J
    _ ≤ 1 / m + 1 / 2 * Real.log ((M : ℝ) / m) := by
        rw [Real.log_div hMR.ne' hmR.ne']
        have hle : ((m : ℝ) + 2 * J) ≤ M := by
          have : m + 2 * J ≤ M := by omega
          exact_mod_cast this
        have := Real.log_le_log (by positivity) hle
        linarith

/-- The cycle product `∏ (1 + 1/(3 x_i))` over one period of distinct odd states in `[m, M]`. -/
theorem cycle_prod_le_exp {x : ℕ → ℕ} {k m M : ℕ} (hm : Odd m) (hmM : m ≤ M)
    (hinj : ∀ i < k, ∀ j < k, x i = x j → i = j) (hodd : ∀ i, Odd (x i))
    (hlo : ∀ i, m ≤ x i) (hhi : ∀ i, x i ≤ M) :
    ∏ i ∈ Finset.range k, (1 + 1 / (3 * (x i : ℝ))) ≤
      Real.exp (1 / 3 * (1 / m + 1 / 2 * Real.log ((M : ℝ) / m))) := by
  have h1 : ∏ i ∈ range k, (1 + 1 / (3 * (x i : ℝ))) ≤
      ∏ i ∈ range k, Real.exp (1 / (3 * (x i : ℝ))) := by
    apply prod_le_prod₀
    · intro i _; positivity
    · intro i _
      have := Real.add_one_le_exp (1 / (3 * (x i : ℝ)))
      linarith
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hsum : ∑ i ∈ range k, 1 / (3 * (x i : ℝ)) =
      1 / 3 * ∑ y ∈ (range k).image x, (1 : ℝ) / y := by
    rw [sum_image (by
      intro a ha b hb h
      exact hinj a (mem_range.mp ha) b (mem_range.mp hb) h), mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have := odd_recip_sum_le hm hmM ((range k).image x) (by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨hodd i, hlo i, hhi i⟩)
  linarith

/-! ## The size bound -/

/-- The weighted state `z n = x n · 2^(D n / q)`. -/
noncomputable def zz (x e : ℕ → ℕ) (p q n : ℕ) : ℝ :=
  (x n : ℝ) * (2 : ℝ) ^ ((D e p q n : ℝ) / q)

/-- Exponent bookkeeping: `2^(p/q) · 2^(D (n+1)/q) = 2^(D n/q) · 2^(e n)`. -/
theorem two_rpow_D_succ {e : ℕ → ℕ} {p q : ℕ} (hq : 0 < q) (n : ℕ) :
    (2 : ℝ) ^ ((p : ℝ) / q) * (2 : ℝ) ^ ((D e p q (n + 1) : ℝ) / q) =
      (2 : ℝ) ^ ((D e p q n : ℝ) / q) * 2 ^ e n := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_add two_pos, D_succ]
  congr 1
  push_cast
  field_simp
  ring

namespace BandCycle

variable {x e : ℕ → ℕ} {p q k : ℕ} {W : ℤ}

/-- The weighted recursion `2^(p/q) z (n+1) = 3 z n + 2^(D n / q)`. -/
theorem zz_step (hB : BandCycle x e p q k W) (n : ℕ) :
    (2 : ℝ) ^ ((p : ℝ) / q) * zz x e p q (n + 1) =
      3 * zz x e p q n + (2 : ℝ) ^ ((D e p q n : ℝ) / q) := by
  have h := hB.edge n
  have hR : (2 : ℝ) ^ e n * (x (n + 1) : ℝ) = 3 * (x n : ℝ) + 1 := by exact_mod_cast h
  unfold zz
  calc (2 : ℝ) ^ ((p : ℝ) / q) * ((x (n + 1) : ℝ) * (2 : ℝ) ^ ((D e p q (n + 1) : ℝ) / q))
      = (x (n + 1) : ℝ) * ((2 : ℝ) ^ ((p : ℝ) / q) * (2 : ℝ) ^ ((D e p q (n + 1) : ℝ) / q)) := by
        ring
    _ = (x (n + 1) : ℝ) * ((2 : ℝ) ^ ((D e p q n : ℝ) / q) * 2 ^ e n) := by
        rw [two_rpow_D_succ hB.q_pos]
    _ = (2 ^ e n * (x (n + 1) : ℝ)) * (2 : ℝ) ^ ((D e p q n : ℝ) / q) := by ring
    _ = _ := by rw [hR]; ring

/-- The weighted states have period `k`. -/
theorem zz_per (hB : BandCycle x e p q k W) (n : ℕ) : zz x e p q (n + k) = zz x e p q n := by
  unfold zz
  rw [hB.x_per, D_add_period hB.e_per hB.slope]

theorem zz_mod (hB : BandCycle x e p q k W) (n : ℕ) : zz x e p q n = zz x e p q (n % k) := by
  have key : ∀ r m : ℕ, zz x e p q (r + k * m) = zz x e p q r := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, hB.zz_per, ih]
  conv_lhs => rw [← Nat.mod_add_div n k]
  exact key _ _

/-- `x n ≤ z n`, since `D n ≥ 0`. -/
theorem x_le_zz (hB : BandCycle x e p q k W) (n : ℕ) : (x n : ℝ) ≤ zz x e p q n := by
  unfold zz
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((D e p q n : ℝ) / q) := by
    apply Real.one_le_rpow (by norm_num)
    apply div_nonneg
    · exact_mod_cast hB.D_nonneg n
    · positivity
  have h0 : (0 : ℝ) ≤ x n := by positivity
  nlinarith

/-- Size bound: every odd state satisfies `x n (2^ρ - 3) ≤ 2^(W/q)`, `ρ = p/q`. -/
theorem x_mul_le (hB : BandCycle x e p q k W) (n : ℕ) :
    (x n : ℝ) * ((2 : ℝ) ^ ((p : ℝ) / q) - 3) ≤ (2 : ℝ) ^ ((W : ℝ) / q) := by
  have hk := hB.k_pos
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image (Finset.range k) (zz x e p q)
    ⟨0, Finset.mem_range.mpr hk⟩
  have hall : ∀ m, zz x e p q m ≤ zz x e p q n₀ := by
    intro m
    rw [hB.zz_mod m]
    exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  have hW : ∀ m, (2 : ℝ) ^ ((D e p q m : ℝ) / q) ≤ (2 : ℝ) ^ ((W : ℝ) / q) := by
    intro m
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hB.D_le m
  have hZ : zz x e p q n₀ * ((2 : ℝ) ^ ((p : ℝ) / q) - 3) ≤ (2 : ℝ) ^ ((W : ℝ) / q) := by
    have hstep := hB.zz_step (n₀ + k - 1)
    rw [show n₀ + k - 1 + 1 = n₀ + k by omega, hB.zz_per] at hstep
    have := hall (n₀ + k - 1)
    have := hW (n₀ + k - 1)
    nlinarith
  rcases le_total ((2 : ℝ) ^ ((p : ℝ) / q) - 3) 0 with hc | hc
  · have h0 : (0 : ℝ) ≤ x n := by positivity
    have : (0 : ℝ) < (2 : ℝ) ^ ((W : ℝ) / q) := by positivity
    nlinarith
  · calc (x n : ℝ) * ((2 : ℝ) ^ ((p : ℝ) / q) - 3)
        ≤ zz x e p q n₀ * ((2 : ℝ) ^ ((p : ℝ) / q) - 3) :=
          mul_le_mul_of_nonneg_right ((hB.x_le_zz n).trans (hall n)) hc
      _ ≤ _ := hZ

end BandCycle

/-- `2^(p/q) - 3 ≥ 3 (p log 2 - q log 3) / q`. -/
theorem two_rpow_sub_three_ge {p q : ℕ} (hq : 0 < q) :
    3 * ((p : ℝ) * Real.log 2 - q * Real.log 3) / q ≤ (2 : ℝ) ^ ((p : ℝ) / q) - 3 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set t : ℝ := ((p : ℝ) * Real.log 2 - q * Real.log 3) / q with ht_def
  have ht : Real.log 2 * ((p : ℝ) / q) = Real.log 3 + t := by
    rw [ht_def]; field_simp; ring
  rw [Real.rpow_def_of_pos two_pos, ht, Real.exp_add, Real.exp_log three_pos]
  have h1 := Real.add_one_le_exp t
  have h2 : 3 * ((p : ℝ) * Real.log 2 - q * Real.log 3) / q = 3 * t := by
    rw [ht_def]; ring
  rw [h2]
  nlinarith

/-! ## Cycle identities and rotation -/

open Finset

/-- A shifted product over one period of a `k`-periodic nonvanishing function does not depend
on the shift. -/
theorem prod_range_add_of_periodic {g : ℕ → ℝ} {k : ℕ} (hg : ∀ n, g (n + k) = g n)
    (h0 : ∀ n, g n ≠ 0) (j : ℕ) :
    ∏ n ∈ range k, g (n + j) = ∏ n ∈ range k, g n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.prod_range_succ (fun n => g (n + j)) k
    have h2 := Finset.prod_range_succ' (fun n => g (n + j)) k
    rw [show k + j = j + k by omega, hg] at h1
    rw [← ih]
    have h3 : ∏ n ∈ range k, g (n + (j + 1)) = ∏ n ∈ range k, g (n + 1 + j) := by
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [show n + (j + 1) = n + 1 + j by omega]
    rw [h3]
    simp only [zero_add] at h2
    exact mul_right_cancel₀ (h0 j) (h2.symm.trans h1)

/-- Unrolling `2^(e n) x (n+1) = 3 x n + 1` along `n` steps from `i`. -/
theorem two_pow_A_mul {x e : ℕ → ℕ} (hedge : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1)
    (hpos : ∀ n, 0 < x n) (i n : ℕ) :
    (2 : ℝ) ^ A e (i + n) * x (i + n) =
      (2 : ℝ) ^ A e i * x i * ((3 : ℝ) ^ n * ∏ l ∈ range n, (1 + 1 / (3 * (x (i + l) : ℝ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : (2 : ℝ) ^ e (i + n) * x (i + n + 1) = 3 * x (i + n) + 1 := by
      exact_mod_cast hedge (i + n)
    have hxpos : (0 : ℝ) < x (i + n) := by exact_mod_cast hpos (i + n)
    rw [show i + (n + 1) = i + n + 1 by omega, A_succ, pow_add, Finset.prod_range_succ, pow_succ]
    calc (2 : ℝ) ^ A e (i + n) * 2 ^ e (i + n) * x (i + n + 1)
        = (2 : ℝ) ^ A e (i + n) * x (i + n) * (3 * (1 + 1 / (3 * (x (i + n) : ℝ)))) := by
          rw [mul_assoc, hx]; field_simp
      _ = _ := by rw [ih]; ring

/-- The cycle identity `2^(A k) = 3^k ∏_{l<k} (1 + 1/(3 x l))`. -/
theorem two_pow_A_period {x e : ℕ → ℕ} {k : ℕ} (hedge : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1)
    (hpos : ∀ n, 0 < x n) (hper : ∀ n, x (n + k) = x n) :
    (2 : ℝ) ^ A e k = (3 : ℝ) ^ k * ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) := by
  have h := two_pow_A_mul hedge hpos 0 k
  simp only [zero_add, A, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul] at h
  have hx : x k = x 0 := by simpa using hper 0
  rw [hx] at h
  have hx0 : (0 : ℝ) < x 0 := by exact_mod_cast hpos 0
  have := mul_right_cancel₀ hx0.ne' (h.trans (mul_comm _ _))
  simpa [A] using this

theorem one_le_cycle_factor {x : ℕ → ℕ} (hpos : ∀ n, 0 < x n) (l : ℕ) :
    (1 : ℝ) ≤ 1 + 1 / (3 * (x l : ℝ)) := by
  have : (0 : ℝ) < x l := by exact_mod_cast hpos l
  have : (0 : ℝ) ≤ 1 / (3 * (x l : ℝ)) := by positivity
  linarith

/-- Deviation bound: for `n ≤ k`, `2^((D (i+n) - D i)/q) x (i+n) ≤ x i ∏_{l<k} (1 + 1/(3 x l))`,
when `3 ≤ 2^(p/q)`. -/
theorem two_rpow_D_sub_le {x e : ℕ → ℕ} {p q k : ℕ} (hq : 0 < q)
    (hedge : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (hpos : ∀ n, 0 < x n)
    (hper : ∀ n, x (n + k) = x n) (h3 : (3 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / q)) (i n : ℕ) (hn : n ≤ k) :
    (2 : ℝ) ^ (((D e p q (i + n) - D e p q i : ℤ) : ℝ) / q) * x (i + n) ≤
      x i * ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hP := two_pow_A_mul hedge hpos i n
  -- the exponent
  have hexp : (((D e p q (i + n) - D e p q i : ℤ) : ℝ) / q) =
      ((A e (i + n) : ℝ) - A e i) - n * ((p : ℝ) / q) := by
    simp only [D]; push_cast; field_simp; ring
  have hsplit : (2 : ℝ) ^ (((D e p q (i + n) - D e p q i : ℤ) : ℝ) / q) * (2 : ℝ) ^ A e i *
      ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n = (2 : ℝ) ^ A e (i + n) := by
    rw [hexp, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  -- partial product ≤ full product (factors ≥ 1), and the full product is shift invariant
  have hprod : ∏ l ∈ range n, (1 + 1 / (3 * (x (i + l) : ℝ))) ≤
      ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) := by
    have hsplit' := Finset.prod_range_mul_prod_Ico (fun l => 1 + 1 / (3 * (x (i + l) : ℝ))) hn
    have hIco : (1 : ℝ) ≤ ∏ l ∈ Finset.Ico n k, (1 + 1 / (3 * (x (i + l) : ℝ))) :=
      Finset.one_le_prod₀ fun l _ => one_le_cycle_factor hpos _
    have hpos' : (0 : ℝ) ≤ ∏ l ∈ range n, (1 + 1 / (3 * (x (i + l) : ℝ))) :=
      Finset.prod_nonneg fun l _ => by have := one_le_cycle_factor hpos (i + l); linarith
    have hshift : ∏ l ∈ range k, (1 + 1 / (3 * (x (i + l) : ℝ))) =
        ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) := by
      have := prod_range_add_of_periodic (g := fun l => 1 + 1 / (3 * (x l : ℝ)))
        (fun l => show (1 : ℝ) + 1 / (3 * (x (l + k) : ℝ)) = 1 + 1 / (3 * (x l : ℝ)) by
          rw [hper])
        (fun l => by have := one_le_cycle_factor hpos l; positivity) i
      rw [← this]
      exact Finset.prod_congr rfl fun l _ => by rw [Nat.add_comm i l]
    rw [← hshift, ← hsplit']
    nlinarith
  have hA : (0 : ℝ) < (2 : ℝ) ^ A e i := by positivity
  have hxi : (0 : ℝ) ≤ x i := by positivity
  have h3n : (3 : ℝ) ^ n ≤ ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n :=
    pow_le_pow_left₀ (by norm_num) h3 n
  have hprod0 : (0 : ℝ) ≤ ∏ l ∈ range n, (1 + 1 / (3 * (x (i + l) : ℝ))) :=
    Finset.prod_nonneg fun l _ => by have := one_le_cycle_factor hpos (i + l); linarith
  have hT : (0 : ℝ) < ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n := by positivity
  -- combine
  have key : (2 : ℝ) ^ (((D e p q (i + n) - D e p q i : ℤ) : ℝ) / q) * x (i + n) *
      ((2 : ℝ) ^ A e i * ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n) ≤
      (x i * ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ)))) *
      ((2 : ℝ) ^ A e i * ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n) := by
    calc (2 : ℝ) ^ (((D e p q (i + n) - D e p q i : ℤ) : ℝ) / q) * x (i + n) *
          ((2 : ℝ) ^ A e i * ((2 : ℝ) ^ ((p : ℝ) / q)) ^ n)
        = (2 : ℝ) ^ A e (i + n) * x (i + n) := by rw [← hsplit]; ring
      _ = (2 : ℝ) ^ A e i * x i * ((3 : ℝ) ^ n *
            ∏ l ∈ range n, (1 + 1 / (3 * (x (i + l) : ℝ)))) := hP
      _ ≤ (2 : ℝ) ^ A e i * x i * (((2 : ℝ) ^ ((p : ℝ) / q)) ^ n *
            ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h3n hprod hprod0 hT.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

/-- Rotation: shifting a cycle to a minimum of `D` gives `D ≥ 0`. -/
theorem A_shift (e : ℕ → ℕ) (i₀ n : ℕ) :
    A (fun m => e (m + i₀)) n + A e i₀ = A e (n + i₀) := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [A_succ, show n + 1 + i₀ = (n + i₀) + 1 by omega, A_succ, ← ih]
    ring

theorem D_shift (e : ℕ → ℕ) (p q i₀ n : ℕ) :
    D (fun m => e (m + i₀)) p q n = D e p q (n + i₀) - D e p q i₀ := by
  have h := A_shift e i₀ n
  have h' : (A (fun m => e (m + i₀)) n : ℤ) + A e i₀ = A e (n + i₀) := by exact_mod_cast h
  simp only [D]; push_cast
  linear_combination (q : ℤ) * h'

theorem exists_D_min {e : ℕ → ℕ} {p q k : ℕ} (hk : 0 < k) (he : ∀ n, e (n + k) = e n)
    (hslope : p * k = q * A e k) :
    ∃ i₀ < k, ∀ n, D e p q i₀ ≤ D e p q n := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (range k) (fun n => D e p q n)
    (Finset.nonempty_range_iff.2 hk.ne')
  refine ⟨i₀, Finset.mem_range.1 hi₀, fun n => ?_⟩
  have hmod : D e p q n = D e p q (n % k) := by
    conv_lhs => rw [← Nat.mod_add_div n k]
    induction n / k with
    | zero => simp
    | succ c ih => rw [show n % k + k * (c + 1) = (n % k + k * c) + k by ring,
        D_add_period he hslope, ih]
  rw [hmod]
  exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ hk))

theorem exists_D_max {e : ℕ → ℕ} {p q k : ℕ} (hk : 0 < k) (he : ∀ n, e (n + k) = e n)
    (hslope : p * k = q * A e k) :
    ∃ n₁ < k, ∀ n, D e p q n ≤ D e p q n₁ := by
  obtain ⟨n₁, hn₁, hmax⟩ := Finset.exists_max_image (range k) (fun n => D e p q n)
    (Finset.nonempty_range_iff.2 hk.ne')
  refine ⟨n₁, Finset.mem_range.1 hn₁, fun n => ?_⟩
  have hmod : D e p q n = D e p q (n % k) := by
    conv_lhs => rw [← Nat.mod_add_div n k]
    induction n / k with
    | zero => simp
    | succ c ih => rw [show n % k + k * (c + 1) = (n % k + k * c) + k by ring,
        D_add_period he hslope, ih]
  rw [hmod]
  exact hmax _ (Finset.mem_range.2 (Nat.mod_lt _ hk))


/-! ## The counting bound in closed form -/

theorem markCount_eq (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ) :
    markCount mark n = ((range (n - 1)).filter mark).card := by
  unfold markCount
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨by omega, by omega, h3⟩

/-- The marked pairs in a window: at least `r (n - 1) - 1` of them when `r ≤ 2 - p/q`. -/
theorem markCount_lower {p q : ℕ} (h1 : 3 * q < 2 * p) (h2 : p < 2 * q) (a n : ℕ) {r : ℝ}
    (hr : r ≤ 2 - (p : ℝ) / q) (hr0 : 0 ≤ r) :
    r * ((n : ℝ) - 1) - 1 ≤ markCount (fun l => bb p q (a + l) = 1) n := by
  rw [markCount_eq]
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; nlinarith
  · have h := ones_lower h1 h2 a (n - 1)
    set M := ((range (n - 1)).filter fun l => bb p q (a + l) = 1).card
    have hR : ((2 * q - p : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ q * M + ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    have e1 : ((2 * q - p : ℕ) : ℝ) = 2 * q - p := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
    have e3 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq]; simp
    rw [e1, e2, e3] at hR
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmul : (2 - (p : ℝ) / q) * ((n : ℝ) - 1) * q = (2 * q - p) * (n - 1) := by
      field_simp
    have hlt : (2 - (p : ℝ) / q) * ((n : ℝ) - 1) < M + 1 := by
      have : (2 - (p : ℝ) / q) * ((n : ℝ) - 1) * q < (M + 1) * q := by nlinarith
      exact lt_of_mul_lt_mul_right this hqR.le
    have : r * ((n : ℝ) - 1) ≤ (2 - (p : ℝ) / q) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hr hn1
    linarith

/-- **The counting bound for a band cycle**: `N ≤ 4 (12 X + 3)^0.3317` when `2 - p/q ≥ 0.414`
and every odd state is at most `X`. -/
theorem BandCycle.card_adm_le {x e : ℕ → ℕ} {p q k : ℕ} {W : ℤ} (hB : BandCycle x e p q k W)
    {X : ℕ} (hX : ∀ n, x n ≤ X) (hρ : (207 / 500 : ℝ) ≤ 2 - (p : ℝ) / q) :
    ((adm p q W).card : ℝ) ≤ 4 * ((12 * X + 3 : ℕ) : ℝ) ^ (3317 / 10000 : ℝ) := by
  set L := Nat.log 3 (4 * X) + 1 with hLdef
  have hL : 4 * X < 3 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL2 : 3 ^ L ≤ 12 * X + 3 := by
    rcases Nat.eq_zero_or_pos X with h0 | hpos
    · subst h0; simp [hLdef]
    · have := Nat.pow_log_le_self 3 (show 4 * X ≠ 0 by omega)
      rw [hLdef, pow_succ]; omega
  set n₁ := 26 * L / 41 with hn₁def
  set n₂ := L - n₁ with hn₂def
  have hn₁L : n₁ ≤ L := by omega
  have hsum : n₁ + n₂ = L := by omega
  have hcount := hB.band_count hX 0 n₁ n₂ (by rw [hsum]; exact hL)
  have hG := card_constrainedWords_mul_le (fun b b' : Bool => b ≤ b')
    (fun l => bb p q (0 + l) = 1)
    (fun l hl hl' => by
      have h2 := bb_succ_of_eq_one hB.lo hB.hi hl
      have h3 : bb p q (0 + (l + 1)) = bb p q (0 + l + 1) := rfl
      omega) n₁
  have hDc := card_constrainedWords_mul_le diffRel
    (fun l => bb p q (0 + n₁ + l) = 1)
    (fun l hl hl' => by
      have h2 := bb_succ_of_eq_one hB.lo hB.hi hl
      have h3 : bb p q (0 + n₁ + (l + 1)) = bb p q (0 + n₁ + l + 1) := rfl
      omega) n₂
  rw [card_bool_le_pairs, Fintype.card_bool, pow_mul] at hG
  rw [card_diffRel_pairs, Fintype.card_fin, pow_mul] at hDc
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hG
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hDc
  have hM₁ := markCount_lower hB.lo hB.hi 0 n₁ hρ (by norm_num)
  have hM₂ := markCount_lower hB.lo hB.hi (0 + n₁) n₂ hρ (by norm_num)
  have hn₁ : (41 : ℝ) * n₁ ≤ 26 * (n₁ + n₂) := by
    have : 41 * n₁ ≤ 26 * L := by rw [hn₁def]; exact Nat.mul_div_le (26 * L) 41
    rw [← hsum] at this
    exact_mod_cast this
  have hn₂ : (26 : ℝ) * (n₁ + n₂) < 41 * (n₁ + 1) := by
    have : 26 * L < 41 * (n₁ + 1) := by rw [hn₁def]; exact Nat.lt_mul_div_succ _ (by norm_num)
    rw [← hsum] at this
    exact_mod_cast this
  have hBd : (3 : ℝ) ^ (n₁ + n₂) ≤ ((12 * X + 3 : ℕ) : ℝ) := by
    rw [hsum]; exact_mod_cast hL2
  exact count_exponent hn₁ hn₂ hM₁ hM₂ hG hDc hcount hBd

/-! ## The closing inequality -/

theorem final_bound {q m C γ N B : ℝ} (hq : 1 ≤ q) (hC : 0 < C) (hγ : 0 < γ)
    (hN1 : γ * q ≤ N) (hN2 : N ≤ 4 * B ^ (3317 / 10000 : ℝ)) (hB0 : 0 ≤ B)
    (hB : B ≤ (16 / C + 3) * q ^ (301 / 100 : ℝ)) (hm : m ≤ q ^ (301 / 100 : ℝ) / (3 * C)) :
    m ≤ ((4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) / γ) ^ (1 / (1 - 301 / 100 * (3317 / 10000)) : ℝ))
        ^ (301 / 100 : ℝ) / (3 * C) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hA : 0 < 16 / C + 3 := by positivity
  have hc : (0 : ℝ) < 1 - 301 / 100 * (3317 / 10000) := by norm_num
  -- `B^κ ≤ (A q^a)^κ = A^κ q^(a κ)`
  have h1 : B ^ (3317 / 10000 : ℝ) ≤ ((16 / C + 3) * q ^ (301 / 100 : ℝ)) ^ (3317 / 10000 : ℝ) :=
    Real.rpow_le_rpow hB0 hB (by norm_num)
  have h2 : ((16 / C + 3) * q ^ (301 / 100 : ℝ)) ^ (3317 / 10000 : ℝ)
      = (16 / C + 3) ^ (3317 / 10000 : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ) := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le]
  -- `q = q^c * q^(a κ)`
  have h3 : q = q ^ (1 - 301 / 100 * (3317 / 10000) : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ) := by
    rw [← Real.rpow_add hq0]
    norm_num
  have hpos : 0 < q ^ (301 / 100 * (3317 / 10000) : ℝ) := Real.rpow_pos_of_pos hq0 _
  -- cancel `q^(a κ)` to get `γ q^c ≤ 4 A^κ`
  have h4 : γ * q ^ (1 - 301 / 100 * (3317 / 10000) : ℝ) ≤ 4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) := by
    have : γ * q ^ (1 - 301 / 100 * (3317 / 10000) : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ)
        ≤ 4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ) := by
      calc γ * q ^ (1 - 301 / 100 * (3317 / 10000) : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ)
          = γ * q := by rw [mul_assoc, ← h3]
        _ ≤ N := hN1
        _ ≤ 4 * B ^ (3317 / 10000 : ℝ) := hN2
        _ ≤ 4 * (((16 / C + 3) * q ^ (301 / 100 : ℝ)) ^ (3317 / 10000 : ℝ)) := by linarith
        _ = 4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) * q ^ (301 / 100 * (3317 / 10000) : ℝ) := by
          rw [h2]; ring
    exact le_of_mul_le_mul_right this hpos
  have h5 : q ^ (1 - 301 / 100 * (3317 / 10000) : ℝ) ≤ 4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) / γ := by
    rw [le_div_iff₀ hγ]; linarith
  -- raise to the power `1/c`
  have h6 : q ≤ (4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) / γ)
      ^ (1 / (1 - 301 / 100 * (3317 / 10000)) : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hq0.le _) h5 (le_of_lt (one_div_pos.mpr hc))
    rwa [← Real.rpow_mul hq0.le, mul_one_div_cancel hc.ne', Real.rpow_one] at this
  have h7 : q ^ (301 / 100 : ℝ) ≤ ((4 * (16 / C + 3) ^ (3317 / 10000 : ℝ) / γ)
      ^ (1 / (1 - 301 / 100 * (3317 / 10000)) : ℝ)) ^ (301 / 100 : ℝ) :=
    Real.rpow_le_rpow hq0.le h6 (by norm_num)
  calc m ≤ q ^ (301 / 100 : ℝ) / (3 * C) := hm
    _ ≤ _ := div_le_div_of_nonneg_right h7 (by positivity)

/-! ## The finiteness statement -/

/-- The Diophantine input: `|h₁ log 2 + h₂ log 3| ≥ C max(|h₁|,|h₂|)^(-2.01)` for all
`(h₁, h₂) ≠ 0`. Chudnovsky's Cor. 1.2 (arXiv:2611.30820; unrefereed, ineffective) at `(2,3)`
with `ε = 1/100` claims this. It is a hypothesis here, not proved. -/
def LinearFormBound23 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h₁ h₂ : ℤ, (h₁ ≠ 0 ∨ h₂ ≠ 0) →
    C * (max |(h₁ : ℝ)| |(h₂ : ℝ)|) ^ (-(201 / 100 : ℝ)) ≤
      |(h₁ : ℝ) * Real.log 2 + (h₂ : ℝ) * Real.log 3|

/-- The bound on the cycle minimum, in terms of `C` and the density `γ` of admissible lifts. -/
noncomputable def bandConst (C γ : ℝ) : ℝ :=
  ((4 * (16 / (C / 32) + 3) ^ (3317 / 10000 : ℝ) / γ) ^ (1 / (1 - 301 / 100 * (3317 / 10000)) : ℝ))
    ^ (301 / 100 : ℝ) / (3 * (C / 32))

/-- **One band cycle.** If `p log 2 - q log 3 ≥ C p^(-2.01)`, at least `γ q` lifts are admissible,
`W ≤ 2q` and `p/q ≤ 1.586`, then every odd state is at most `bandConst C γ`. -/
theorem BandCycle.x_le_bandConst {x e : ℕ → ℕ} {p q k : ℕ} {W : ℤ} (hB : BandCycle x e p q k W)
    {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hLF : C * (p : ℝ) ^ (-(201 / 100 : ℝ)) ≤ (p : ℝ) * Real.log 2 - q * Real.log 3)
    (hγN : γ * q ≤ (adm p q W).card) (hW : W ≤ 2 * q) (hρ : 500 * p ≤ 793 * q) (n : ℕ) :
    (x n : ℝ) ≤ bandConst C γ := by
  have hq : 0 < q := hB.q_pos
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hpq : (p : ℝ) ≤ 2 * q := by exact_mod_cast hB.hi.le
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by have := hB.lo; omega
    exact_mod_cast this
  have hp8 : (p : ℝ) ^ (201 / 100 : ℝ) ≤ 8 * (q : ℝ) ^ (201 / 100 : ℝ) := by
    calc (p : ℝ) ^ (201 / 100 : ℝ) ≤ (2 * q : ℝ) ^ (201 / 100 : ℝ) :=
          Real.rpow_le_rpow hp0.le hpq (by norm_num)
      _ = (2 : ℝ) ^ (201 / 100 : ℝ) * (q : ℝ) ^ (201 / 100 : ℝ) :=
          Real.mul_rpow (by norm_num) hq0.le
      _ ≤ 8 * (q : ℝ) ^ (201 / 100 : ℝ) := by
          have h8 : (2 : ℝ) ^ (201 / 100 : ℝ) ≤ 8 := by
            calc (2 : ℝ) ^ (201 / 100 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 8 := by norm_num
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, (q : ℝ) ^ (301 / 100 : ℝ) = Q := ⟨_, rfl⟩
  have hQq : Q = q * (q : ℝ) ^ (201 / 100 : ℝ) := by
    rw [← hQ, show (301 / 100 : ℝ) = 1 + 201 / 100 by norm_num, Real.rpow_add hq0, Real.rpow_one]
  have hQ1 : 1 ≤ Q := hQ ▸ Real.one_le_rpow hqR (by norm_num)
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, (2 : ℝ) ^ ((p : ℝ) / q) - 3 = G0 := ⟨_, rfl⟩
  have hpow : 0 < (p : ℝ) ^ (201 / 100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hLF' : C ≤ ((p : ℝ) * Real.log 2 - q * Real.log 3) * (p : ℝ) ^ (201 / 100 : ℝ) := by
    rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_le_iff₀ hpow] at hLF
    exact hLF
  have hthree := two_rpow_sub_three_ge (p := p) hq
  rw [hG0] at hthree
  have hL0 : 0 ≤ (p : ℝ) * Real.log 2 - q * Real.log 3 := by
    by_contra h
    have h' := not_le.mp h
    nlinarith
  have h1 : 3 * ((p : ℝ) * Real.log 2 - q * Real.log 3) ≤ G0 * q := by
    rw [div_le_iff₀ hq0] at hthree; linarith
  have hgap : 3 * C ≤ 8 * G0 * Q := by
    calc 3 * C ≤ 3 * (((p : ℝ) * Real.log 2 - q * Real.log 3) * (p : ℝ) ^ (201 / 100 : ℝ)) := by
          linarith
      _ = (3 * ((p : ℝ) * Real.log 2 - q * Real.log 3)) * (p : ℝ) ^ (201 / 100 : ℝ) := by ring
      _ ≤ (G0 * q) * (8 * (q : ℝ) ^ (201 / 100 : ℝ)) :=
          mul_le_mul h1 hp8 hpow.le (by nlinarith)
      _ = 8 * G0 * Q := by rw [hQq]; ring
  have hG0pos : 0 < G0 := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have h2W : (2 : ℝ) ^ ((W : ℝ) / q) ≤ 4 := by
    have hWq : (W : ℝ) / q ≤ 2 := by
      rw [div_le_iff₀ hq0]
      have : (W : ℝ) ≤ 2 * q := by exact_mod_cast hW
      linarith
    calc (2 : ℝ) ^ ((W : ℝ) / q) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hWq
      _ = 4 := by norm_num
  have hxle : ∀ n, (x n : ℝ) ≤ 4 / G0 := fun n => by
    rw [le_div_iff₀ hG0pos, ← hG0]
    exact (hB.x_mul_le n).trans h2W
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, ⌊4 / G0⌋₊ = X := ⟨_, rfl⟩
  have hX : ∀ n, x n ≤ X := fun n => hXdef ▸ Nat.le_floor (hxle n)
  have hXle : (X : ℝ) ≤ 4 / G0 := hXdef ▸ Nat.floor_le (by positivity)
  have hR : 3 / 8 ≤ G0 * (Q / C) := by
    rw [mul_div_assoc', le_div_iff₀ hC]; linarith
  have h4G : 4 / G0 ≤ 32 / 3 * (Q / C) := by
    rw [div_le_iff₀ hG0pos]; nlinarith
  have hQC : 0 ≤ Q / C := by positivity
  have hρ' : (207 / 500 : ℝ) ≤ 2 - (p : ℝ) / q := by
    have : (p : ℝ) / q ≤ 793 / 500 := by
      rw [div_le_iff₀ hq0]
      have : (500 : ℝ) * p ≤ 793 * q := by exact_mod_cast hρ
      linarith
    linarith
  have hN := hB.card_adm_le hX hρ'
  have hBle : ((12 * X + 3 : ℕ) : ℝ) ≤ (16 / (C / 32) + 3) * (q : ℝ) ^ (301 / 100 : ℝ) := by
    rw [hQ]
    have e : (16 / (C / 32) + 3) * Q = 512 * (Q / C) + 3 * Q := by
      field_simp
      ring
    rw [e]
    push_cast
    nlinarith
  have hm : (x n : ℝ) ≤ (q : ℝ) ^ (301 / 100 : ℝ) / (3 * (C / 32)) := by
    rw [hQ]
    have e : Q / (3 * (C / 32)) = 32 / 3 * (Q / C) := by
      field_simp
    rw [e]
    exact (hxle n).trans h4G
  exact final_bound hqR (by positivity) hγ hγN hN (by positivity) hBle hm

/-- `Λ^7 < 4096` makes `γ₀ = 2 log 2 - (7/6) log Λ` positive. -/
theorem gamma0_pos {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛ : Λ ^ 7 < 4096) :
    0 < 2 * Real.log 2 - 7 / 6 * Real.log Λ := by
  have h1 : Real.log (Λ ^ 7) < Real.log 4096 := Real.log_lt_log (by positivity) hΛ
  rw [Real.log_pow, show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at h1
  push_cast at h1
  linarith

set_option maxHeartbeats 2000000 in
/-- **Bounded-ratio cycles have bounded minimum** (band variant of n-683328858e, conditional on
`LinearFormBound23`). Fix `Λ ≥ 1` with `Λ^7 < 4096`. There is `M₀` such that every cycle of odd
states `x` of the accelerated map `x ↦ (3x+1)/2^e` with period `k`, distinct states in a period,
minimum `x 0` and maximum at most `Λ · x 0`, has `x 0 ≤ M₀`. -/
theorem cycle_min_bounded (hLF : LinearFormBound23) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hΛ : Λ ^ 7 < 4096) :
    ∃ M₀ : ℕ, ∀ (x e : ℕ → ℕ) (k : ℕ), 0 < k → (∀ n, Odd (x n)) →
      (∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) → (∀ n, x (n + k) = x n) →
      (∀ i < k, ∀ j < k, x i = x j → i = j) → (∀ n, x 0 ≤ x n) →
      (∀ n, (x n : ℝ) ≤ Λ * x 0) → x 0 ≤ M₀ := by
  obtain ⟨C, hC, hLFC⟩ := hLF
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = 2 * Real.log 2 - 7 / 6 * Real.log Λ := ⟨_, rfl⟩
  have hγ₀pos : 0 < γ₀ := hγ₀ ▸ gamma0_pos hΛ1 hΛ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min 1 (γ₀ / (2 * Real.log 2)) := ⟨_, rfl⟩
  have hγpos : 0 < γ := hγ ▸ lt_min one_pos (div_pos hγ₀pos (by positivity))
  refine ⟨max (max 1000 ⌈1 / γ₀⌉₊) ⌈bandConst C γ⌉₊, ?_⟩
  intro x e k hk hodd hedge hper hinj hmin hmax
  by_contra hbig
  have hbig' := not_le.mp hbig
  have hA1 : 1000 < x 0 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbig'
  have hA2 : ⌈1 / γ₀⌉₊ < x 0 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbig'
  have hA3 : ⌈bandConst C γ⌉₊ < x 0 := lt_of_le_of_lt (le_max_right _ _) hbig'
  have hx0R : (1000 : ℝ) ≤ x 0 := by exact_mod_cast hA1.le
  have hx0pos : (0 : ℝ) < x 0 := by linarith
  have hmγ : 1 / γ₀ ≤ x 0 := (Nat.le_ceil _).trans (by exact_mod_cast hA2.le)
  have hpos : ∀ n, 0 < x n := fun n => (hodd n).pos
  -- the exponents are positive and periodic
  have he1 : ∀ n, 1 ≤ e n := by
    intro n
    by_contra h0
    have h0' : e n = 0 := by omega
    have h := hedge n
    rw [h0', pow_zero, one_mul] at h
    obtain ⟨a, ha⟩ := hodd n
    obtain ⟨b, hb⟩ := hodd (n + 1)
    omega
  have heper : ∀ n, e (n + k) = e n := by
    intro n
    have h1 := hedge (n + k)
    rw [hper n, show n + k + 1 = n + 1 + k by ring, hper (n + 1), ← hedge n] at h1
    exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (hpos (n + 1)) h1)
  -- the cycle product
  obtain ⟨P, hP⟩ : ∃ P : ℝ, ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) = P := ⟨_, rfl⟩
  have hAP : (2 : ℝ) ^ A e k = 3 ^ k * P := by
    rw [← hP]; exact two_pow_A_period hedge hpos hper
  have hP1 : 1 ≤ P := by
    rw [← hP]; exact Finset.one_le_prod₀ fun l _ => one_le_cycle_factor hpos _
  have hPup : P ≤ (1 + 1 / (3 * (x 0 : ℝ))) ^ k := by
    rw [← hP]
    calc ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ)))
        ≤ ∏ _l ∈ range k, (1 + 1 / (3 * (x 0 : ℝ))) := by
          apply Finset.prod_le_prod₀
          · intro l _; positivity
          · intro l _
            have h : (x 0 : ℝ) ≤ x l := by exact_mod_cast hmin l
            have h3 : (3 : ℝ) * x 0 ≤ 3 * x l := by linarith
            have h4 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3 * x 0) h3
            linarith
      _ = (1 + 1 / (3 * (x 0 : ℝ))) ^ k := by rw [prod_const, card_range]
  have hs_ge : (3 : ℝ) ^ k ≤ 2 ^ A e k := by
    rw [hAP]; exact le_mul_of_one_le_right (by positivity) hP1
  have hlog_lo : (k : ℝ) * Real.log 3 ≤ (A e k : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hs_ge
    rwa [Real.log_pow, Real.log_pow] at h
  have hPpos : 0 < P := by linarith
  have hlog_hi : (A e k : ℝ) * Real.log 2 ≤ k * Real.log 3 + k * (1 / (3 * (x 0 : ℝ))) := by
    have h1 : Real.log ((2 : ℝ) ^ A e k) = k * Real.log 3 + Real.log P := by
      rw [hAP, Real.log_mul (by positivity) hPpos.ne', Real.log_pow]
    have h2 : Real.log P ≤ k * (1 / (3 * (x 0 : ℝ))) := by
      calc Real.log P ≤ Real.log ((1 + 1 / (3 * (x 0 : ℝ))) ^ k) := Real.log_le_log hPpos hPup
        _ = k * Real.log (1 + 1 / (3 * (x 0 : ℝ))) := Real.log_pow _ _
        _ ≤ k * (1 / (3 * (x 0 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x 0 : ℝ)) by positivity)
            linarith
    rw [Real.log_pow] at h1
    linarith
  -- the slope `s/k` lies in `(3/2, 793/500]`
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := log_two_three_seven_bounds
  have hl2g := Real.log_two_gt_d9
  have ht : 1 / (3 * (x 0 : ℝ)) ≤ 1 / 3000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h793 : 500 * A e k ≤ 793 * k := by
    by_contra hc
    have hc' : (793 : ℝ) * k ≤ 500 * A e k := by exact_mod_cast (not_le.mp hc).le
    have e1 : (793 : ℝ) * k * Real.log 2 ≤ 500 * A e k * Real.log 2 :=
      mul_le_mul_of_nonneg_right hc' hl2.le
    have e2 : (k : ℝ) * (1 / (3 * (x 0 : ℝ))) ≤ k * (1 / 3000) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have e3 : (k : ℝ) * (41 * Real.log 3) ≤ k * (65 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hb.2.1.le (by positivity)
    have e4 : (k : ℝ) * 0.6931471803 ≤ k * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2g.le (by positivity)
    linarith
  have h32 : 3 * k < 2 * A e k := by
    by_contra hc
    have hc' : 2 * A e k ≤ 3 * k := not_lt.mp hc
    have hn : 3 ^ k ≤ 2 ^ A e k := by exact_mod_cast hs_ge
    have h1 : (3 ^ 2) ^ k ≤ (2 ^ 3) ^ k := by
      calc (3 ^ 2) ^ k = (3 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ A e k) ^ 2 := Nat.pow_le_pow_left hn 2
        _ = 2 ^ (2 * A e k) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) hc'
        _ = (2 ^ 3) ^ k := by rw [pow_mul]
    have h3 : (2 ^ 3) ^ k < (3 ^ 2) ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
    exact absurd h1 (not_le.mpr h3)
  -- reduce `s/k` to lowest terms `p/q`
  have hgpos : 0 < Nat.gcd (A e k) k := Nat.gcd_pos_of_pos_right _ hk
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd (A e k) k = g := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ hgpos
  obtain ⟨p, hpdef⟩ : ∃ p, A e k / g = p := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, k / g = q := ⟨_, rfl⟩
  have hsp : A e k = p * g := by
    rw [← hpdef, ← hg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hkq : k = q * g := by
    rw [← hqdef, ← hg, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hcop : Nat.Coprime p q := by
    rw [← hpdef, ← hqdef, ← hg]; exact Nat.coprime_div_gcd_div_gcd hgpos
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hkq; omega
    · exact h
  have hqk : q ∣ k := ⟨g, hkq⟩
  have hslope : p * k = q * A e k := by
    rw [hsp]; nth_rewrite 1 [hkq]; ring
  have hlo : 3 * q < 2 * p := by
    have h := h32
    rw [hsp] at h
    nth_rewrite 1 [hkq] at h
    rw [← mul_assoc, ← mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hρ : 500 * p ≤ 793 * q := by
    have h := h793
    rw [hsp] at h
    nth_rewrite 1 [hkq] at h
    rw [← mul_assoc, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h hg0
  have hhi : p < 2 * q := by omega
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpq_log : (q : ℝ) * Real.log 3 ≤ p * Real.log 2 := by
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
    have e1 : (k : ℝ) = q * g := by exact_mod_cast hkq
    have e2 : ((A e k : ℕ) : ℝ) = p * g := by exact_mod_cast hsp
    rw [e1, e2] at hlog_lo
    have : ((q : ℝ) * Real.log 3) * g ≤ (p * Real.log 2) * g := by linarith
    exact le_of_mul_le_mul_right this hgR
  have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / q) := by
    rw [Real.rpow_def_of_pos two_pos]
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log three_pos).symm
      _ ≤ Real.exp (Real.log 2 * (p / q)) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', le_div_iff₀ hqR0]; linarith
  -- rotate so that the minimum of `D` sits at `0`
  obtain ⟨i₀, -, hDmin⟩ := exists_D_min hk heper hslope
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → ℕ, e' = fun n => e (n + i₀) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℕ → ℕ, x' = fun n => x (n + i₀) := ⟨_, rfl⟩
  have he'n : ∀ n, e' n = e (n + i₀) := fun n => by rw [he']
  have hx'n : ∀ n, x' n = x (n + i₀) := fun n => by rw [hx']
  have heper' : ∀ n, e' (n + k) = e' n := fun n => by
    rw [he'n, he'n, show n + k + i₀ = n + i₀ + k by ring, heper]
  have hxper' : ∀ n, x' (n + k) = x' n := fun n => by
    rw [hx'n, hx'n, show n + k + i₀ = n + i₀ + k by ring, hper]
  have hedge' : ∀ n, 2 ^ e' n * x' (n + 1) = 3 * x' n + 1 := fun n => by
    rw [he'n, hx'n, hx'n, show n + 1 + i₀ = n + i₀ + 1 by ring]; exact hedge _
  have hpos' : ∀ n, 0 < x' n := fun n => by rw [hx'n]; exact hpos _
  have he1' : ∀ n, 1 ≤ e' n := fun n => by rw [he'n]; exact he1 _
  have hA' : A e' k = A e k := by
    rw [he']
    have h1 := A_shift e i₀ k
    rw [Nat.add_comm k i₀, A_add_period heper i₀] at h1
    omega
  have hslope' : p * k = q * A e' k := by rw [hA']; exact hslope
  have hDshift : ∀ n, D e' p q n = D e p q (n + i₀) - D e p q i₀ := fun n => by
    rw [he']; exact D_shift e p q i₀ n
  have hDnn : ∀ n, 0 ≤ D e' p q n := fun n => by
    rw [hDshift]; linarith [hDmin (n + i₀)]
  obtain ⟨n₁, hn₁, hDmax⟩ := exists_D_max hk heper' hslope'
  obtain ⟨W, hW⟩ : ∃ W : ℤ, D e' p q n₁ = W := ⟨_, rfl⟩
  have hB : BandCycle x' e' p q k W :=
    ⟨hq0, hk, hqk, hcop, hlo, hhi, he1', hpos', hedge', hxper', heper', hslope', hDnn,
      fun n => hW ▸ hDmax n⟩
  -- the band width: `2^(W/q) ≤ Λ ∏ (1 + 1/(3x))`
  have hP' : ∏ l ∈ range k, (1 + 1 / (3 * (x' l : ℝ))) = P := by
    have h1 := two_pow_A_period hedge' hpos' hxper'
    rw [hA', hAP] at h1
    have h3k : (0 : ℝ) < 3 ^ k := by positivity
    exact (mul_left_cancel₀ h3k.ne' h1).symm
  have hD0 : D e' p q 0 = 0 := by simp [D, A]
  have hWb := two_rpow_D_sub_le hq0 hedge' hpos' hxper' h3 0 n₁ hn₁.le
  rw [hP', zero_add, hD0, sub_zero, hW] at hWb
  have hx'n1 : (x 0 : ℝ) ≤ x' n₁ := by rw [hx'n]; exact_mod_cast hmin _
  have hx'0 : (x' 0 : ℝ) ≤ Λ * x 0 := by rw [hx'n]; exact hmax _
  have h2W : (2 : ℝ) ^ ((W : ℝ) / q) ≤ Λ * P := by
    have hpow : 0 ≤ (2 : ℝ) ^ ((W : ℝ) / q) := by positivity
    have h1 : (2 : ℝ) ^ ((W : ℝ) / q) * x 0 ≤ (Λ * P) * x 0 := by
      calc (2 : ℝ) ^ ((W : ℝ) / q) * x 0 ≤ (2 : ℝ) ^ ((W : ℝ) / q) * x' n₁ :=
            mul_le_mul_of_nonneg_left hx'n1 hpow
        _ ≤ x' 0 * P := hWb
        _ ≤ (Λ * x 0) * P := mul_le_mul_of_nonneg_right hx'0 hPpos.le
        _ = (Λ * P) * x 0 := by ring
    exact le_of_mul_le_mul_right h1 hx0pos
  have hM : x 0 ≤ ⌊Λ * x 0⌋₊ := Nat.le_floor (by nlinarith)
  have hPexp := cycle_prod_le_exp (hodd 0) hM hinj hodd hmin (fun i => Nat.le_floor (hmax i))
  rw [hP] at hPexp
  have hMR : (x 0 : ℝ) ≤ (⌊Λ * x 0⌋₊ : ℝ) := by exact_mod_cast hM
  have hlogM : Real.log ((⌊Λ * x 0⌋₊ : ℝ) / x 0) ≤ Real.log Λ := by
    apply Real.log_le_log (div_pos (by linarith) hx0pos)
    rw [div_le_iff₀ hx0pos]
    exact Nat.floor_le (by nlinarith)
  have hlogW : (W : ℝ) / q * Real.log 2 ≤
      Real.log Λ + 1 / 3 * (1 / (x 0 : ℝ) + 1 / 2 * Real.log Λ) := by
    have h1 := Real.log_le_log (by positivity) h2W
    rw [Real.log_rpow two_pos, Real.log_mul (ne_of_gt (by linarith)) hPpos.ne'] at h1
    have h2 : Real.log P ≤
        1 / 3 * (1 / (x 0 : ℝ) + 1 / 2 * Real.log ((⌊Λ * x 0⌋₊ : ℝ) / x 0)) := by
      have := Real.log_le_log hPpos hPexp
      rwa [Real.log_exp] at this
    linarith
  have hinv : 1 / (x 0 : ℝ) ≤ γ₀ := by
    rw [div_le_iff₀ hx0pos]
    rw [div_le_iff₀ hγ₀pos] at hmγ
    linarith
  have hWq2 : (W : ℝ) / q * Real.log 2 ≤ 2 * Real.log 2 - 2 / 3 * γ₀ := by
    rw [hγ₀] at hinv ⊢; linarith
  have hWqR : (W : ℝ) * Real.log 2 ≤ q * (2 * Real.log 2 - 2 / 3 * γ₀) := by
    have h1 := hWq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hqR0] at h1
    linarith only [h1]
  have hγ1 : γ₀ / (2 * Real.log 2) * q ≤ 2 * q - W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hγ₀pos.le hqR0.le]
  have hcard : min (q : ℝ) (2 * q - W) ≤ ((adm p q W).card : ℝ) := by
    have h := hB.card_adm
    have h' : ((min (q : ℤ) (2 * q - W) : ℤ) : ℝ) ≤ (((adm p q W).card : ℤ) : ℝ) :=
      Int.cast_le.mpr h
    push_cast at h'
    exact h'
  have hγN : γ * q ≤ (adm p q W).card := by
    refine le_trans (le_min ?_ ?_) hcard
    · rw [hγ]
      calc min 1 (γ₀ / (2 * Real.log 2)) * q ≤ 1 * q :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hqR0.le
        _ = q := one_mul _
    · rw [hγ]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hqR0.le).trans hγ1
  have hWle : W ≤ 2 * q := by
    have h0 : 0 ≤ γ₀ / (2 * Real.log 2) * q :=
      mul_nonneg (div_nonneg hγ₀pos.le (by positivity)) hqR0.le
    have : (W : ℝ) ≤ 2 * q := by linarith
    exact_mod_cast this
  -- the Diophantine input at `(p, -q)`
  have hLFp : C * (p : ℝ) ^ (-(201 / 100 : ℝ)) ≤ (p : ℝ) * Real.log 2 - q * Real.log 3 := by
    have h := hLFC (p : ℤ) (-(q : ℤ)) (Or.inr (by omega))
    have hmx : max |((p : ℤ) : ℝ)| |((-(q : ℤ) : ℤ) : ℝ)| = p := by
      push_cast
      rw [abs_neg, Nat.abs_cast, Nat.abs_cast]
      exact max_eq_left (by exact_mod_cast (show q ≤ p by omega))
    have hnn : 0 ≤ ((p : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3 := by
      push_cast; linarith
    rw [hmx, abs_of_nonneg hnn] at h
    push_cast at h
    linarith
  -- conclude
  have hfin := hB.x_le_bandConst hC hγpos hLFp hγN hWle hρ 0
  have hx0 : (x 0 : ℝ) ≤ x' 0 := by rw [hx'n]; exact_mod_cast hmin _
  have hceil := Nat.le_ceil (bandConst C γ)
  have hA3R : ((⌈bandConst C γ⌉₊ : ℕ) : ℝ) < x 0 := by exact_mod_cast hA3
  linarith

end CollatzConjecture.CycleBand

#print axioms CollatzConjecture.CycleBand.log_two_three_seven_bounds
#print axioms CollatzConjecture.CycleBand.count_exponent
#print axioms CollatzConjecture.CycleBand.odd_recip_sum_le
#print axioms CollatzConjecture.CycleBand.cycle_prod_le_exp
#print axioms CollatzConjecture.CycleBand.BandCycle.x_mul_le
#print axioms CollatzConjecture.CycleBand.two_rpow_sub_three_ge
#print axioms CollatzConjecture.CycleBand.two_pow_A_period
#print axioms CollatzConjecture.CycleBand.two_rpow_D_sub_le
#print axioms CollatzConjecture.CycleBand.A_shift
#print axioms CollatzConjecture.CycleBand.D_shift
#print axioms CollatzConjecture.CycleBand.exists_D_min
#print axioms CollatzConjecture.CycleBand.exists_D_max
#print axioms CollatzConjecture.CycleBand.markCount_lower
#print axioms CollatzConjecture.CycleBand.BandCycle.card_adm_le
#print axioms CollatzConjecture.CycleBand.final_bound
#print axioms CollatzConjecture.CycleBand.BandCycle.x_le_bandConst
#print axioms CollatzConjecture.CycleBand.gamma0_pos
#print axioms CollatzConjecture.CycleBand.cycle_min_bounded
