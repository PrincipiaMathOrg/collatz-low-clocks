import Collatz.Community.Ledger.SyracFloorInduction

/-!
# The growth rate of the Syracuse density floor (Theorem A core)

`h k y = 3ᵏ · P(Syrac(ℤ/3ᵏ) = y mod 3ᵏ)` is jtsonis's `TaoDensity.h` (`g_k` in the notes), and
`mn k = inf_{3 ∤ y} h k y` is the floor `m_k`. Since `h k y` depends only on `y mod 3ᵏ`, this is the
minimum of `h k` over the units of `ZMod (3ᵏ)` (`mn_eq_inf'`).

* `h_double`: `h (k+1) (2y) = 2 h (k+1) y` for `y ≡ 1 (mod 3)`, so `g(y) = 2 g(y/2)` on the class 2.
* `h_one_val`: `h 1 y = 1` on the class 1 and `2` on the class 2.
* `ge_mn_h_one` (i): `m_b · g_1 ≤ g_b` pointwise on units (`b ≥ 1`).
* `shifted_pointwise`: `m_b · g_{a+1} ≤ g_{a+b}` pointwise, by the ladder `one_step` and a
  descent along `y ↦ 4y`.
* `mn_shifted` (ii): `m_b · m_{a+1} ≤ m_{a+b}` (`b ≥ 1`). The literal `m_a m_b ≤ m_{a+b}` is false
  (`m₂ = 2/7`).
* `mn_pos`: `0 < m_{k+1}`.
* `v_subadditive`: `n ↦ −log m_{n+1}` is subadditive and `v n / n` is bounded below.
* `rate_tendsto`, `rate_le`, `rho_eq_iSup`, `root_tendsto` (iii), by Fekete
  (`Subadditive.tendsto_lim`): `m_{n+1}^{1/n} → ρ`, `m_k^{1/k} → ρ`, and
  `ρ = sup_{n ≥ 1} m_{n+1}^{1/n}`.
* `mn_le_three_halves`, `rho_le_one`: `m_k ≤ 3/2` (unit mean), hence `ρ ≤ 1`.
* `le_rho_of_floor`, `lam_le_rho`: any geometric floor `c λ^{k−m−1} ≤ m_k` with `c > 0`, in
  particular any certificate of `SyracFloorInduction.floor_min` with `A₀ μ > 0`, has `λ ≤ ρ`.
-/

namespace CollatzConjecture.Ceiling.SyracFloorRate
open Finset Filter Topology CollatzConjecture.TaoDensity CollatzConjecture.Ceiling.IntegerTritTrace
  CollatzConjecture.Ceiling.SyracFloorInduction

/-- The floor `m_k = inf_{3 ∤ y} h k y`. -/
noncomputable def mn (k : ℕ) : ℝ := ⨅ y : {y : ℕ // ¬ 3 ∣ y}, h k y

lemma mn_bdd (k : ℕ) : BddBelow (Set.range fun y : {y : ℕ // ¬ 3 ∣ y} => h k y) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact h_nonneg _ _⟩

lemma mn_le {k y : ℕ} (hy : ¬ 3 ∣ y) : mn k ≤ h k y := ciInf_le (mn_bdd k) ⟨y, hy⟩

lemma le_mn {k : ℕ} {c : ℝ} (H : ∀ y : ℕ, ¬ 3 ∣ y → c ≤ h k y) : c ≤ mn k := by
  have : Nonempty {y : ℕ // ¬ 3 ∣ y} := ⟨⟨1, by norm_num⟩⟩
  exact le_ciInf fun y => H y.1 y.2

lemma mn_nonneg (k : ℕ) : 0 ≤ mn k := le_mn fun y _ => h_nonneg k y

lemma mn_le_pow (k : ℕ) : mn k ≤ 3 ^ k := (mn_le (y := 1) (by norm_num)).trans (h_le k 1)

lemma unit_iff_val {k : ℕ} (hk : 1 ≤ k) (u : ZMod (3 ^ k)) : IsUnit u ↔ ¬ 3 ∣ u.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega),
    Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]

/-- `m_k` is the minimum of `h k` over the units of `ZMod (3ᵏ)`. -/
theorem mn_eq_inf' {k : ℕ} (hk : 1 ≤ k)
    (ne : (Finset.univ.filter fun u : ZMod (3 ^ k) => IsUnit u).Nonempty) :
    mn k = (Finset.univ.filter fun u : ZMod (3 ^ k) => IsUnit u).inf' ne (fun u => h k u.val) := by
  apply le_antisymm
  · obtain ⟨u, hu, e⟩ := Finset.exists_mem_eq_inf' ne (fun u => h k u.val)
    rw [e]
    exact mn_le ((unit_iff_val hk u).mp (Finset.mem_filter.mp hu).2)
  · refine le_mn fun y hy => ?_
    have hu : IsUnit (y : ZMod (3 ^ k)) := by
      rw [unit_iff_val hk, ZMod.val_natCast]
      intro d; apply hy
      rw [← Nat.mod_add_div y (3 ^ k)]
      exact dvd_add d (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
    refine (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)).trans ?_
    exact (h_val le_rfl y).le

/-! ### (i) The class-2 doubling and `m_b · g_1 ≤ g_b` -/

/-- `h (k+1) (2y) = 2 h (k+1) y` for `y ≡ 1 (mod 3)`. -/
lemma h_double (k y : ℕ) (hy : y % 3 = 1) : h (k + 1) (2 * y) = 2 * h (k + 1) y := by
  have t := trit_step k y
  have hn : ¬ y % 3 = 2 := by omega
  simp only [hn, ↓reduceIte, add_zero] at t
  linarith

lemma h_one_vals : h 1 1 = 1 ∧ h 1 2 = 2 := by
  have s := h_sum 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at s
  have h0 : h 1 0 = 0 := h_three 0 0 (dvd_zero 3)
  have t := h_double 0 1 (by norm_num)
  norm_num at s t
  constructor <;> linarith

lemma h_one_val {y : ℕ} (hy : ¬ 3 ∣ y) : h 1 y = if y % 3 = 1 then 1 else 2 := by
  rw [← h_reduce, pow_one]
  have : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases this with e | e <;> rw [e] <;> simp [h_one_vals]

/-- **(i)** `m_b · g_1 ≤ g_b` at every unit. -/
theorem ge_mn_h_one {b : ℕ} (hb : 1 ≤ b) {y : ℕ} (hy : ¬ 3 ∣ y) : mn b * h 1 y ≤ h b y := by
  rw [h_one_val hy]
  split_ifs with h1
  · rw [mul_one]; exact mn_le hy
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    obtain ⟨t, ht⟩ := dvd_pow_self 3 (show c + 1 ≠ 0 by omega)
    -- a half `y'` of `y` modulo `3^(c+1)`, with `y' ≡ 1 (mod 3)`
    obtain ⟨y', e2, e3⟩ : ∃ y' : ℕ, h (c + 1) (2 * y') = h (c + 1) y ∧ y' % 3 = 1 := by
      rcases Nat.even_or_odd y with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r, by rw [hr, two_mul], by omega⟩
      · have ho : Odd (3 ^ (c + 1)) := Odd.pow (by decide)
        obtain ⟨q, hq⟩ := ho
        have e : 2 * ((y + 3 ^ (c + 1)) / 2) = y + 3 ^ (c + 1) := by omega
        refine ⟨(y + 3 ^ (c + 1)) / 2, ?_, by omega⟩
        rw [e]; apply h_congr; rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    have := h_double c y' e3
    rw [e2] at this
    rw [this]
    have := mn_le (k := c + 1) (show ¬ 3 ∣ y' by omega)
    linarith

/-! ### (ii) Shifted supermultiplicativity -/

lemma not_three_four_pow {y : ℕ} (hy : ¬ 3 ∣ y) (N : ℕ) : ¬ 3 ∣ 4 ^ N * y := by
  intro d
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp d with d | d
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three d; omega
  · exact hy d

/-- Descent along `y ↦ 4y`: a function bounded below with `¼ D(4y) ≤ D y` on units is `≥ 0`. -/
lemma nonneg_of_quarter {D : ℕ → ℝ} {C : ℝ} (hC0 : 0 < C) (hC : ∀ y, ¬ 3 ∣ y → -C ≤ D y)
    (hD : ∀ y, ¬ 3 ∣ y → 1 / 4 * D (4 * y) ≤ D y) : ∀ y, ¬ 3 ∣ y → 0 ≤ D y := by
  have it : ∀ N y, ¬ 3 ∣ y → (1 / 4 : ℝ) ^ N * D (4 ^ N * y) ≤ D y := by
    intro N
    induction N with
    | zero => intro y _; simp
    | succ N ih =>
      intro y hy
      have h4 : ¬ 3 ∣ 4 * y := by omega
      have := ih (4 * y) h4
      rw [show 4 ^ (N + 1) * y = 4 ^ N * (4 * y) by ring, pow_succ]
      have := hD y hy
      nlinarith [pow_pos (show (0 : ℝ) < 1 / 4 by norm_num) N]
  intro y hy
  by_contra! hneg
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < -D y / C by
    exact div_pos (by linarith) hC0) (show (1 / 4 : ℝ) < 1 by norm_num)
  have a := it N y hy
  have b := hC _ (not_three_four_pow hy N)
  have hp : (0 : ℝ) ≤ (1 / 4) ^ N := by positivity
  rw [lt_div_iff₀ hC0] at hN
  nlinarith

/-- `m_b · g_{a+1} ≤ g_{a+b}` at every natural number (`b ≥ 1`). -/
theorem shifted_pointwise {b : ℕ} (hb : 1 ≤ b) : ∀ a y : ℕ, mn b * h (a + 1) y ≤ h (a + b) y := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  intro a
  induction a with
  | zero =>
    intro y
    by_cases hy : 3 ∣ y
    · rw [h_three 0 y hy, mul_zero]; exact h_nonneg _ _
    · rw [zero_add, zero_add]; exact ge_mn_h_one hb hy
  | succ a ih =>
    intro y
    by_cases hy : 3 ∣ y
    · rw [h_three (a + 1) y hy, mul_zero]; exact h_nonneg _ _
    set D : ℕ → ℝ := fun z => h (a + c + 1 + 1) z - mn (c + 1) * h (a + 1 + 1) z with hDdef
    have hC0 : 0 < mn (c + 1) * 3 ^ (a + 1 + 1) + 1 := by
      have := mn_nonneg (c + 1); positivity
    have key := nonneg_of_quarter (D := D) hC0
      (fun z _ => by
        simp only [hDdef]
        have := h_nonneg (a + c + 1 + 1) z
        have := h_le (a + 1 + 1) z
        have := mn_nonneg (c + 1)
        nlinarith)
      (fun z hz => by
        simp only [hDdef]
        rw [one_step (a + c + 1) z hz, one_step (a + 1) z hz]
        have i1 := ih (x0 z)
        rw [← add_assoc] at i1
        have := mul_nonneg (wt_nonneg z) (sub_nonneg.mpr i1)
        nlinarith) y hy
    simp only [hDdef] at key
    rw [show a + 1 + (c + 1) = a + c + 1 + 1 by ring]
    linarith

/-- **(ii)** Shifted supermultiplicativity `m_b · m_{a+1} ≤ m_{a+b}` (`b ≥ 1`). -/
theorem mn_shifted (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : mn b * mn (a + 1) ≤ mn (a + b) :=
  le_mn fun y hy =>
    (mul_le_mul_of_nonneg_left (mn_le hy) (mn_nonneg b)).trans (shifted_pointwise hb a y)

/-- `m_{k+1} > 0`: indeed `m_{k+2} ≥ (3/16) m_{k+1}` and `m_1 = 1`. -/
theorem mn_pos (k : ℕ) : 0 < mn (k + 1) := by
  induction k with
  | zero =>
    refine lt_of_lt_of_le one_pos (le_mn fun y hy => ?_)
    rw [h_one_val hy]; split_ifs <;> norm_num
  | succ k ih =>
    refine lt_of_lt_of_le (mul_pos (show (0 : ℝ) < 3 / 16 by norm_num) ih) (le_mn fun y hy => ?_)
    have h4 : ¬ 3 ∣ 4 * y := by omega
    have s1 := one_step (k + 1) y hy
    have s2 := one_step (k + 1) (4 * y) h4
    rw [wt_four, x0_four hy] at s2
    have w1 : 3 / 4 ≤ wt y := by unfold wt; split_ifs <;> norm_num
    have n1 := h_nonneg (k + 1) (x0 y)
    have n2 := h_nonneg (k + 1) (4 * x0 y + 1)
    have n3 := h_nonneg (k + 1 + 1) (4 * (4 * y))
    have n4 := mn_nonneg (k + 1)
    by_cases hx : 3 ∣ x0 y
    · have m2 := mn_le (k := k + 1) (show ¬ 3 ∣ 4 * x0 y + 1 by omega)
      nlinarith
    · have m1 := mn_le (k := k + 1) hx
      nlinarith

/-! ### (iii) Fekete -/

/-- `v n = −log m_{n+1}`. -/
noncomputable def v (n : ℕ) : ℝ := -Real.log (mn (n + 1))

theorem v_subadditive : Subadditive v := fun a b => by
  unfold v
  have hs := mn_shifted a (b := b + 1) (by omega)
  rw [show a + (b + 1) = a + b + 1 by ring] at hs
  have pa := mn_pos a
  have pb := mn_pos b
  have := Real.log_le_log (by positivity) hs
  rw [Real.log_mul pb.ne' pa.ne'] at this
  linarith

theorem v_bdd : BddBelow (Set.range fun n => v n / n) := by
  refine ⟨-2 * Real.log 3, ?_⟩
  rintro _ ⟨n, rfl⟩
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : Real.log (mn (n + 1)) ≤ (n + 1 : ℕ) * Real.log 3 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (mn_pos n) (by exact_mod_cast mn_le_pow (n + 1))
    push_cast at hl
    rw [le_div_iff₀ (by positivity)]
    unfold v
    nlinarith

/-- The growth rate `ρ = lim m_k^{1/k}`. -/
noncomputable def rho : ℝ := Real.exp (-v_subadditive.lim)

lemma rho_pos : 0 < rho := Real.exp_pos _

lemma rate_eq (n : ℕ) : mn (n + 1) ^ ((n : ℝ)⁻¹) = Real.exp (-(v n / n)) := by
  rw [Real.rpow_def_of_pos (mn_pos n)]; unfold v; congr 1; ring

/-- **(iii)** Fekete: `m_{n+1}^{1/n} → ρ`. -/
theorem rate_tendsto : Tendsto (fun n : ℕ => mn (n + 1) ^ ((n : ℝ)⁻¹)) atTop (𝓝 rho) := by
  simp only [rate_eq]
  exact (Real.continuous_exp.tendsto _).comp (v_subadditive.tendsto_lim v_bdd).neg

theorem rate_le {n : ℕ} (hn : n ≠ 0) : mn (n + 1) ^ ((n : ℝ)⁻¹) ≤ rho := by
  rw [rate_eq]; unfold rho
  exact Real.exp_le_exp.mpr (neg_le_neg (v_subadditive.lim_le_div v_bdd hn))

lemma rate_bdd : BddAbove (Set.range fun n : ℕ => mn (n + 1 + 1) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) :=
  ⟨rho, by rintro _ ⟨n, rfl⟩; exact rate_le (by omega)⟩

/-- **(iii)** `ρ = sup_{n ≥ 1} m_{n+1}^{1/n}`. -/
theorem rho_eq_iSup : rho = ⨆ n : ℕ, mn (n + 1 + 1) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  apply le_antisymm
  · refine le_of_tendsto rate_tendsto ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact le_ciSup rate_bdd j
  · exact ciSup_le fun n => rate_le (by omega)

/-- **(iii)** `m_k^{1/k} → ρ`. -/
theorem root_tendsto : Tendsto (fun k : ℕ => mn k ^ ((k : ℝ)⁻¹)) atTop (𝓝 rho) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have A : Tendsto (fun n : ℕ => -(v n / n) * ((n : ℝ) / (n + 1))) atTop
      (𝓝 (-v_subadditive.lim * 1)) :=
    (v_subadditive.tendsto_lim v_bdd).neg.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at A
  refine ((Real.continuous_exp.tendsto _).comp A).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [Real.rpow_def_of_pos (mn_pos n)]; unfold v
  congr 1
  field_simp

/-! ### `ρ ≤ 1`, from the unit mean `3/2` -/

lemma block_sum (k n : ℕ) : 2 * n * mn k ≤ ∑ a ∈ range (3 * n), h k a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ]
    have a1 := mn_le (k := k) (show ¬ 3 ∣ 3 * n + 1 by omega)
    have a2 := mn_le (k := k) (show ¬ 3 ∣ 3 * n + 1 + 1 by omega)
    have a0 := h_nonneg k (3 * n)
    push_cast
    linarith

/-- `m_k ≤ 3/2` (`k ≥ 1`): the mean of `g_k` over the units is `3/2`. -/
theorem mn_le_three_halves {k : ℕ} (hk : 1 ≤ k) : mn k ≤ 3 / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have s := h_sum (j + 1)
  rw [pow_succ, mul_comm] at s
  have b := block_sum (j + 1) (3 ^ j)
  rw [s] at b
  push_cast at b
  rw [pow_succ] at b
  have : (0 : ℝ) < 3 ^ j := by positivity
  nlinarith

/-- `ρ ≤ 1`. -/
theorem rho_le_one : rho ≤ 1 := by
  have T : Tendsto (fun n : ℕ => (3 / 2 : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have := ((Real.continuous_const_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rwa [Real.rpow_zero] at this
  exact le_of_tendsto_of_tendsto' rate_tendsto T fun n =>
    Real.rpow_le_rpow (mn_nonneg _) (mn_le_three_halves (by omega)) (by positivity)

/-! ### Certified rates are below `ρ` -/

lemma mn_le_rho_pow {n : ℕ} (hn : n ≠ 0) : mn (n + 1) ≤ rho ^ n := by
  have := pow_le_pow_left₀ (Real.rpow_nonneg (mn_nonneg _) _) (rate_le hn) n
  rwa [Real.rpow_inv_natCast_pow (mn_nonneg _) hn] at this

/-- A geometric floor `c λ^{k−m−1} ≤ m_k` (`k ≥ m+1`, `c > 0`) forces `λ ≤ ρ`. -/
theorem le_rho_of_floor {m : ℕ} {c lam : ℝ} (hc : 0 < c)
    (H : ∀ k, m + 1 ≤ k → c * lam ^ (k - m - 1) ≤ mn k) : lam ≤ rho := by
  by_contra! hlt
  have hr := rho_pos
  set q := lam / rho with hq
  have q1 : 1 < q := by rw [hq, one_lt_div hr]; exact hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (rho ^ m / c) q1
  have hj' : rho ^ m / c < q ^ (j + 1) :=
    hj.trans_le (pow_le_pow_right₀ q1.le (Nat.le_succ j))
  have f := H (j + 1 + m + 1) (by omega)
  rw [show j + 1 + m + 1 - m - 1 = j + 1 by omega] at f
  have g := mn_le_rho_pow (n := j + 1 + m) (by omega)
  have lamq : lam = q * rho := by rw [hq]; field_simp
  rw [lamq, mul_pow] at f
  rw [pow_add] at g
  rw [div_lt_iff₀ hc] at hj'
  have hp : 0 < rho ^ (j + 1) := pow_pos hr _
  have : c * q ^ (j + 1) ≤ rho ^ m := by
    have k := f.trans g
    refine le_of_mul_le_mul_right ?_ hp
    calc c * q ^ (j + 1) * rho ^ (j + 1) = c * (q ^ (j + 1) * rho ^ (j + 1)) := by ring
      _ ≤ rho ^ (j + 1) * rho ^ m := k
      _ = rho ^ m * rho ^ (j + 1) := by ring
  linarith

/-- **Tie-in**: every certificate of `SyracFloorInduction.floor_min` with `A₀ μ > 0` has `λ ≤ ρ`. -/
theorem lam_le_rho {m : ℕ} (hm : 1 ≤ m) {ψ : ZMod (3 ^ m) → ℝ} {A₀ lam μ : ℝ}
    (hψ : ∀ c, 0 ≤ ψ c) (hψ0 : ∀ z : ℕ, 3 ∣ z → ψ z = 0) (hA : 0 < A₀) (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam)
    (hμ : ∀ y : ℕ, ¬ 3 ∣ y → μ ≤ ψ (y : ZMod (3 ^ m)))
    (hbase : ∀ y : ℕ, ¬ 3 ∣ y → A₀ * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1) y)
    (hL : ∀ c : ℕ, c < 3 ^ m → ¬ 3 ∣ c → lam * ψ (c : ZMod (3 ^ m)) ≤ Lmin m ψ c) :
    lam ≤ rho :=
  le_rho_of_floor (mul_pos hA hμ0) fun k hk =>
    le_mn (floor_min hm hψ hψ0 hA.le hlam hμ hbase hL k hk)

end CollatzConjecture.Ceiling.SyracFloorRate

#print axioms CollatzConjecture.Ceiling.SyracFloorRate.mn_shifted
#print axioms CollatzConjecture.Ceiling.SyracFloorRate.rho_eq_iSup
#print axioms CollatzConjecture.Ceiling.SyracFloorRate.root_tendsto
#print axioms CollatzConjecture.Ceiling.SyracFloorRate.lam_le_rho
#print axioms CollatzConjecture.Ceiling.SyracFloorRate.mn_eq_inf'
#print axioms CollatzConjecture.Ceiling.SyracFloorRate.rho_le_one
