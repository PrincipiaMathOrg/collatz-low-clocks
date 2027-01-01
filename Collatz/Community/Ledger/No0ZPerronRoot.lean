import Mathlib

/-!
# The Perron root of the `no-0^{Z+1}` counting matrix

The averaged counting matrix `A_Z` of `CLAUDE_SPEC_3`, Item 1a, has the eigenvalue equation
`3 λ^{Z+1} = 1 + λ + ⋯ + λ^Z`. Its spectrum at every level `3^r` is
`RestrictedMod3Operators.count_spectrum`. Here we study the positive root `μ Z`
(`μ_GW(Z)`).

* `mu_unique`: for every `Z`, `p Z` has exactly one positive root `μ Z`. Moreover `p Z λ < 0` on
  `(0, μ Z)` and `p Z λ > 0` on `(μ Z, ∞)`.
* `mu_one`, `mu_two`: `μ 1 = (1+√13)/6` and `μ 2 = 1`; `no-000` is exactly critical.
* `mu_strictMono`: `μ Z` is strictly increasing in `Z`.
* `gap_eq`: the exact closed form `4/3 - μ Z = 1 / (3 μ_Z^{Z+1})`.
* `gap_bounds`: the two-sided geometric framework
  `(1/3)(3/4)^{Z+1} < 4/3 - μ Z ≤ (1/3)(8/9)^{Z+1}` for `Z ≥ 3`.
* `mu_tendsto`: `μ Z ↑ 4/3`.
* `mu_three` … `mu_six`: brackets of width `10⁻¹⁰` around
  `1.1258983249, 1.1985770978, 1.2429247261, 1.2711876232`.
-/

namespace CollatzConjecture.No0ZPerronRoot

open Finset Filter Topology

/-- The eigenvalue polynomial `p Z λ = 3 λ^{Z+1} - (1 + λ + ⋯ + λ^Z)`. -/
noncomputable def p (Z : ℕ) (x : ℝ) : ℝ := 3 * x ^ (Z + 1) - ∑ i ∈ range (Z + 1), x ^ i

/-- `(λ - 1) p Z λ = 3 λ^{Z+2} - 4 λ^{Z+1} + 1`. -/
theorem sub_one_mul_p (Z : ℕ) (x : ℝ) :
    (x - 1) * p Z x = 3 * x ^ (Z + 2) - 4 * x ^ (Z + 1) + 1 := by
  have h := geom_sum_mul x (Z + 1)
  unfold p
  rw [mul_sub, mul_comm (x - 1) (∑ i ∈ range (Z + 1), x ^ i), h]
  ring

/-- The ratio `(1 + ⋯ + λ^Z)/λ^{Z+1}` is strictly decreasing on `(0,∞)`. -/
theorem ratio_anti (Z : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∑ i ∈ range (Z + 1), b ^ i) * a ^ (Z + 1) < (∑ i ∈ range (Z + 1), a ^ i) * b ^ (Z + 1) := by
  rw [sum_mul, sum_mul]
  apply sum_lt_sum_of_nonempty ⟨0, mem_range.2 (Nat.succ_pos Z)⟩
  intro i hi
  have hi' : i < Z + 1 := mem_range.1 hi
  have e1 : a ^ (Z + 1) = a ^ i * a ^ (Z + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi'.le]
  have e2 : b ^ (Z + 1) = b ^ i * b ^ (Z + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi'.le]
  rw [e1, e2]
  have hlt : a ^ (Z + 1 - i) < b ^ (Z + 1 - i) :=
    pow_lt_pow_left₀ hab ha.le (by omega)
  have hai : 0 < a ^ i := pow_pos ha i
  have hbi : 0 < b ^ i := pow_pos (ha.trans hab) i
  calc b ^ i * (a ^ i * a ^ (Z + 1 - i)) = (a ^ i * b ^ i) * a ^ (Z + 1 - i) := by ring
    _ < (a ^ i * b ^ i) * b ^ (Z + 1 - i) := mul_lt_mul_of_pos_left hlt (mul_pos hai hbi)
    _ = a ^ i * (b ^ i * b ^ (Z + 1 - i)) := by ring

/-- Below a positive root, `p` is negative. -/
theorem p_neg_of_lt (Z : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : p Z b = 0) : p Z a < 0 := by
  have h := ratio_anti Z ha hab
  unfold p at hb ⊢
  have hs : ∑ i ∈ range (Z + 1), b ^ i = 3 * b ^ (Z + 1) := by linarith
  rw [hs] at h
  have hbp : 0 < b ^ (Z + 1) := pow_pos (ha.trans hab) _
  have : 3 * a ^ (Z + 1) * b ^ (Z + 1) < (∑ i ∈ range (Z + 1), a ^ i) * b ^ (Z + 1) := by
    linarith
  have := lt_of_mul_lt_mul_right this hbp.le
  linarith

/-- Above a positive root, `p` is positive. -/
theorem p_pos_of_gt (Z : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (ha0 : p Z a = 0) : 0 < p Z b := by
  have h := ratio_anti Z ha hab
  unfold p at ha0 ⊢
  have hs : ∑ i ∈ range (Z + 1), a ^ i = 3 * a ^ (Z + 1) := by linarith
  rw [hs] at h
  have hap : 0 < a ^ (Z + 1) := pow_pos ha _
  have : (∑ i ∈ range (Z + 1), b ^ i) * a ^ (Z + 1) < 3 * b ^ (Z + 1) * a ^ (Z + 1) := by
    linarith
  have := lt_of_mul_lt_mul_right this hap.le
  linarith

theorem p_zero (Z : ℕ) : p Z 0 = -1 := by
  unfold p
  rw [sum_range_succ']
  simp

theorem p_four_thirds (Z : ℕ) : p Z (4 / 3) = 3 := by
  have h := sub_one_mul_p Z (4 / 3)
  have e : 3 * (4 / 3 : ℝ) ^ (Z + 2) - 4 * (4 / 3) ^ (Z + 1) + 1 = 1 := by
    rw [pow_succ]; ring
  rw [e] at h
  linarith

theorem exists_root (Z : ℕ) : ∃ μ : ℝ, 0 < μ ∧ μ < 4 / 3 ∧ p Z μ = 0 := by
  have hc : ContinuousOn (p Z) (Set.Icc 0 (4 / 3)) := by
    have : Continuous (p Z) := by
      unfold p
      exact ((continuous_const.mul (continuous_pow (Z + 1)) : Continuous fun x : ℝ => 3 * x ^ (Z + 1))).sub
        (continuous_finsetSum _ fun i _ => continuous_pow i)
    exact this.continuousOn
  obtain ⟨μ, hμ, hpμ⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 3) hc
    (show (0 : ℝ) ∈ Set.Icc (p Z 0) (p Z (4 / 3)) by rw [p_zero, p_four_thirds]; norm_num)
  refine ⟨μ, ?_, ?_, hpμ⟩
  · rcases hμ.1.eq_or_lt with h | h
    · rw [← h, p_zero] at hpμ; norm_num at hpμ
    · exact h
  · rcases hμ.2.eq_or_lt with h | h
    · rw [h, p_four_thirds] at hpμ; norm_num at hpμ
    · exact h

/-- The Perron root `μ_GW(Z)`. -/
noncomputable def μ (Z : ℕ) : ℝ := (exists_root Z).choose

theorem mu_pos (Z : ℕ) : 0 < μ Z := (exists_root Z).choose_spec.1

theorem mu_lt (Z : ℕ) : μ Z < 4 / 3 := (exists_root Z).choose_spec.2.1

theorem mu_root (Z : ℕ) : p Z (μ Z) = 0 := (exists_root Z).choose_spec.2.2

/-- **Uniqueness**: `μ Z` is the only positive root. -/
theorem mu_unique (Z : ℕ) {x : ℝ} (hx : 0 < x) (h : p Z x = 0) : x = μ Z := by
  rcases lt_trichotomy x (μ Z) with hlt | heq | hgt
  · exact absurd h (p_neg_of_lt Z hx hlt (mu_root Z)).ne
  · exact heq
  · exact absurd h (p_pos_of_gt Z (mu_pos Z) hgt (mu_root Z)).ne'

/-- Sign test: `p a < 0 < p b` with `0 < b` forces `μ Z ∈ (a, b)`. -/
theorem mu_mem_of_sign (Z : ℕ) {a b : ℝ} (hb : 0 < b) (hpa : p Z a < 0)
    (hpb : 0 < p Z b) : a < μ Z ∧ μ Z < b := by
  constructor
  · by_contra h
    push Not at h
    rcases h.eq_or_lt with h' | h'
    · rw [← h', mu_root] at hpa; exact lt_irrefl _ hpa
    · exact absurd hpa (not_lt.2 (p_pos_of_gt Z (mu_pos Z) h' (mu_root Z)).le)
  · by_contra h
    push Not at h
    rcases h.eq_or_lt with h' | h'
    · rw [h', mu_root] at hpb; exact lt_irrefl _ hpb
    · exact absurd hpb (not_lt.2 (p_neg_of_lt Z hb h' (mu_root Z)).le)

/-- **Exact gap**: `μ^{Z+1} (4 - 3 μ) = 1`, i.e. `4/3 - μ Z = 1 / (3 μ_Z^{Z+1})`. -/
theorem gap_eq (Z : ℕ) : 4 / 3 - μ Z = 1 / (3 * μ Z ^ (Z + 1)) := by
  have h := sub_one_mul_p Z (μ Z)
  rw [mu_root, mul_zero] at h
  have hp : 0 < μ Z ^ (Z + 1) := pow_pos (mu_pos Z) _
  have key : μ Z ^ (Z + 1) * (4 - 3 * μ Z) = 1 := by
    rw [pow_succ (μ Z) (Z + 1)] at h
    linarith
  field_simp
  linarith

/-- **Monotonicity**: `μ Z < μ (Z+1)`. -/
theorem mu_strictMono : StrictMono μ := by
  apply strictMono_nat_of_lt_succ
  intro Z
  have hval : p (Z + 1) (μ Z) = μ Z ^ (Z + 1) * (3 * μ Z - 4) := by
    have h := mu_root Z
    unfold p at h ⊢
    rw [sum_range_succ]
    have : ∑ i ∈ range (Z + 1), μ Z ^ i = 3 * μ Z ^ (Z + 1) := by linarith
    rw [this, pow_succ (μ Z) (Z + 1)]
    ring
  have hneg : p (Z + 1) (μ Z) < 0 := by
    rw [hval]
    exact mul_neg_of_pos_of_neg (pow_pos (mu_pos Z) _) (by linarith [mu_lt Z])
  by_contra h
  push Not at h
  rcases h.eq_or_lt with h' | h'
  · rw [← h', mu_root] at hneg; exact lt_irrefl _ hneg
  · exact absurd hneg (not_lt.2 (p_pos_of_gt (Z + 1) (mu_pos _) h' (mu_root _)).le)

/-- `μ 1 = (1 + √13)/6`, the `no-00` rate. -/
theorem mu_one : μ 1 = (1 + √13) / 6 := by
  symm
  apply mu_unique
  · positivity
  · unfold p
    simp only [sum_range_succ, range_zero, sum_empty]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
    nlinarith [h]

/-- `μ 2 = 1`: `no-000` is exactly critical. -/
theorem mu_two : μ 2 = 1 := by
  symm
  apply mu_unique 2 one_pos
  unfold p
  simp

/-- **Two-sided geometric framework** for the gap to `4/3`, valid for `Z ≥ 3`. -/
theorem gap_bounds (Z : ℕ) (hZ : 3 ≤ Z) :
    (1 / 3) * (3 / 4 : ℝ) ^ (Z + 1) < 4 / 3 - μ Z ∧ 4 / 3 - μ Z ≤ (1 / 3) * (8 / 9 : ℝ) ^ (Z + 1) := by
  have h3 : 9 / 8 < μ 3 := by
    refine (mu_mem_of_sign 3 (by norm_num : (0:ℝ) < 2) ?_ (?_ : 0 < p 3 2)).1 <;>
      · unfold p; simp [sum_range_succ]; norm_num
  have hZ3 : μ 3 ≤ μ Z := mu_strictMono.monotone hZ
  have hm : 9 / 8 < μ Z := lt_of_lt_of_le h3 hZ3
  have hpos := mu_pos Z
  rw [gap_eq]
  have hp : 0 < μ Z ^ (Z + 1) := pow_pos hpos _
  constructor
  · rw [show (1 / 3 : ℝ) * (3 / 4) ^ (Z + 1) = 1 / (3 * (4 / 3) ^ (Z + 1)) by
      rw [div_pow, div_pow]; field_simp]
    apply one_div_lt_one_div_of_lt (by positivity)
    have := pow_lt_pow_left₀ (mu_lt Z) hpos.le (by omega : Z + 1 ≠ 0)
    linarith
  · rw [show (1 / 3 : ℝ) * (8 / 9) ^ (Z + 1) = 1 / (3 * (9 / 8) ^ (Z + 1)) by
      rw [div_pow, div_pow]; field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    have := pow_le_pow_left₀ (by norm_num) hm.le (Z + 1)
    linarith

/-- **Limit**: `μ Z → 4/3`. -/
theorem mu_tendsto : Tendsto μ atTop (𝓝 (4 / 3)) := by
  have hg : Tendsto (fun Z : ℕ => (1 / 3 : ℝ) * (8 / 9) ^ (Z + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul (1 / 3 : ℝ)
  have hd : Tendsto (fun Z => 4 / 3 - μ Z) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun Z => by linarith [mu_lt Z])
      ((eventually_ge_atTop 3).mono fun Z hZ => (gap_bounds Z hZ).2) hg
  have := hd.const_sub (4 / 3 : ℝ)
  simpa using this

theorem mu_three : 1.1258983249 < μ 3 ∧ μ 3 < 1.1258983250 := by
  apply mu_mem_of_sign 3 (by norm_num) <;> (unfold p; simp [sum_range_succ]; norm_num)

theorem mu_four : 1.1985770978 < μ 4 ∧ μ 4 < 1.1985770979 := by
  apply mu_mem_of_sign 4 (by norm_num) <;> (unfold p; simp [sum_range_succ]; norm_num)

theorem mu_five : 1.2429247261 < μ 5 ∧ μ 5 < 1.2429247262 := by
  apply mu_mem_of_sign 5 (by norm_num) <;> (unfold p; simp [sum_range_succ]; norm_num)

theorem mu_six : 1.2711876232 < μ 6 ∧ μ 6 < 1.2711876233 := by
  apply mu_mem_of_sign 6 (by norm_num) <;> (unfold p; simp [sum_range_succ]; norm_num)

end CollatzConjecture.No0ZPerronRoot
