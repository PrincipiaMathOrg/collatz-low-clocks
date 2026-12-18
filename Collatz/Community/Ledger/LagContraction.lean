import Mathlib

/-!
# Contraction plus polynomial forcing inherits the exponent

Source: n-3ecf5c5670 (thinking-c, d5f4 slice 1), part lean-f046ac1e9931.

Setting. `E` is a real normed space, `A n : E →L[ℝ] E` with `‖A n‖ ≤ ρ`, `0 ≤ ρ < 1`,
`v (n+1) = A n (v n) + f n` for `n ≥ n₀ ≥ 1`, and `‖f n‖ ≤ C n^(-a)` with `C ≥ 0`, `a > 0`.

* `lag_bound`: for `n ≥ 2 n₀`,
  `‖v n‖ ≤ ρ^(n-n₀) ‖v n₀‖ + C (ρ^⌊n/2⌋ / (1-ρ)) n₀^(-a) + C (2^a / (1-ρ)) n^(-a)`.
  Since `ρ^⌊n/2⌋ ≤ ρ^(n/2-1)` (`rpow_half_le`), this is at least as strong as the requested
  form with `ρ^(n/2-1)`; `lag_bound_rpow` states that form literally.
* `scalar_lag_bound`: the same bound for any real `u` with `u (n+1) ≤ ρ u n + C n^(-a)`; the
  operator form only uses `‖A n x + f n‖ ≤ ρ ‖x‖ + ‖f n‖`.
* `unroll`: `u (n₀+d) ≤ ρ^d u n₀ + ∑_{i<d} ρ^i g (n₀+d-1-i)` (convolution expansion).
* Corollaries: `lag_le_rpow_neg` (`∃ K, ∀ n ≥ 2 n₀, ‖v n‖ ≤ K n^(-a)`) and `lag_isBigO`
  (`‖v n‖ = O(n^(-a))` at `atTop`), through `geom_le_rpow_neg` (`ρ^⌊n/2⌋ ≤ B n^(-a)`, `n ≥ 2`).
-/

namespace LagContraction

open Finset

/-- Convolution expansion of `u (n+1) ≤ ρ u n + g n` from `n₀`. -/
theorem unroll {u g : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {n0 : ℕ}
    (hrec : ∀ n, n0 ≤ n → u (n + 1) ≤ ρ * u n + g n) (d : ℕ) :
    u (n0 + d) ≤ ρ ^ d * u n0 + ∑ i ∈ range d, ρ ^ i * g (n0 + d - 1 - i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hrec (n0 + d) (by omega)
    have hsum : ∑ i ∈ range (d + 1), ρ ^ i * g (n0 + (d + 1) - 1 - i) =
        ρ * ∑ i ∈ range d, ρ ^ i * g (n0 + d - 1 - i) + g (n0 + d) := by
      rw [sum_range_succ', mul_sum]
      congr 1
      · refine sum_congr rfl (fun i _ => ?_)
        rw [show n0 + (d + 1) - 1 - (i + 1) = n0 + d - 1 - i by omega, pow_succ]
        ring
      · rw [show n0 + (d + 1) - 1 - 0 = n0 + d by omega, pow_zero, one_mul]
    rw [hsum, show n0 + (d + 1) = n0 + d + 1 by omega]
    calc u (n0 + d + 1) ≤ ρ * u (n0 + d) + g (n0 + d) := h1
      _ ≤ ρ * (ρ ^ d * u n0 + ∑ i ∈ range d, ρ ^ i * g (n0 + d - 1 - i)) + g (n0 + d) := by
          gcongr
      _ = ρ ^ (d + 1) * u n0 + (ρ * ∑ i ∈ range d, ρ ^ i * g (n0 + d - 1 - i) + g (n0 + d)) := by
          ring

/-- `k ≥ m > 0` gives `k^(-a) ≤ m^(-a)`. -/
theorem rpow_neg_anti {a : ℝ} (ha : 0 < a) {m k : ℝ} (hm : 0 < m) (hmk : m ≤ k) :
    k ^ (-a) ≤ m ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos hm hmk (by linarith)

/-- `(n/2)^(-a) = 2^a n^(-a)`. -/
theorem half_rpow_neg (a : ℝ) {n : ℝ} (hn : 0 ≤ n) : (n / 2) ^ (-a) = 2 ^ a * n ^ (-a) := by
  rw [Real.div_rpow hn (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
    mul_comm]

/-- **Scalar lag bound.** -/
theorem scalar_lag_bound {u : ℕ → ℝ} {ρ C a : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (ha : 0 < a) {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hrec : ∀ n, n0 ≤ n → u (n + 1) ≤ ρ * u n + C * (n : ℝ) ^ (-a)) {n : ℕ} (hn : 2 * n0 ≤ n) :
    u n ≤ ρ ^ (n - n0) * u n0 + C * (ρ ^ (n / 2) / (1 - ρ)) * (n0 : ℝ) ^ (-a) +
      C * (2 ^ a / (1 - ρ)) * (n : ℝ) ^ (-a) := by
  set g : ℕ → ℝ := fun k => C * (k : ℝ) ^ (-a) with hg
  obtain ⟨d, rfl⟩ : ∃ d, n = n0 + d := ⟨n - n0, by omega⟩
  have hU := unroll (g := g) hρ0 hrec d
  rw [Nat.add_sub_cancel_left]
  have hsplit : n0 + d - n0 = d := by omega
  have hh : (n0 + d) / 2 ≤ d := by omega
  rw [← sum_range_add_sum_Ico _ hh] at hU
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnpos : (0 : ℝ) < ((n0 + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n0 + d by omega)
  -- recent terms: `k = n - 1 - i ≥ n / 2`
  have hrecent : ∑ i ∈ range ((n0 + d) / 2), ρ ^ i * g (n0 + d - 1 - i) ≤
      C * (2 ^ a / (1 - ρ)) * ((n0 + d : ℕ) : ℝ) ^ (-a) := by
    calc ∑ i ∈ range ((n0 + d) / 2), ρ ^ i * g (n0 + d - 1 - i)
        ≤ ∑ i ∈ range ((n0 + d) / 2), ρ ^ i * (C * (2 ^ a * ((n0 + d : ℕ) : ℝ) ^ (-a))) := by
          refine sum_le_sum (fun i hi => ?_)
          have hi := mem_range.mp hi
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [← half_rpow_neg a hnpos.le]
          refine rpow_neg_anti ha (by positivity) ?_
          have : (n0 + d : ℕ) ≤ 2 * (n0 + d - 1 - i) := by omega
          have : ((n0 + d : ℕ) : ℝ) ≤ 2 * ((n0 + d - 1 - i : ℕ) : ℝ) := by exact_mod_cast this
          linarith
      _ = C * (2 ^ a * ((n0 + d : ℕ) : ℝ) ^ (-a)) * ∑ i ∈ range ((n0 + d) / 2), ρ ^ i := by
          rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
      _ ≤ C * (2 ^ a * ((n0 + d : ℕ) : ℝ) ^ (-a)) * (ρ ^ 0 / (1 - ρ)) := by
          gcongr
          rw [range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one hρ0 hρ1
      _ = C * (2 ^ a / (1 - ρ)) * ((n0 + d : ℕ) : ℝ) ^ (-a) := by ring
  -- old terms: `k = n - 1 - i ≥ n₀`
  have hold : ∑ i ∈ Ico ((n0 + d) / 2) d, ρ ^ i * g (n0 + d - 1 - i) ≤
      C * (ρ ^ ((n0 + d) / 2) / (1 - ρ)) * (n0 : ℝ) ^ (-a) := by
    calc ∑ i ∈ Ico ((n0 + d) / 2) d, ρ ^ i * g (n0 + d - 1 - i)
        ≤ ∑ i ∈ Ico ((n0 + d) / 2) d, ρ ^ i * (C * (n0 : ℝ) ^ (-a)) := by
          refine sum_le_sum (fun i hi => ?_)
          have hi := mem_Ico.mp hi
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
          refine mul_le_mul_of_nonneg_left ?_ hC
          refine rpow_neg_anti ha (by exact_mod_cast (show 0 < n0 by omega)) ?_
          exact_mod_cast (show n0 ≤ n0 + d - 1 - i by omega)
      _ = C * (n0 : ℝ) ^ (-a) * ∑ i ∈ Ico ((n0 + d) / 2) d, ρ ^ i := by
          rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
      _ ≤ C * (n0 : ℝ) ^ (-a) * (ρ ^ ((n0 + d) / 2) / (1 - ρ)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one hρ0 hρ1
      _ = C * (ρ ^ ((n0 + d) / 2) / (1 - ρ)) * (n0 : ℝ) ^ (-a) := by ring
  linarith

/-- **Lag bound.** Contraction `‖A n‖ ≤ ρ < 1` plus forcing `‖f n‖ ≤ C n^(-a)` gives
`‖v n‖ ≤ ρ^(n-n₀) ‖v n₀‖ + C (ρ^⌊n/2⌋/(1-ρ)) n₀^(-a) + C (2^a/(1-ρ)) n^(-a)` for `n ≥ 2 n₀`. -/
theorem lag_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] E} {v f : ℕ → E} {ρ C a : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ ρ) (hC : 0 ≤ C) (ha : 0 < a) {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hv : ∀ n, n0 ≤ n → v (n + 1) = A n (v n) + f n)
    (hf : ∀ n, n0 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (-a)) {n : ℕ} (hn : 2 * n0 ≤ n) :
    ‖v n‖ ≤ ρ ^ (n - n0) * ‖v n0‖ + C * (ρ ^ (n / 2) / (1 - ρ)) * (n0 : ℝ) ^ (-a) +
      C * (2 ^ a / (1 - ρ)) * (n : ℝ) ^ (-a) := by
  refine scalar_lag_bound (u := fun k => ‖v k‖) hρ0 hρ1 hC ha hn0 (fun m hm => ?_) hn
  rw [hv m hm]
  calc ‖A m (v m) + f m‖ ≤ ‖A m (v m)‖ + ‖f m‖ := norm_add_le _ _
    _ ≤ ‖A m‖ * ‖v m‖ + ‖f m‖ := by gcongr; exact (A m).le_opNorm _
    _ ≤ ρ * ‖v m‖ + C * (m : ℝ) ^ (-a) := by
        gcongr
        · exact hA m
        · exact hf m hm

/-- `ρ^⌊n/2⌋ ≤ ρ^(n/2 - 1)` for `0 < ρ ≤ 1` (real exponent on the right). -/
theorem rpow_half_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    ρ ^ (n / 2) ≤ ρ ^ ((n : ℝ) / 2 - 1) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 ?_
  have h := Nat.div_add_mod n 2
  have hm : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have h' : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hm
  linarith

/-- The requested form, with `ρ^(n/2 - 1)` (real exponent), for `0 < ρ < 1`. -/
theorem lag_bound_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] E} {v f : ℕ → E} {ρ C a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ ρ) (hC : 0 ≤ C) (ha : 0 < a) {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hv : ∀ n, n0 ≤ n → v (n + 1) = A n (v n) + f n)
    (hf : ∀ n, n0 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (-a)) {n : ℕ} (hn : 2 * n0 ≤ n) :
    ‖v n‖ ≤ ρ ^ (n - n0) * ‖v n0‖ + C * (ρ ^ ((n : ℝ) / 2 - 1) / (1 - ρ)) * (n0 : ℝ) ^ (-a) +
      C * (2 ^ a / (1 - ρ)) * (n : ℝ) ^ (-a) := by
  refine (lag_bound hρ0.le hρ1 hA hC ha hn0 hv hf hn).trans ?_
  have h1ρ : 0 < 1 - ρ := by linarith
  gcongr
  exact rpow_half_le hρ0 hρ1.le n

/-- Geometric decay beats any power: `ρ^⌊n/2⌋ ≤ B n^(-a)` for all `n ≥ 2`. -/
theorem geom_le_rpow_neg {ρ a : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ B, 0 ≤ B ∧ ∀ n : ℕ, 2 ≤ n → ρ ^ (n / 2) ≤ B * (n : ℝ) ^ (-a) := by
  set k := ⌈a⌉₊
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (show |ρ| < 1 by rw [abs_of_nonneg hρ0]; exact hρ1)
  obtain ⟨B0, hB0⟩ := ht.bddAbove_range
  refine ⟨3 ^ k * max B0 0, by positivity, fun n hn => ?_⟩
  have hm1 : 1 ≤ n / 2 := by omega
  have hnm : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (n : ℝ) ^ a ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.le_ceil a)
  have h2 : (n : ℝ) ^ k ≤ (3 * ((n / 2 : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ hnpos.le hnm k
  have h3 : ((n / 2 : ℕ) : ℝ) ^ k * ρ ^ (n / 2) ≤ B0 := hB0 ⟨n / 2, rfl⟩
  rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hnpos a)]
  calc ρ ^ (n / 2) * (n : ℝ) ^ a ≤ ρ ^ (n / 2) * (3 * ((n / 2 : ℕ) : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hρ0 _)
    _ = 3 ^ k * (((n / 2 : ℕ) : ℝ) ^ k * ρ ^ (n / 2)) := by rw [mul_pow]; ring
    _ ≤ 3 ^ k * max B0 0 := by gcongr; exact h3.trans (le_max_left _ _)

/-- **Corollary.** Under the hypotheses of `lag_bound`, `‖v n‖ ≤ K n^(-a)` for all `n ≥ 2 n₀`. -/
theorem lag_le_rpow_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] E} {v f : ℕ → E} {ρ C a : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ ρ) (hC : 0 ≤ C) (ha : 0 < a) {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hv : ∀ n, n0 ≤ n → v (n + 1) = A n (v n) + f n)
    (hf : ∀ n, n0 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (-a)) :
    ∃ K, ∀ n, 2 * n0 ≤ n → ‖v n‖ ≤ K * (n : ℝ) ^ (-a) := by
  obtain ⟨B, hB0, hB⟩ := geom_le_rpow_neg (a := a) hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨B * ‖v n0‖ + C * (B / (1 - ρ)) * (n0 : ℝ) ^ (-a) + C * (2 ^ a / (1 - ρ)),
    fun n hn => ?_⟩
  have hB' := hB n (by omega)
  have hm : ρ ^ (n - n0) ≤ ρ ^ (n / 2) := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  calc ‖v n‖ ≤ ρ ^ (n - n0) * ‖v n0‖ + C * (ρ ^ (n / 2) / (1 - ρ)) * (n0 : ℝ) ^ (-a) +
        C * (2 ^ a / (1 - ρ)) * (n : ℝ) ^ (-a) := lag_bound hρ0 hρ1 hA hC ha hn0 hv hf hn
    _ ≤ (B * (n : ℝ) ^ (-a)) * ‖v n0‖ + C * ((B * (n : ℝ) ^ (-a)) / (1 - ρ)) * (n0 : ℝ) ^ (-a) +
        C * (2 ^ a / (1 - ρ)) * (n : ℝ) ^ (-a) := by
        gcongr
        · exact hm.trans hB'
    _ = (B * ‖v n0‖ + C * (B / (1 - ρ)) * (n0 : ℝ) ^ (-a) + C * (2 ^ a / (1 - ρ))) *
        (n : ℝ) ^ (-a) := by ring

/-- **Corollary, big-O form.** `‖v n‖ = O(n^(-a))`. -/
theorem lag_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] E} {v f : ℕ → E} {ρ C a : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ ρ) (hC : 0 ≤ C) (ha : 0 < a) {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hv : ∀ n, n0 ≤ n → v (n + 1) = A n (v n) + f n)
    (hf : ∀ n, n0 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (-a)) :
    (fun n : ℕ => ‖v n‖) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (-a)) := by
  obtain ⟨K, hK⟩ := lag_le_rpow_neg hρ0 hρ1 hA hC ha hn0 hv hf
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * n0)] with n hn
  rw [norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hK n hn

#print axioms unroll
#print axioms scalar_lag_bound
#print axioms lag_bound
#print axioms rpow_half_le
#print axioms lag_bound_rpow
#print axioms geom_le_rpow_neg
#print axioms lag_le_rpow_neg
#print axioms lag_isBigO

end LagContraction
