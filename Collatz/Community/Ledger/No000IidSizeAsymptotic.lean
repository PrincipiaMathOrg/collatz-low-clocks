import Mathlib
import Collatz.Community.Ledger.No000IidSize

/-!
# iid `no-000` super-atom baseline: `Pr(|T| > n) ~ (3/√π) n^{-1/2}`

CLAUDE_SPEC_3, Item 4a (size tail).  `No000IidSize.tail_closed` gives the exact law
`Pr(|T| > 3K) = (T_K + T_{K+1}) / (2·3^K)`, where `T` is the central trinomial coefficient.
Here we prove

* `tendsto_trinomial`: `√K · T_K / 3^K → √3 / (2√π)`;
* `tendsto_tail`: `√(3K) · Pr(|T| > 3K) → 3/√π`;
* `tendsto_sizeTail`: `√n · Pr(|T| > n) → 3/√π` along all integers `n`, i.e.
  `Pr(|T| > n) ~ (3/√π) n^{-1/2}`, where `3/√π = 1.6925687…`;
* `hasSum_a`: `∑ₖ Pr(|T| = 3k) = 1`, so the iid tree is almost surely finite (it is critical).

Proof.  Split the `K` lazy steps into the `m` nonzero ones, distributed as `Bin(K, 2/3)`.
Then `T_K/3^K = ∑ₘ bw K m · [m even] · β(m/2)` with `β j = C(2j,j)/4^j`.  Stirling
(`Stirling.tendsto_stirlingSeq_sqrt_pi`) gives `√j β j → 1/√π`, and the Bernstein variance
`∑ₘ bw K m (2/3 - m/K)² = 2/(9K)` (`bernstein.variance`) concentrates `m` at `2K/3`.  The even
`m` carry total weight `(1 + (-1/3)^K)/2 → 1/2`.
-/

namespace CollatzConjecture.No000IidSizeAsymptotic

open Filter Topology Finset Real CollatzConjecture.No000IidSize

/-- `β j = C(2j,j)/4^j`. -/
noncomputable def β (j : ℕ) : ℝ := ((2 * j).choose j : ℝ) / 4 ^ j

lemma β_nonneg (j : ℕ) : 0 ≤ β j := by unfold β; positivity

lemma β_le_one (j : ℕ) : β j ≤ 1 := by
  unfold β
  rw [div_le_one (by positivity)]
  have h : ((2 * j).choose j : ℝ) ≤ 2 ^ (2 * j) := by exact_mod_cast Nat.choose_le_two_pow _ _
  calc _ ≤ (2 : ℝ) ^ (2 * j) := h
    _ = 4 ^ j := by rw [pow_mul]; norm_num

lemma sqrt_mul_β (j : ℕ) (hj : j ≠ 0) :
    √(j : ℝ) * β j = Stirling.stirlingSeq (2 * j) / Stirling.stirlingSeq j ^ 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  unfold β Stirling.stirlingSeq
  rw [Nat.cast_choose ℝ (by omega : j ≤ 2 * j), show 2 * j - j = j by omega]
  have h1 : √(2 * ((2 * j : ℕ) : ℝ)) = 2 * √(j : ℝ) := by
    rw [show (2 : ℝ) * ((2 * j : ℕ) : ℝ) = 2 ^ 2 * j by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : √(2 * (j : ℝ)) ^ 2 = 2 * j := Real.sq_sqrt (by positivity)
  have h3 : (((2 * j : ℕ) : ℝ) / exp 1) ^ (2 * j) = 4 ^ j * (((j : ℝ) / exp 1) ^ j) ^ 2 := by
    rw [show (((2 * j : ℕ) : ℝ) / exp 1) = 2 * ((j : ℝ) / exp 1) by push_cast; ring, mul_pow,
      ← pow_mul, show (2 : ℝ) ^ (2 * j) = 4 ^ j by rw [pow_mul]; norm_num]
    ring
  have hs : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hj'
  have hss : √(j : ℝ) * √(j : ℝ) = j := Real.mul_self_sqrt hj'.le
  set y := ((j : ℝ) / exp 1) ^ j with hy
  have hy0 : 0 < y := by positivity
  rw [h1, h3, div_pow (j.factorial : ℝ), mul_pow, h2]
  field_simp
  nlinarith [hss]

theorem tendsto_sqrt_mul_β : Tendsto (fun j : ℕ => √(j : ℝ) * β j) atTop (𝓝 (1 / √π)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun j : ℕ => Stirling.stirlingSeq (2 * j)) atTop (𝓝 (√π)) :=
    hs.comp (tendsto_id.const_mul_atTop' two_pos)
  have hπ : (√π) ^ 2 ≠ 0 := by positivity
  have hlim := h2.div (hs.pow 2) hπ
  have hval : √π / √π ^ 2 = 1 / √π := by
    rw [pow_two, ← div_div, div_self (by positivity)]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  exact (sqrt_mul_β j (by omega)).symm

/-- `x = 2/3` as a point of the unit interval. -/
noncomputable def x23 : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- Binomial weights `Pr(Bin(K, 2/3) = m)`. -/
noncomputable def bw (K m : ℕ) : ℝ := (K.choose m : ℝ) * (2 / 3) ^ m * (1 / 3) ^ (K - m)

lemma bw_nonneg (K m : ℕ) : 0 ≤ bw K m := by unfold bw; positivity

lemma bernstein_x23 (K m : ℕ) : bernstein K m x23 = bw K m := by
  rw [bernstein_apply]; simp only [x23, bw]; norm_num

lemma sum_bw (K : ℕ) : ∑ m ∈ range (K + 1), bw K m = 1 := by
  have h := add_pow (2 / 3 : ℝ) (1 / 3) K
  rw [show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, one_pow] at h
  rw [h]; exact Finset.sum_congr rfl fun m _ => by unfold bw; ring

lemma sum_bw_neg (K : ℕ) : ∑ m ∈ range (K + 1), bw K m * (-1) ^ m = (-1 / 3) ^ K := by
  have h := add_pow (-2 / 3 : ℝ) (1 / 3) K
  rw [show (-2 / 3 : ℝ) + 1 / 3 = -1 / 3 by norm_num] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold bw
  rw [show (-2 / 3 : ℝ) = (-1) * (2 / 3) by norm_num, mul_pow]
  ring

lemma sum_bw_var (K : ℕ) (hK : K ≠ 0) :
    ∑ m ∈ range (K + 1), bw K m * (2 / 3 - (m : ℝ) / K) ^ 2 = (2 / 9 : ℝ) / K := by
  have h := bernstein.variance hK x23
  rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => (bw K m * (2 / 3 - (m : ℝ) / K) ^ 2 : ℝ))]
  have e2 : ((x23 : ℝ) * (1 - (x23 : ℝ)) / K) = (2 / 9 : ℝ) / K := by
    simp only [x23]; norm_num
  rw [← e2, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bernstein_x23]
  simp only [bernstein.z, x23]
  ring

/-- Parity factor `[m even] = (1 + (-1)^m)/2`. -/
noncomputable def gpar (m : ℕ) : ℝ := (1 + (-1 : ℝ) ^ m) / 2

lemma gpar_nonneg (m : ℕ) : 0 ≤ gpar m := by
  unfold gpar
  rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> norm_num

lemma W_zero_real (m : ℕ) : (W m 0 : ℝ) = 2 ^ m * (gpar m * β (m / 2)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [W_even_zero, show 2 * j / 2 = j by omega]
    unfold gpar β
    rw [pow_mul, pow_mul, neg_one_sq, one_pow]
    have : (0 : ℝ) < 4 ^ j := by positivity
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    field_simp
    ring
  · rw [W_odd_zero]
    unfold gpar
    rw [show (-1 : ℝ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    norm_num

lemma trinomial_div (K : ℕ) :
    (trinomial K : ℝ) / 3 ^ K = ∑ m ∈ range (K + 1), bw K m * (gpar m * β (m / 2)) := by
  rw [← N_zero_eq_trinomial, N_eq_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [W_zero_real]
  unfold bw
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add, div_pow, div_pow]
  field_simp
  rw [one_pow, mul_one]

/-- The limit constant `√3/√π`. -/
noncomputable def cst : ℝ := √3 / √π

lemma cst_nonneg : 0 ≤ cst := by unfold cst; positivity

/-- The error term. -/
noncomputable def D (K : ℕ) : ℝ :=
  ∑ m ∈ range (K + 1), bw K m * (gpar m * (√(K : ℝ) * β (m / 2) - cst))

lemma sum_bw_gpar (K : ℕ) : ∑ m ∈ range (K + 1), bw K m * gpar m = (1 + (-1 / 3) ^ K) / 2 := by
  calc ∑ m ∈ range (K + 1), bw K m * gpar m =
      (∑ m ∈ range (K + 1), bw K m + ∑ m ∈ range (K + 1), bw K m * (-1) ^ m) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by unfold gpar; ring
    _ = (1 + (-1 / 3) ^ K) / 2 := by rw [sum_bw, sum_bw_neg]

lemma u_eq (K : ℕ) :
    √(K : ℝ) * (trinomial K : ℝ) / 3 ^ K = cst * ((1 + (-1 / 3) ^ K) / 2) + D K := by
  rw [mul_div_assoc, trinomial_div, Finset.mul_sum, D, ← sum_bw_gpar, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- One term of the error, for `K ≥ 6 j₀ + 6` when `|√j β j - 1/√π| ≤ ε'` for all `j ≥ j₀`. -/
lemma term_bound {K m j0 : ℕ} {ε' : ℝ} (hK : 6 * j0 + 6 ≤ K)
    (hη : ∀ j ≥ j0, |√(j : ℝ) * β j - 1 / √π| ≤ ε') (hε' : 0 ≤ ε') :
    gpar m * |√(K : ℝ) * β (m / 2) - cst| ≤
      (√(K : ℝ) + cst) * (9 * (2 / 3 - (m : ℝ) / K) ^ 2) + √6 * ε' +
        3 * |2 / 3 - (m : ℝ) / K| := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hc := cst_nonneg
  have hsK : 0 ≤ √(K : ℝ) := Real.sqrt_nonneg _
  have hR : 0 ≤ (√(K : ℝ) + cst) * (9 * (2 / 3 - (m : ℝ) / K) ^ 2) := by positivity
  have hR2 : 0 ≤ √6 * ε' := by positivity
  have hR3 : 0 ≤ 3 * |2 / 3 - (m : ℝ) / K| := by positivity
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hg : gpar (2 * j) = 1 := by
      unfold gpar; rw [pow_mul, neg_one_sq, one_pow]; norm_num
    rw [hg, one_mul, show 2 * j / 2 = j by omega]
    by_cases h3 : 3 * (2 * j) < K
    · -- few nonzero steps: crude bound
      have hlt : ((2 * j : ℕ) : ℝ) / K < 1 / 3 := by
        rw [div_lt_iff₀ hKpos]
        have : (3 * (2 * j) : ℝ) < K := by exact_mod_cast h3
        push_cast; linarith
      have hsq : 1 ≤ 9 * (2 / 3 - ((2 * j : ℕ) : ℝ) / K) ^ 2 := by nlinarith
      have hab : |√(K : ℝ) * β j - cst| ≤ √(K : ℝ) + cst := by
        have h0 : 0 ≤ √(K : ℝ) * β j := mul_nonneg hsK (β_nonneg j)
        have h1 : √(K : ℝ) * β j ≤ √(K : ℝ) := mul_le_of_le_one_right hsK (β_le_one j)
        rw [abs_le]; constructor <;> linarith
      have : √(K : ℝ) + cst ≤ (√(K : ℝ) + cst) * (9 * (2 / 3 - ((2 * j : ℕ) : ℝ) / K) ^ 2) :=
        le_mul_of_one_le_right (by positivity) hsq
      linarith
    · -- `j ≥ K/6`: Stirling and the spread of `m`
      push Not at h3
      have hjj0 : j0 ≤ j := by omega
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hK6 : (K : ℝ) ≤ 6 * j := by exact_mod_cast (show K ≤ 6 * j by omega)
      have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hjpos
      set q := √(K : ℝ) / √(j : ℝ) with hq
      have hq0 : 0 ≤ q := by positivity
      have hq6 : q ≤ √6 := by
        rw [hq, div_le_iff₀ hsj, ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hqsq : q ^ 2 = K / j := by
        rw [hq, div_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hjpos.le]
      have hsplit : √(K : ℝ) * β j - cst =
          q * (√(j : ℝ) * β j - 1 / √π) + (q - √3) / √π := by
        rw [hq, cst]; field_simp; ring
      have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      have h3pi : 3 ≤ √3 * √π := by
        have h1 : √3 ≤ √π := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        have h2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 3]
      have hs3 : 0 < √3 := by positivity
      -- `|q - √3| ≤ |q² - 3| / √3`
      have hqd : |q - √3| ≤ |q ^ 2 - 3| / √3 := by
        rw [le_div_iff₀ hs3]
        have : q ^ 2 - 3 = (q - √3) * (q + √3) := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith
        rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q + √3)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      -- `|q² - 3| ≤ 9 |2/3 - m/K|`
      have hq3 : |q ^ 2 - 3| ≤ 9 * |2 / 3 - ((2 * j : ℕ) : ℝ) / K| := by
        rw [hqsq]
        have e : (K : ℝ) / j - 3 = (3 * K / (2 * j)) * (2 / 3 - ((2 * j : ℕ) : ℝ) / K) := by
          push_cast; field_simp
        rw [e, abs_mul, abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [div_le_iff₀ (by positivity)]; linarith
      have hA : |q * (√(j : ℝ) * β j - 1 / √π)| ≤ √6 * ε' := by
        rw [abs_mul, abs_of_nonneg hq0]
        exact mul_le_mul hq6 (hη j hjj0) (abs_nonneg _) (Real.sqrt_nonneg _)
      have hB : |(q - √3) / √π| ≤ 3 * |2 / 3 - ((2 * j : ℕ) : ℝ) / K| := by
        rw [abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
        calc |q - √3| ≤ |q ^ 2 - 3| / √3 := hqd
          _ ≤ 9 * |2 / 3 - ((2 * j : ℕ) : ℝ) / K| / √3 :=
              div_le_div_of_nonneg_right hq3 hs3.le
          _ ≤ 3 * |2 / 3 - ((2 * j : ℕ) : ℝ) / K| * √π := by
              rw [div_le_iff₀ hs3]
              have := abs_nonneg (2 / 3 - ((2 * j : ℕ) : ℝ) / K)
              nlinarith
      rw [hsplit]
      calc _ ≤ |q * (√(j : ℝ) * β j - 1 / √π)| + |(q - √3) / √π| := abs_add_le _ _
        _ ≤ √6 * ε' + 3 * |2 / 3 - ((2 * j : ℕ) : ℝ) / K| := add_le_add hA hB
        _ ≤ _ := by linarith
  · have hg : gpar (2 * j + 1) = 0 := by
      unfold gpar; rw [pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
    rw [hg, zero_mul]
    linarith

lemma D_bound {K j0 : ℕ} {ε' : ℝ} (hK : 6 * j0 + 6 ≤ K)
    (hη : ∀ j ≥ j0, |√(j : ℝ) * β j - 1 / √π| ≤ ε') (hε' : 0 ≤ ε') :
    |D K| ≤ (√(K : ℝ) + cst) * (2 / K) + √6 * ε' + 3 / √(K : ℝ) := by
  have hK0 : K ≠ 0 := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hKK : √(K : ℝ) * √(K : ℝ) = K := Real.mul_self_sqrt hKpos.le
  -- `∑ bw |x| ≤ 1/√K`
  have habs : ∑ m ∈ range (K + 1), bw K m * |2 / 3 - (m : ℝ) / K| ≤ 1 / √(K : ℝ) := by
    have hterm : ∀ m ∈ range (K + 1), bw K m * |2 / 3 - (m : ℝ) / K| ≤
        bw K m * ((√(K : ℝ) * (2 / 3 - (m : ℝ) / K) ^ 2 + 1 / √(K : ℝ)) / 2) := by
      intro m _
      apply mul_le_mul_of_nonneg_left _ (bw_nonneg K m)
      set x := 2 / 3 - (m : ℝ) / K
      have hx : 2 * |x| * √(K : ℝ) ≤ √(K : ℝ) * √(K : ℝ) * x ^ 2 + 1 := by
        have := sq_nonneg (√(K : ℝ) * |x| - 1)
        have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith
      calc |x| = (2 * |x| * √(K : ℝ)) / (2 * √(K : ℝ)) := by field_simp
        _ ≤ (√(K : ℝ) * √(K : ℝ) * x ^ 2 + 1) / (2 * √(K : ℝ)) :=
            div_le_div_of_nonneg_right hx (by positivity)
        _ = (√(K : ℝ) * x ^ 2 + 1 / √(K : ℝ)) / 2 := by field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    have e : ∑ m ∈ range (K + 1), bw K m * ((√(K : ℝ) * (2 / 3 - (m : ℝ) / K) ^ 2 +
        1 / √(K : ℝ)) / 2) =
        (√(K : ℝ) * ∑ m ∈ range (K + 1), bw K m * (2 / 3 - (m : ℝ) / K) ^ 2 +
          (1 / √(K : ℝ)) * ∑ m ∈ range (K + 1), bw K m) / 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e, sum_bw_var K hK0, sum_bw]
    have e5 : √(K : ℝ) * (2 / 9 / K) = 2 / 9 / √(K : ℝ) := by
      field_simp; nlinarith [hKK]
    rw [e5]
    have : 0 < 1 / √(K : ℝ) := by positivity
    have e6 : (2 / 9 / √(K : ℝ) + 1 / √(K : ℝ) * 1) / 2 = (11 / 18) * (1 / √(K : ℝ)) := by ring
    rw [e6]
    nlinarith
  have hb : |D K| ≤ ∑ m ∈ range (K + 1), bw K m *
      ((√(K : ℝ) + cst) * (9 * (2 / 3 - (m : ℝ) / K) ^ 2) + √6 * ε' +
        3 * |2 / 3 - (m : ℝ) / K|) := by
    unfold D
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (bw_nonneg K m), abs_of_nonneg (gpar_nonneg m)]
    exact mul_le_mul_of_nonneg_left (term_bound hK hη hε') (bw_nonneg K m)
  have e : ∑ m ∈ range (K + 1), bw K m *
      ((√(K : ℝ) + cst) * (9 * (2 / 3 - (m : ℝ) / K) ^ 2) + √6 * ε' +
        3 * |2 / 3 - (m : ℝ) / K|) =
      (√(K : ℝ) + cst) * 9 * ∑ m ∈ range (K + 1), bw K m * (2 / 3 - (m : ℝ) / K) ^ 2 +
        √6 * ε' * ∑ m ∈ range (K + 1), bw K m +
        3 * ∑ m ∈ range (K + 1), bw K m * |2 / 3 - (m : ℝ) / K| := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  calc |D K| ≤ _ := hb
    _ = (√(K : ℝ) + cst) * 9 * (2 / 9 / K) + √6 * ε' * 1 +
        3 * ∑ m ∈ range (K + 1), bw K m * |2 / 3 - (m : ℝ) / K| := by
      rw [e, sum_bw_var K hK0, sum_bw]
    _ ≤ (√(K : ℝ) + cst) * 9 * (2 / 9 / K) + √6 * ε' * 1 + 3 * (1 / √(K : ℝ)) := by
      gcongr
    _ = (√(K : ℝ) + cst) * (2 / K) + √6 * ε' + 3 / √(K : ℝ) := by ring

theorem tendsto_D : Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j0, hj0⟩ := (Metric.tendsto_atTop.mp tendsto_sqrt_mul_β) (ε / 6) (by positivity)
  have hη : ∀ j ≥ j0, |√(j : ℝ) * β j - 1 / √π| ≤ ε / 6 := fun j hj => by
    have := hj0 j hj; rw [Real.dist_eq] at this; exact this.le
  set C := 5 + 2 * cst with hC
  have hC0 : 0 < C := by have := cst_nonneg; linarith
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, (2 * C / ε) ^ 2 < K1 := exists_nat_gt _
  refine ⟨K1 + 6 * j0 + 6, fun K hK => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hb := D_bound (K := K) (j0 := j0) (by omega) hη (by positivity)
  have hK1' : (K1 : ℝ) ≤ K := by exact_mod_cast (show K1 ≤ K by omega)
  have hKpos : (0 : ℝ) < K := lt_of_le_of_lt' hK1' (lt_of_le_of_lt (sq_nonneg _) hK1)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hKK : √(K : ℝ) * √(K : ℝ) = K := Real.mul_self_sqrt hKpos.le
  have hsK1 : 1 ≤ √(K : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hK1r
  -- the explicit part is at most `C/√K < ε/2`
  have hbig : 2 * C / ε < √(K : ℝ) := by
    rw [show 2 * C / ε = √((2 * C / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hK1 hK1')
  have hexp : (√(K : ℝ) + cst) * (2 / K) + 3 / √(K : ℝ) ≤ C / √(K : ℝ) := by
    have hc := cst_nonneg
    have e1 : √(K : ℝ) * (2 / K) = 2 / √(K : ℝ) := by
      field_simp; nlinarith [hKK]
    have hsKK : √(K : ℝ) ≤ K := by nlinarith [hKK]
    have e2 : cst * (2 / K) ≤ 2 * cst / √(K : ℝ) := by
      rw [mul_div_assoc', mul_comm cst 2]
      exact div_le_div_of_nonneg_left (by positivity) hsK hsKK
    rw [add_mul, e1, hC]
    have e3 : (5 + 2 * cst) / √(K : ℝ) = 2 / √(K : ℝ) + 2 * cst / √(K : ℝ) + 3 / √(K : ℝ) := by
      ring
    linarith
  have hCε : C / √(K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hsK]
    rw [div_lt_iff₀ hε] at hbig
    linarith
  have h6 : √6 * (ε / 6) < ε / 2 := by
    have : √6 < 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  linarith

/-- **Central trinomial asymptotic.** `√K · T_K / 3^K → √3 / (2√π)`. -/
theorem tendsto_trinomial :
    Tendsto (fun K : ℕ => √(K : ℝ) * (trinomial K : ℝ) / 3 ^ K) atTop (𝓝 (√3 / (2 * √π))) := by
  have hgeo : Tendsto (fun K : ℕ => (-1 / 3 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> norm_num)
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hgeo).div_const 2).const_mul cst |>.add
    tendsto_D
  have hval : cst * ((1 + 0) / 2) + 0 = √3 / (2 * √π) := by unfold cst; ring
  rw [hval] at h
  exact h.congr fun K => (u_eq K).symm

/-- `tail K = Pr(|T| > 3K)` in closed form over `ℝ`. -/
lemma tail_real (K : ℕ) :
    (tail K : ℝ) = ((trinomial K : ℝ) + trinomial (K + 1)) / (2 * 3 ^ K) := by
  rw [tail_closed]; push_cast; ring

/-- **Size tail at multiples of three.** `√(3K) · Pr(|T| > 3K) → 3/√π`. -/
theorem tendsto_tail :
    Tendsto (fun K : ℕ => √(3 * (K : ℝ)) * (tail K : ℝ)) atTop (𝓝 (3 / √π)) := by
  set u : ℕ → ℝ := fun K => √(K : ℝ) * (trinomial K : ℝ) / 3 ^ K with hu
  have hT := tendsto_trinomial
  have hT1 : Tendsto (fun K : ℕ => u (K + 1)) atTop (𝓝 (√3 / (2 * √π))) :=
    hT.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun K : ℕ => √((K : ℝ) / (K + 1))) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
    simpa using this
  have h := ((hT.add ((hr.mul hT1).const_mul 3)).const_mul (√3 / 2))
  have hval : √3 / 2 * (√3 / (2 * √π) + 3 * (1 * (√3 / (2 * √π)))) = 3 / √π := by
    have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [h33]
  rw [hval] at h
  refine h.congr fun K => ?_
  rw [tail_real, hu]
  simp only
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hs1 : 0 < √((K : ℝ) + 1) := Real.sqrt_pos.mpr hK1
  rw [Real.sqrt_div' _ hK1.le, Real.sqrt_mul (by norm_num)]
  push_cast
  field_simp
  ring

/-- `Pr(|T| > n)`: the tree size is a multiple of three, so it is `tail (n / 3)`. -/
noncomputable def sizeTail (n : ℕ) : ℝ := tail (n / 3)

theorem sizeTail_eq (n : ℕ) :
    sizeTail n = 1 - ∑ k ∈ (range (n + 1)).filter (fun k => 3 * k ≤ n), (a k : ℝ) := by
  unfold sizeTail tail
  push_cast
  congr 1
  apply Finset.sum_congr
  · ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · intros; rfl

/-- **Size tail of the iid `no-000` baseline.** `Pr(|T| > n) ~ (3/√π) n^{-1/2}`. -/
theorem tendsto_sizeTail :
    Tendsto (fun n : ℕ => √(n : ℝ) * sizeTail n) atTop (𝓝 (3 / √π)) := by
  have hq : Tendsto (fun n : ℕ => n / 3) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have h1 := tendsto_tail.comp hq
  -- `n / (3 ⌊n/3⌋) → 1`
  have hrat : Tendsto (fun n : ℕ => (n : ℝ) / (3 * ((n / 3 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => ((n % 3 : ℕ) : ℝ) / (3 * ((n / 3 : ℕ) : ℝ))) atTop
        (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 2 / (3 * ((n / 3 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hq
        have := (this.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).inv_tendsto_atTop
        simpa [div_eq_mul_inv] using this.const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h0
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hpos : (0 : ℝ) < 3 * ((n / 3 : ℕ) : ℝ) := by
        have : 1 ≤ n / 3 := by omega
        have : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      apply div_le_div_of_nonneg_right _ hpos.le
      have : n % 3 ≤ 2 := by omega
      exact_mod_cast this
    have := hinv.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hpos : (0 : ℝ) < 3 * ((n / 3 : ℕ) : ℝ) := by
      have : 1 ≤ n / 3 := by omega
      have : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hn' : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n 3).symm
    have hq0 : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) := by linarith
    rw [hn']
    field_simp
  have h := hrat.sqrt.mul h1
  rw [Real.sqrt_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos : (0 : ℝ) < 3 * ((n / 3 : ℕ) : ℝ) := by
    have : 1 ≤ n / 3 := by omega
    have : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  simp only [Function.comp, sizeTail]
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hpos.le),
    div_mul_cancel₀ _ hpos.ne']

lemma a_nonneg (k : ℕ) : 0 ≤ a k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [a_zero]
    · rw [a_succ]
      have h1 : 0 ≤ a k := ih k (by omega)
      have h2 : 0 ≤ ∑ i ∈ range (k + 1), a i * a (k - i) :=
        Finset.sum_nonneg fun i hi => mul_nonneg (ih i (by simp at hi; omega))
          (ih (k - i) (by omega))
      have h3 : (0 : ℚ) ≤ if k = 0 then 1 else 0 := by split_ifs <;> norm_num
      positivity

/-- **The iid tree is almost surely finite.** `∑ₖ Pr(|T| = 3k) = 1`. -/
theorem hasSum_a : HasSum (fun k => (a k : ℝ)) 1 := by
  have h0 : Tendsto (fun K : ℕ => (tail K : ℝ)) atTop (𝓝 0) := by
    -- `tail K ≤ (√(3K) tail K) / √(3K)` with the numerator bounded
    have hb := tendsto_tail
    have hinv : Tendsto (fun K : ℕ => 1 / √(3 * (K : ℝ))) atTop (𝓝 0) := by
      have : Tendsto (fun K : ℕ => √(3 * (K : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num))
      exact this.inv_tendsto_atTop.congr fun K => by simp only [Pi.inv_apply, one_div]
    have := hb.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have : (0 : ℝ) < √(3 * (K : ℝ)) := Real.sqrt_pos.mpr (by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith)
    field_simp
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by exact_mod_cast a_nonneg k)]
  rw [← tendsto_add_atTop_iff_nat 1]
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at this
  refine this.congr fun K => ?_
  simp only [tail]
  push_cast
  ring

end CollatzConjecture.No000IidSizeAsymptotic
