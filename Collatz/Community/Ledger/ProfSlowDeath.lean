import Mathlib.Tactic

/-!
# Prof limit, slow-death branch (abstract scalar form)

Scalar abstraction of the diagonal profile sums.  Here `a j` stands for
`law_j · ginf`, `w j ≥ 0` for `|law_j|₁`, and `t j m` for
`law_j · g_{m-1-j}`, with the entrywise rate hypothesis
`|t j m - a j| ≤ w j * C * rate^(m-1-j)` for `j < m`.
Summability of `w` (hypothesis (A): finite total mass) and of `|a|` is
assumed explicitly.  No census values, persistence, or instantiation is
proved; the guard shows hypothesis (A) cannot be dropped.
-/

namespace ProfSlowDeath

open Finset Filter Topology

variable {a w : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {C rate : ℝ}

/-- Split a tsum at `k` (local replacement for the renamed Mathlib lemma). -/
theorem sum_add_tsum_split {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    (∑ i ∈ range k, f i) + ∑' i, f (i + k) = ∑' i, f i := by
  have h : HasSum (fun i => f (i + k)) (∑' i, f i - ∑ i ∈ range k, f i) := by
    rw [hasSum_nat_add_iff]
    have heq : (∑' i, f i - ∑ i ∈ range k, f i) + (∑ i ∈ range k, f i)
        = ∑' i, f i := by ring
    rw [heq]
    exact hf.hasSum
  have := h.tsum_eq
  linarith

/-- Finite partial sum of a nonnegative summable sequence is below the tsum. -/
theorem sum_range_le_tsum {g : ℕ → ℝ} (hg : Summable g)
    (hgnn : ∀ j, 0 ≤ g j) (k : ℕ) :
    (∑ i ∈ range k, g i) ≤ ∑' i, g i := by
  apply ge_of_tendsto hg.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hn))
    (fun i _ _ => hgnn i)

/-- Tail of a summable nonnegative sequence is antitone in the cut. -/
theorem tail_antitone {f : ℕ → ℝ} (hf : Summable f) (hfnn : ∀ j, 0 ≤ f j)
    {J m : ℕ} (hJm : J ≤ m) :
    (∑' i, f (i + m)) ≤ ∑' i, f (i + J) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJm
  have h := sum_add_tsum_split ((summable_nat_add_iff J).mpr hf) d
  have hsum : 0 ≤ ∑ i ∈ range d, f (i + J) :=
    Finset.sum_nonneg fun i _ => hfnn _
  have heq : (∑' i, f (i + (J + d))) = ∑' i, f (i + d + J) := by
    have hidx : ∀ i, i + (J + d) = i + d + J := fun i => by omega
    simp only [hidx]
  rw [heq]
  linarith [hsum, h.le]

/-- Generic explicit diagonal error bound.  `b` is the limiting summand
(`a`, `max a 0`, or `max (-a) 0`), `s` its diagonal approximant. -/
theorem diag_error {b : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (hb : Summable fun j => |b j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate ≤ 1)
    (happrox : ∀ j m, j < m → |s j m - b j| ≤ w j * C * rate ^ (m - 1 - j))
    {J m : ℕ} (hJm : J ≤ m) :
    |(∑ j ∈ range m, s j m) - ∑' j, b j|
      ≤ C * rate ^ (m - J) * (∑ j ∈ range J, w j)
        + C * (∑' i, w (i + J)) + (∑' i, |b (i + J)|) := by
  have hbsum : Summable b := Summable.of_abs hb
  have hsplit : (∑ j ∈ range m, s j m) - ∑' j, b j
      = (∑ j ∈ range m, (s j m - b j)) - ∑' i, b (i + m) := by
    have h := sum_add_tsum_split hbsum m
    rw [Finset.sum_sub_distrib]
    linarith [h]
  rw [hsplit]
  have hhead : |(∑ j ∈ range J, (s j m - b j))|
      ≤ C * rate ^ (m - J) * (∑ j ∈ range J, w j) := by
    calc |(∑ j ∈ range J, (s j m - b j))|
        ≤ ∑ j ∈ range J, |s j m - b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range J, (C * rate ^ (m - J)) * w j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [mem_range] at hj
          have hjm : j < m := lt_of_lt_of_le hj hJm
          have hexp : m - J ≤ m - 1 - j := by omega
          have hpow : rate ^ (m - 1 - j) ≤ rate ^ (m - J) :=
            pow_le_pow_of_le_one hr0 hr1 hexp
          calc |s j m - b j| ≤ w j * C * rate ^ (m - 1 - j) := happrox j m hjm
            _ ≤ w j * C * rate ^ (m - J) := by
                apply mul_le_mul_of_nonneg_left hpow
                exact mul_nonneg (hwnn j) hC
            _ = (C * rate ^ (m - J)) * w j := by ring
      _ = C * rate ^ (m - J) * (∑ j ∈ range J, w j) := by
          rw [Finset.mul_sum]
  have hmid : |(∑ j ∈ Ico J m, (s j m - b j))| ≤ C * (∑' i, w (i + J)) := by
    calc |(∑ j ∈ Ico J m, (s j m - b j))|
        ≤ ∑ j ∈ Ico J m, |s j m - b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Ico J m, C * w j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [mem_Ico] at hj
          have hpow : rate ^ (m - 1 - j) ≤ 1 :=
            pow_le_one₀ hr0 hr1
          calc |s j m - b j| ≤ w j * C * rate ^ (m - 1 - j) :=
                happrox j m hj.2
            _ ≤ w j * C * 1 := by
                apply mul_le_mul_of_nonneg_left hpow
                exact mul_nonneg (hwnn j) hC
            _ = C * w j := by ring
      _ = C * (∑ j ∈ Ico J m, w j) := by rw [Finset.mul_sum]
      _ ≤ C * (∑' i, w (i + J)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          rw [Finset.sum_Ico_eq_sum_range]
          have hshift : Summable fun i => w (i + J) :=
            (summable_nat_add_iff J).mpr hw
          have hle := sum_range_le_tsum hshift (fun i => hwnn (i + J)) (m - J)
          have heq : (∑ i ∈ range (m - J), w (J + i))
              = ∑ i ∈ range (m - J), w (i + J) := by
            apply Finset.sum_congr rfl
            intro i _; congr 1; ring
          rw [heq]; exact hle
  have htail : |∑' i, b (i + m)| ≤ ∑' i, |b (i + J)| := by
    calc |∑' i, b (i + m)| ≤ ∑' i, |b (i + m)| := by
          have h := norm_tsum_le_tsum_norm (f := fun i => b (i + m))
            ((summable_nat_add_iff m).mpr hb)
          simpa [Real.norm_eq_abs] using h
      _ ≤ ∑' i, |b (i + J)| :=
          tail_antitone hb (fun j => abs_nonneg _) hJm
  have hdecomp : (∑ j ∈ range m, (s j m - b j))
      = (∑ j ∈ range J, (s j m - b j)) + ∑ j ∈ Ico J m, (s j m - b j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hJm]
  calc |(∑ j ∈ range m, (s j m - b j)) - ∑' i, b (i + m)|
      ≤ |(∑ j ∈ range J, (s j m - b j))|
        + |(∑ j ∈ Ico J m, (s j m - b j))| + |∑' i, b (i + m)| := by
        rw [hdecomp]
        have h1 := abs_sub ((∑ j ∈ range J, (s j m - b j))
          + ∑ j ∈ Ico J m, (s j m - b j)) (∑' i, b (i + m))
        have h2 := abs_add_le (∑ j ∈ range J, (s j m - b j))
          (∑ j ∈ Ico J m, (s j m - b j))
        linarith
    _ ≤ C * rate ^ (m - J) * (∑ j ∈ range J, w j)
        + C * (∑' i, w (i + J)) + (∑' i, |b (i + J)|) :=
        add_le_add (add_le_add hhead hmid) htail

/-- Generic diagonal limit from the explicit error bound. -/
theorem diag_tendsto {b : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (hb : Summable fun j => |b j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate < 1)
    (happrox : ∀ j m, j < m → |s j m - b j| ≤ w j * C * rate ^ (m - 1 - j)) :
    Tendsto (fun m => ∑ j ∈ range m, s j m) atTop (𝓝 (∑' j, b j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htailw : Tendsto (fun J => ∑' i, w (i + J)) atTop (𝓝 0) := by
    have heq : (fun J => ∑' i, w (i + J))
        = fun J => (∑' i, w i) - ∑ i ∈ range J, w i := by
      funext J
      have h := sum_add_tsum_split hw J
      linarith
    rw [heq]
    have hlim := hw.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun J => (∑' i, w i) - ∑ i ∈ range J, w i)
        atTop (𝓝 ((∑' i, w i) - ∑' i, w i)) :=
      tendsto_const_nhds.sub hlim
    simpa using hsub
  have htailb : Tendsto (fun J => ∑' i, |b (i + J)|) atTop (𝓝 0) := by
    have heq : (fun J => ∑' i, |b (i + J)|)
        = fun J => (∑' i, |b i|) - ∑ i ∈ range J, |b i| := by
      funext J
      have h := sum_add_tsum_split hb J
      linarith
    rw [heq]
    have hlim := hb.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun J => (∑' i, |b i|) - ∑ i ∈ range J, |b i|)
        atTop (𝓝 ((∑' i, |b i|) - ∑' i, |b i|)) :=
      tendsto_const_nhds.sub hlim
    simpa using hsub
  have hC' : (0:ℝ) < C + 1 := by linarith
  obtain ⟨J, hJ⟩ := ((htailw.eventually (gt_mem_nhds
    (show (0:ℝ) < ε / (3 * (C + 1)) by positivity))).and
    (htailb.eventually (gt_mem_nhds (show (0:ℝ) < ε / 3 by linarith)))).exists
  obtain ⟨hJw, hJb⟩ := hJ
  have hheadlim : Tendsto
      (fun m => C * rate ^ (m - J) * (∑ j ∈ range J, w j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => rate ^ (m - J)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_atTop_atTop.mpr (fun b => ⟨b + J, fun m hm => by omega⟩))
    have h2 := h1.const_mul (C * (∑ j ∈ range J, w j))
    simp only [mul_zero] at h2
    have heq : (fun m => C * rate ^ (m - J) * (∑ j ∈ range J, w j))
        = fun m => (C * (∑ j ∈ range J, w j)) * rate ^ (m - J) := by
      funext m; ring
    rw [heq]; exact h2
  obtain ⟨M, hM⟩ := (hheadlim.eventually (gt_mem_nhds
    (show (0:ℝ) < ε / 3 by linarith))).exists_forall_of_atTop
  refine ⟨max M J, fun m hm => ?_⟩
  have hmJ : J ≤ m := le_trans (le_max_right M J) hm
  have hmM : M ≤ m := le_trans (le_max_left M J) hm
  have hheadnn : 0 ≤ C * rate ^ (m - J) * (∑ j ∈ range J, w j) := by
    apply mul_nonneg (mul_nonneg hC (pow_nonneg hr0 _))
    exact Finset.sum_nonneg fun j _ => hwnn j
  have htailwnn : 0 ≤ ∑' i, w (i + J) :=
    tsum_nonneg fun i => hwnn _
  have hCw : C * (∑' i, w (i + J)) < ε / 3 := by
    have h1 : C * (∑' i, w (i + J)) ≤ (C + 1) * (∑' i, w (i + J)) := by
      apply mul_le_mul_of_nonneg_right _ htailwnn
      linarith
    have h2 : (C + 1) * (∑' i, w (i + J)) < (C + 1) * (ε / (3 * (C + 1))) :=
      mul_lt_mul_of_pos_left hJw hC'
    have h3 : (C + 1) * (ε / (3 * (C + 1))) = ε / 3 := by field_simp
    linarith
  have herr := diag_error hw hwnn hb hC hr0 hr1.le happrox hmJ
  rw [dist_eq_norm, Real.norm_eq_abs]
  have hheadlt : C * rate ^ (m - J) * (∑ j ∈ range J, w j) < ε / 3 :=
    hM m hmM
  linarith [herr, hheadlt, hCw, hJb]

/-- `|max x 0 - max y 0| ≤ |x - y|` and the negated form. -/
theorem abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  have h1 : max x 0 = (x + |x|) / 2 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right (le_of_not_ge hx), abs_of_neg (lt_of_not_ge hx)]; ring
  have h2 : max y 0 = (y + |y|) / 2 := by
    by_cases hy : 0 ≤ y
    · rw [max_eq_left hy, abs_of_nonneg hy]; ring
    · rw [max_eq_right (le_of_not_ge hy), abs_of_neg (lt_of_not_ge hy)]; ring
  rw [h1, h2]
  have h3 : |(x + |x|) / 2 - (y + |y|) / 2| ≤ (|x - y| + |(|x| - |y|)|) / 2 := by
    have heq : (x + |x|) / 2 - (y + |y|) / 2 = ((x - y) + (|x| - |y|)) / 2 := by
      ring
    rw [heq, abs_div]
    have := abs_add_le (x - y) (|x| - |y|)
    have hnorm : |(2:ℝ)| = 2 := by norm_num
    rw [hnorm]
    linarith
  have h4 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  linarith

theorem abs_max_neg_zero_sub_le (x y : ℝ) :
    |max (-x) 0 - max (-y) 0| ≤ |x - y| := by
  have h := abs_max_zero_sub_le (-x) (-y)
  have heq : (-x) - (-y) = -(x - y) := by ring
  rw [heq, abs_neg] at h
  exact h

/-- (1) Diagonal sum converges to `∑' a` with the explicit error bound. -/
theorem diag_sum_tendsto
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (ha : Summable fun j => |a j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate < 1)
    (happrox : ∀ j m, j < m → |t j m - a j| ≤ w j * C * rate ^ (m - 1 - j)) :
    Tendsto (fun m => ∑ j ∈ range m, t j m) atTop (𝓝 (∑' j, a j)) :=
  diag_tendsto hw hwnn ha hC hr0 hr1 happrox

/-- (2a) Positive part converges. -/
theorem pos_tendsto
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (ha : Summable fun j => |a j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate < 1)
    (happrox : ∀ j m, j < m → |t j m - a j| ≤ w j * C * rate ^ (m - 1 - j)) :
    Tendsto (fun m => ∑ j ∈ range m, max (t j m) 0) atTop
      (𝓝 (∑' j, max (a j) 0)) := by
  have hb' : Summable (fun j => |max (a j) 0|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _)
      (fun j => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self (a j)) (abs_nonneg (a j))) ha
  exact diag_tendsto hw hwnn hb' hC hr0 hr1
    (fun j m hjm => le_trans (abs_max_zero_sub_le _ _) (happrox j m hjm))

/-- (2b) Negative part converges. -/
theorem neg_tendsto
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (ha : Summable fun j => |a j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate < 1)
    (happrox : ∀ j m, j < m → |t j m - a j| ≤ w j * C * rate ^ (m - 1 - j)) :
    Tendsto (fun m => ∑ j ∈ range m, max (-(t j m)) 0) atTop
      (𝓝 (∑' j, max (-(a j)) 0)) := by
  have hb' : Summable (fun j => |max (-(a j)) 0|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _)
      (fun j => by
        rw [abs_of_nonneg (le_max_right _ _)]
        calc max (-(a j)) 0 ≤ |-(a j)| :=
              max_le (le_abs_self (-(a j))) (abs_nonneg (-(a j)))
          _ = |a j| := abs_neg _) ha
  exact diag_tendsto hw hwnn hb' hC hr0 hr1
    (fun j m hjm => le_trans (abs_max_neg_zero_sub_le _ _) (happrox j m hjm))

/-- (2c) Profile `prof_m = max pos_m neg_m` converges to the max of the
two sign-split limits. -/
theorem prof_tendsto
    (hw : Summable w) (hwnn : ∀ j, 0 ≤ w j)
    (ha : Summable fun j => |a j|)
    (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate < 1)
    (happrox : ∀ j m, j < m → |t j m - a j| ≤ w j * C * rate ^ (m - 1 - j)) :
    Tendsto (fun m => max (∑ j ∈ range m, max (t j m) 0)
        (∑ j ∈ range m, max (-(t j m)) 0)) atTop
      (𝓝 (max (∑' j, max (a j) 0) (∑' j, max (-(a j)) 0))) :=
  Tendsto.max (pos_tendsto hw hwnn ha hC hr0 hr1 happrox)
    (neg_tendsto hw hwnn ha hC hr0 hr1 happrox)

/-- (3) Guard: without finite mass (A), a constant nonzero diagonal
summand makes the profile grow exactly linearly. -/
theorem guard_linear_growth {c : ℝ} (hc : 0 < c) (m : ℕ) :
    max (∑ _j ∈ range m, max c 0) (∑ _j ∈ range m, max (-c) 0) = m * c := by
  have h1 : (∑ _j ∈ range m, max c 0) = m * c := by
    rw [Finset.sum_const, nsmul_eq_mul, max_eq_left hc.le, card_range]
  have h2 : (∑ _j ∈ range m, max (-c) 0) = 0 := by
    rw [Finset.sum_const, max_eq_right (by linarith : -c ≤ 0)]
    simp
  rw [h1, h2, max_eq_left]
  exact mul_nonneg (Nat.cast_nonneg m) hc.le

end ProfSlowDeath
