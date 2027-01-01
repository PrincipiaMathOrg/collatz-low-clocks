import Mathlib

/-!
# Asymmetric trenorm eta budget

Abstract finite lemmas (no census).  A nonnegative row `x` on a finset `T`
is perturbed entrywise to `y` with `b * x j ≤ y j ≤ a * x j` for
`0 < b ≤ a`.  Writing `trenorm` for the renormalized row and
`eta b a = (√a - √b) / (√a + √b)`, the entrywise difference is at most
`eta b a`, the row L1 difference is at most `2 * eta b a`, and a ratio
bound on `a / b` gives a budget bound on `eta b a`.  The numeric corollary
is sufficient-only; no necessity or iff for any consumer constant is claimed.
Persistence/instantiation for any census is not established here.
-/

namespace AsymmetricTrenormEta

/-- Renormalized row entry. -/
noncomputable def trenorm {ι : Type*} (T : Finset ι) (x : ι → ℝ) (j : ι) : ℝ :=
  x j / ∑ k ∈ T, x k

/-- The asymmetric eta constant. -/
noncomputable def eta (b a : ℝ) : ℝ :=
  (Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)

theorem eta_nonneg {b a : ℝ} (hb : 0 < b) (hba : b ≤ a) : 0 ≤ eta b a := by
  unfold eta
  apply div_nonneg
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt hba)
  · exact add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)

theorem eta_lt_one {b a : ℝ} (hb : 0 < b) (hba : b ≤ a) : eta b a < 1 := by
  unfold eta
  rw [div_lt_one (add_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hb hba))
    (Real.sqrt_pos.mpr hb))]
  have hu : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  linarith

/-- Upper two-block estimate: replacing the block factor by `a` and the
complementary factor by `b` moves the share by at most `eta`. -/
private theorem upper_le {b a X Xc : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hX : 0 ≤ X) (hXc : 0 ≤ Xc) (hS : 0 < X + Xc) :
    a * X / (a * X + b * Xc) - X / (X + Xc) ≤ eta b a := by
  set u := Real.sqrt b with hu_def
  set v := Real.sqrt a with hv_def
  have hu : 0 < u := Real.sqrt_pos.mpr hb
  have hv : 0 < v := Real.sqrt_pos.mpr (lt_of_lt_of_le hb hba)
  have hub : u ^ 2 = b := Real.sq_sqrt hb.le
  have hva : v ^ 2 = a := Real.sq_sqrt (le_trans hb.le hba)
  have huv : u ≤ v := Real.sqrt_le_sqrt hba
  have hden : 0 < a * X + b * Xc := by
    have h1 : b * (X + Xc) ≤ a * X + b * Xc := by
      have h2 : b * X ≤ a * X := mul_le_mul_of_nonneg_right hba hX
      linarith
    exact lt_of_lt_of_le (mul_pos hb hS) h1
  have hmain : X * Xc * (v + u) ^ 2 ≤ (a * X + b * Xc) * (X + Xc) := by
    have hdiff : (a * X + b * Xc) * (X + Xc) - X * Xc * (v + u) ^ 2
        = (v * X - u * Xc) ^ 2 := by
      rw [← hva, ← hub]; ring
    have h := sq_nonneg (v * X - u * Xc)
    linarith
  have hfact : a * X / (a * X + b * Xc) - X / (X + Xc)
      = eta b a * (X * Xc * (v + u) ^ 2 / ((a * X + b * Xc) * (X + Xc))) := by
    show a * X / (a * X + b * Xc) - X / (X + Xc)
      = ((v - u) / (v + u)) * (X * Xc * (v + u) ^ 2 / ((a * X + b * Xc) * (X + Xc)))
    rw [← hva, ← hub]
    have h1 : (v + u) ≠ 0 := ne_of_gt (add_pos hv hu)
    have h2 : (X + Xc) ≠ 0 := ne_of_gt hS
    have h3 : (X * v ^ 2 + Xc * u ^ 2) ≠ 0 := by
      rw [hva, hub]; exact ne_of_gt (by linarith [hden])
    have h4 : (v ^ 2 * X + u ^ 2 * Xc) ≠ 0 := by
      rw [hva, hub]; exact ne_of_gt hden
    have h5 : ((v ^ 2 * X + u ^ 2 * Xc) * (X + Xc)) ≠ 0 :=
      mul_ne_zero h4 h2
    field_simp
    ring
  have hbracket : X * Xc * (v + u) ^ 2 / ((a * X + b * Xc) * (X + Xc)) ≤ 1 :=
    (div_le_one (mul_pos hden hS)).mpr hmain
  calc a * X / (a * X + b * Xc) - X / (X + Xc)
      = eta b a * (X * Xc * (v + u) ^ 2 / ((a * X + b * Xc) * (X + Xc))) := hfact
    _ ≤ eta b a * 1 :=
        mul_le_mul_of_nonneg_left hbracket (eta_nonneg hb hba)
    _ = eta b a := mul_one _

/-- Lower two-block estimate, symmetric to `upper_le`. -/
private theorem lower_le {b a X Xc : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hX : 0 ≤ X) (hXc : 0 ≤ Xc) (hS : 0 < X + Xc) :
    X / (X + Xc) - b * X / (b * X + a * Xc) ≤ eta b a := by
  set u := Real.sqrt b with hu_def
  set v := Real.sqrt a with hv_def
  have hu : 0 < u := Real.sqrt_pos.mpr hb
  have hv : 0 < v := Real.sqrt_pos.mpr (lt_of_lt_of_le hb hba)
  have hub : u ^ 2 = b := Real.sq_sqrt hb.le
  have hva : v ^ 2 = a := Real.sq_sqrt (le_trans hb.le hba)
  have huv : u ≤ v := Real.sqrt_le_sqrt hba
  have hden : 0 < b * X + a * Xc := by
    have h1 : b * (X + Xc) ≤ b * X + a * Xc := by
      have h2 : b * Xc ≤ a * Xc := mul_le_mul_of_nonneg_right hba hXc
      linarith
    exact lt_of_lt_of_le (mul_pos hb hS) h1
  have hmain : X * Xc * (v + u) ^ 2 ≤ (X + Xc) * (b * X + a * Xc) := by
    have hdiff : (X + Xc) * (b * X + a * Xc) - X * Xc * (v + u) ^ 2
        = (u * X - v * Xc) ^ 2 := by
      rw [← hva, ← hub]; ring
    have h := sq_nonneg (u * X - v * Xc)
    linarith
  have hfact : X / (X + Xc) - b * X / (b * X + a * Xc)
      = eta b a * (X * Xc * (v + u) ^ 2 / ((X + Xc) * (b * X + a * Xc))) := by
    show X / (X + Xc) - b * X / (b * X + a * Xc)
      = ((v - u) / (v + u)) * (X * Xc * (v + u) ^ 2 / ((X + Xc) * (b * X + a * Xc)))
    rw [← hva, ← hub]
    have h1 : (v + u) ≠ 0 := ne_of_gt (add_pos hv hu)
    have h2 : (X + Xc) ≠ 0 := ne_of_gt hS
    have h3 : (X * u ^ 2 + Xc * v ^ 2) ≠ 0 := by
      rw [hva, hub]; exact ne_of_gt (by linarith [hden])
    have h4 : (u ^ 2 * X + v ^ 2 * Xc) ≠ 0 := by
      rw [hva, hub]; exact ne_of_gt hden
    have h5 : ((X + Xc) * (u ^ 2 * X + v ^ 2 * Xc)) ≠ 0 :=
      mul_ne_zero h2 h4
    field_simp
    ring
  have hbracket : X * Xc * (v + u) ^ 2 / ((X + Xc) * (b * X + a * Xc)) ≤ 1 :=
    (div_le_one (mul_pos hS hden)).mpr hmain
  calc X / (X + Xc) - b * X / (b * X + a * Xc)
      = eta b a * (X * Xc * (v + u) ^ 2 / ((X + Xc) * (b * X + a * Xc))) := hfact
    _ ≤ eta b a * 1 :=
        mul_le_mul_of_nonneg_left hbracket (eta_nonneg hb hba)
    _ = eta b a := mul_one _

/-- Two-block share bound: if a block and its complement each scale by a
factor in `[b, a]`, the block share moves by at most `eta b a`. -/
theorem block_abs_le {b a X Xc Y Yc : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hX : 0 ≤ X) (hXc : 0 ≤ Xc) (hS : 0 < X + Xc)
    (hY1 : b * X ≤ Y) (hY2 : Y ≤ a * X)
    (hYc1 : b * Xc ≤ Yc) (hYc2 : Yc ≤ a * Xc) :
    |Y / (Y + Yc) - X / (X + Xc)| ≤ eta b a := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hSp : 0 < Y + Yc := by
    have h1 : b * (X + Xc) ≤ Y + Yc := by linarith
    exact lt_of_lt_of_le (mul_pos hb hS) h1
  have hdenU : 0 < a * X + b * Xc := by
    have h1 : b * (X + Xc) ≤ a * X + b * Xc := by
      have h2 : b * X ≤ a * X := mul_le_mul_of_nonneg_right hba hX
      linarith
    exact lt_of_lt_of_le (mul_pos hb hS) h1
  have hdenL : 0 < b * X + a * Xc := by
    have h1 : b * (X + Xc) ≤ b * X + a * Xc := by
      have h2 : b * Xc ≤ a * Xc := mul_le_mul_of_nonneg_right hba hXc
      linarith
    exact lt_of_lt_of_le (mul_pos hb hS) h1
  have hfracU : Y / (Y + Yc) ≤ a * X / (a * X + b * Xc) := by
    rw [div_le_div_iff₀ hSp hdenU]
    have h := mul_le_mul hY2 hYc1 (mul_nonneg hb.le hXc) (mul_nonneg ha.le hX)
    nlinarith [h]
  have hfracL : b * X / (b * X + a * Xc) ≤ Y / (Y + Yc) := by
    rw [div_le_div_iff₀ hdenL hSp]
    have hYnn : 0 ≤ Y := by
      have h0 : 0 ≤ b * X := mul_nonneg hb.le hX
      linarith
    have hYcnn : 0 ≤ Yc := by
      have h0 : 0 ≤ b * Xc := mul_nonneg hb.le hXc
      linarith
    have h := mul_le_mul hY1 hYc2 hYcnn hYnn
    nlinarith [h]
  rw [abs_le]
  constructor
  · have h := lower_le hb hba hX hXc hS
    linarith
  · have h := upper_le hb hba hX hXc hS
    linarith

/-- Aggregate factor bounds over a subset. -/
private theorem agg_bounds {ι : Type*} {T : Finset ι} {x y : ι → ℝ} {b a : ℝ}
    (hfactor : ∀ j ∈ T, b * x j ≤ y j ∧ y j ≤ a * x j)
    {U : Finset ι} (hU : U ⊆ T) :
    b * (∑ j ∈ U, x j) ≤ ∑ j ∈ U, y j ∧ ∑ j ∈ U, y j ≤ a * (∑ j ∈ U, x j) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hfactor j (hU hj)).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hfactor j (hU hj)).2

/-- (1) Entrywise trenorm difference is at most `eta b a`, exact form. -/
theorem entrywise_abs_le {ι : Type*} {T : Finset ι} {x y : ι → ℝ} {b a : ℝ}
    (hb : 0 < b) (hba : b ≤ a)
    (hx : ∀ j ∈ T, 0 ≤ x j)
    (hfactor : ∀ j ∈ T, b * x j ≤ y j ∧ y j ≤ a * x j)
    {j : ι} (hj : j ∈ T) :
    |trenorm T y j - trenorm T x j| ≤ eta b a := by
  classical
  have hSnn : 0 ≤ ∑ k ∈ T, x k := Finset.sum_nonneg hx
  by_cases hS : ∑ k ∈ T, x k = 0
  · have hyS : ∑ k ∈ T, y k = 0 := by
      have h := agg_bounds hfactor (Finset.Subset.refl T)
      rw [hS] at h
      simp at h
      linarith [h.1, h.2]
    simp [trenorm, hS, hyS, eta_nonneg hb hba]
  · have hSpos : 0 < ∑ k ∈ T, x k := lt_of_le_of_ne hSnn (Ne.symm hS)
    have hXcnn : 0 ≤ ∑ k ∈ T.erase j, x k :=
      Finset.sum_nonneg fun k hk => hx k (Finset.mem_of_mem_erase hk)
    have hagg := agg_bounds hfactor (Finset.erase_subset j T)
    have hsumx : x j + ∑ k ∈ T.erase j, x k = ∑ k ∈ T, x k :=
      Finset.add_sum_erase T x hj
    have hsumy : y j + ∑ k ∈ T.erase j, y k = ∑ k ∈ T, y k :=
      Finset.add_sum_erase T y hj
    have hblock := block_abs_le hb hba (hx j hj) hXcnn
      (by rw [hsumx]; exact hSpos)
      (hfactor j hj).1 (hfactor j hj).2 hagg.1 hagg.2
    unfold trenorm
    rw [← hsumx, ← hsumy]
    exact hblock

/-- (2) Row L1 trenorm difference is at most `2 * eta b a`. -/
theorem row_l1_le {ι : Type*} {T : Finset ι} {x y : ι → ℝ} {b a : ℝ}
    (hb : 0 < b) (hba : b ≤ a)
    (hx : ∀ j ∈ T, 0 ≤ x j)
    (hfactor : ∀ j ∈ T, b * x j ≤ y j ∧ y j ≤ a * x j) :
    ∑ j ∈ T, |trenorm T y j - trenorm T x j| ≤ 2 * eta b a := by
  classical
  have hSnn : 0 ≤ ∑ k ∈ T, x k := Finset.sum_nonneg hx
  by_cases hS : ∑ k ∈ T, x k = 0
  · have hyS : ∑ k ∈ T, y k = 0 := by
      have h := agg_bounds hfactor (Finset.Subset.refl T)
      rw [hS] at h
      simp at h
      linarith [h.1, h.2]
    simp [trenorm, hS, hyS, eta_nonneg hb hba]
  · have hSpos : 0 < ∑ k ∈ T, x k := lt_of_le_of_ne hSnn (Ne.symm hS)
    have hSppos : 0 < ∑ k ∈ T, y k := by
      have h := (agg_bounds hfactor (Finset.Subset.refl T)).1
      exact lt_of_lt_of_le (mul_pos hb hSpos) h
    set P := T.filter (fun j => trenorm T x j < trenorm T y j) with hP_def
    have hPsub : P ⊆ T := Finset.filter_subset _ _
    -- Positive-part sum, via the two-block bound on `P` versus `T \ P`.
    have hpos : ∑ j ∈ P, (trenorm T y j - trenorm T x j) ≤ eta b a := by
      have haggP := agg_bounds hfactor hPsub
      have haggC := agg_bounds hfactor (U := T \ P) Finset.sdiff_subset
      have hsumx := Finset.sum_sdiff hPsub (f := x)
      have hsumy := Finset.sum_sdiff hPsub (f := y)
      have hXnn : 0 ≤ ∑ j ∈ P, x j :=
        Finset.sum_nonneg fun j hj => hx j (hPsub hj)
      have hXcnn : 0 ≤ ∑ j ∈ T \ P, x j :=
        Finset.sum_nonneg fun j hj => hx j (Finset.sdiff_subset hj)
      have hblock := block_abs_le hb hba hXnn hXcnn
        (by linarith [hsumx, hSpos]) haggP.1 haggP.2 haggC.1 haggC.2
      have hrewrite : ∑ j ∈ P, (trenorm T y j - trenorm T x j)
          = (∑ j ∈ P, y j) / (∑ j ∈ T \ P, y j + ∑ j ∈ P, y j)
            - (∑ j ∈ P, x j) / (∑ j ∈ T \ P, x j + ∑ j ∈ P, x j) := by
        simp only [trenorm]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← hsumx, ← hsumy]
      rw [hrewrite]
      have hcomm1 : ∑ j ∈ T \ P, y j + ∑ j ∈ P, y j
          = ∑ j ∈ P, y j + ∑ j ∈ T \ P, y j := add_comm _ _
      have hcomm2 : ∑ j ∈ T \ P, x j + ∑ j ∈ P, x j
          = ∑ j ∈ P, x j + ∑ j ∈ T \ P, x j := add_comm _ _
      rw [hcomm1, hcomm2]
      exact le_trans (le_abs_self _) hblock
    -- Total signed sum is zero.
    have htotal : ∑ j ∈ T, (trenorm T y j - trenorm T x j) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ j ∈ T, trenorm T y j = 1 := by
        simp only [trenorm]
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hSppos)
      have h2 : ∑ j ∈ T, trenorm T x j = 1 := by
        simp only [trenorm]
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hSpos)
      rw [h1, h2, sub_self]
    -- Split the L1 sum over `P` and its complement.
    have hsplit_abs := Finset.sum_sdiff hPsub
      (f := fun j => |trenorm T y j - trenorm T x j|)
    have hsplit := Finset.sum_sdiff hPsub
      (f := fun j => trenorm T y j - trenorm T x j)
    have habsP : ∑ j ∈ P, |trenorm T y j - trenorm T x j|
        = ∑ j ∈ P, (trenorm T y j - trenorm T x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjP : trenorm T x j < trenorm T y j := by
        have := Finset.mem_filter.mp hj
        exact this.2
      exact abs_of_pos (sub_pos.mpr hjP)
    have habsC : ∑ j ∈ T \ P, |trenorm T y j - trenorm T x j|
        = - ∑ j ∈ T \ P, (trenorm T y j - trenorm T x j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjT : j ∈ T := Finset.sdiff_subset hj
      have hjP : j ∉ P := (Finset.mem_sdiff.mp hj).2
      have hle : trenorm T y j - trenorm T x j ≤ 0 := by
        by_contra hcon
        push Not at hcon
        apply hjP
        rw [hP_def, Finset.mem_filter]
        exact ⟨hjT, by linarith⟩
      rw [abs_of_nonpos hle]
    linarith [hpos, htotal, hsplit_abs, hsplit, habsP, habsC]

/-- (3) Ratio form: `a / b ≤ ((1 + eta0) / (1 - eta0)) ^ 2` implies
`eta b a ≤ eta0`.  Sufficient-only; no necessity is claimed. -/
theorem eta_le_of_ratio_le {b a eta0 : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (he0 : 0 ≤ eta0) (he1 : eta0 < 1)
    (h : a / b ≤ ((1 + eta0) / (1 - eta0)) ^ 2) :
    eta b a ≤ eta0 := by
  set u := Real.sqrt b with hu_def
  set v := Real.sqrt a with hv_def
  have hu : 0 < u := Real.sqrt_pos.mpr hb
  have hv : 0 < v := Real.sqrt_pos.mpr (lt_of_lt_of_le hb hba)
  have hsqrt : Real.sqrt (a / b) ≤ (1 + eta0) / (1 - eta0) := by
    have hle := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))] at hle
  have hvu : v / u ≤ (1 + eta0) / (1 - eta0) := by
    rwa [Real.sqrt_div (le_trans hb.le hba)] at hsqrt
  have hcross : v * (1 - eta0) ≤ u * (1 + eta0) := by
    have hle := (div_le_div_iff₀ hu (by linarith : (0:ℝ) < 1 - eta0)).mp hvu
    nlinarith [hle]
  show (v - u) / (v + u) ≤ eta0
  rw [div_le_iff₀ (add_pos hv hu)]
  have hexp : eta0 * (v + u) = v * eta0 + u * eta0 := by ring
  rw [hexp]
  nlinarith [hcross]

/-- Numeric corollary (sufficient-only): `a / b ≤ 1.0011640770` implies
`eta b a ≤ 2.9085e-4`.  No necessity/iff for any consumer is claimed. -/
theorem eta_le_of_ratio_le_numeric {b a : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (h : a / b ≤ 1.0011640770) :
    eta b a ≤ 0.00029085 := by
  apply eta_le_of_ratio_le hb hba (by norm_num) (by norm_num)
  refine le_trans h ?_
  norm_num

end AsymmetricTrenormEta
