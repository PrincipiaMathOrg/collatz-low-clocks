import Mathlib

/-! # Truncating small translations on a positive affine circuit -/

namespace CollatzConjecture

open scoped BigOperators

/-- Normalize a perturbed positive affine path by the actual height at each
    cut. Positive translations can only reduce the normalized multiplier. -/
theorem positiveAffinePath_normalized_error_le
    (n : ℕ) (z err slope omitted : ℕ → ℝ)
    (hz : ∀ i, 0 < z i)
    (hs : ∀ i < n, 0 ≤ slope i)
    (ho : ∀ i < n, 0 ≤ omitted i)
    (hpath : ∀ i < n, slope i * z i ≤ z (i + 1))
    (herr : ∀ i < n, err (i + 1) = slope i * err i + omitted i) :
    err n / z n ≤
      (∏ i ∈ Finset.range n, slope i) * (err 0 / z n) +
        ∑ i ∈ Finset.range n, omitted i / z (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := ∏ i ∈ Finset.range n, slope i
    let S := ∑ i ∈ Finset.range n, omitted i / z (i + 1)
    let a := slope n * z n / z (n + 1)
    have ha₀ : 0 ≤ a := div_nonneg (mul_nonneg (hs n (by omega)) (hz n).le) (hz _).le
    have ha₁ : a ≤ 1 := (div_le_one (hz _)).2 (hpath n (by omega))
    have hS : 0 ≤ S := by
      apply Finset.sum_nonneg
      intro i hi
      exact div_nonneg (ho i (by have := Finset.mem_range.mp hi; omega)) (hz _).le
    have hprev : err n / z n ≤ p * (err 0 / z n) + S :=
      ih (fun i hi => hs i (by omega)) (fun i hi => ho i (by omega))
        (fun i hi => hpath i (by omega)) (fun i hi => herr i (by omega))
    have hnext : err (n + 1) / z (n + 1) =
        a * (err n / z n) + omitted n / z (n + 1) := by
      rw [herr n (by omega)]
      dsimp only [a]
      field_simp [(hz n).ne', (hz (n + 1)).ne']
    calc
      _ = a * (err n / z n) + omitted n / z (n + 1) := hnext
      _ ≤ a * (p * (err 0 / z n) + S) + omitted n / z (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hprev ha₀) le_rfl
      _ = (p * slope n) * (err 0 / z (n + 1)) + a * S + omitted n / z (n + 1) := by
        dsimp only [a]
        field_simp [(hz n).ne', (hz (n + 1)).ne']
      _ ≤ (p * slope n) * (err 0 / z (n + 1)) + S + omitted n / z (n + 1) := by
        have hsmall : a * S ≤ S := mul_le_of_le_one_left hS ha₁
        linarith only [hsmall]
      _ = _ := by rw [Finset.prod_range_succ, Finset.sum_range_succ]; dsimp only [p, S]; ring

/-- The relative error at a cyclic cut is bounded by the sum of omitted
    normalized translations after multiplication by the full closing defect. -/
theorem positiveAffineCycle_normalized_error_le
    (n : ℕ) (z err slope omitted : ℕ → ℝ)
    (hz : ∀ i, 0 < z i)
    (hs : ∀ i < n, 0 ≤ slope i)
    (ho : ∀ i < n, 0 ≤ omitted i)
    (hpath : ∀ i < n, slope i * z i ≤ z (i + 1))
    (herr : ∀ i < n, err (i + 1) = slope i * err i + omitted i)
    (hzend : z n = z 0) (herrend : err n = err 0) :
    (1 - ∏ i ∈ Finset.range n, slope i) * (err 0 / z 0) ≤
      ∑ i ∈ Finset.range n, omitted i / z (i + 1) := by
  have h := positiveAffinePath_normalized_error_le n z err slope omitted hz hs ho hpath herr
  rw [hzend, herrend] at h
  rw [sub_mul, one_mul]
  linarith only [h]

/-- A subunit positive omission leaves the original integer exactly the
    ceiling of the retained affine return. -/
theorem ceil_of_retainedAffineReturn {x : ℝ} {a : ℤ}
    (hle : x ≤ (a : ℝ)) (hlt : (a : ℝ) - 1 < x) : ⌈x⌉ = a := by
  apply le_antisymm (Int.ceil_le.mpr hle)
  by_contra! h
  have hgap : ⌈x⌉ ≤ a - 1 := by omega
  have hgapR : (⌈x⌉ : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast hgap
  exact (not_lt_of_ge ((Int.le_ceil x).trans hgapR)) hlt

/-- With a relative error below `1 / (a + 1)`, deleting positive translations
preserves a unique integer minimum `a` among the retained phases. -/
theorem positiveAffineCycle_retained_unique_min {ι : Type*} (z : ι → ℕ) (y : ι → ℝ)
    {i : ι} {δ : ℝ} (hδ : 0 ≤ δ) (hthin : δ * ((z i : ℝ) + 1) < 1)
    (hmin : ∀ j, j ≠ i → z i < z j) (hupper : y i ≤ z i)
    (hlower : ∀ j, (1 - δ) * (z j : ℝ) ≤ y j) :
    ⌈y i⌉ = (z i : ℤ) ∧ ∀ j, j ≠ i → y i < y j := by
  have hz : 0 ≤ (z i : ℝ) := by positivity
  have hmul := mul_nonneg hδ hz
  have hpos : 0 ≤ 1 - δ := by nlinarith only [hthin, hmul]
  constructor
  · apply ceil_of_retainedAffineReturn (by exact_mod_cast hupper)
    have hy := hlower i
    push_cast
    nlinarith only [hy, hthin, hδ]
  · intro j hji
    have hj : (z i : ℝ) + 1 ≤ (z j : ℝ) := by exact_mod_cast hmin j hji
    have hmono := mul_le_mul_of_nonneg_left hj hpos
    have hy := hlower j
    nlinarith only [hupper, hthin, hy, hmono]

/-- A symmetry preserving all retained values must fix the original minimum. -/
theorem positiveAffineCycle_retained_symmetry_fixes_min {ι : Type*} {i : ι}
    {y : ι → ℝ} {σ : ι → ι} (hmin : ∀ j, j ≠ i → y i < y j)
    (hσ : ∀ j, y (σ j) = y j) : σ i = i := by
  by_contra h
  exact (ne_of_gt (hmin (σ i) h)) (hσ i)

/-- A loose relative envelope suffices to recover an exact phase when the
end congruences have combined modulus bigger than the candidate interval. -/
theorem positiveAffineCycle_phase_eq_end_residue {z A r M : ℕ} {y δ : ℝ}
    (hδ : δ ≤ 1 / 2) (hlower : (1 - δ) * (z : ℝ) ≤ y) (hsmall : y ≤ A)
    (hM : 2 * A < M) (hres : z ≡ r [MOD M]) : z = r % M := by
  have hz : 0 ≤ (z : ℝ) := by positivity
  have hscaled : (1 / 2 : ℝ) * (z : ℝ) ≤ (1 - δ) * (z : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hδ]) hz
  have hle : (z : ℝ) ≤ 2 * (A : ℝ) := by linarith only [hscaled, hlower, hsmall]
  have hzM : z < M := (show z ≤ 2 * A by exact_mod_cast hle).trans_lt hM
  change z % M = r % M at hres
  simpa only [Nat.mod_eq_of_lt hzM] using hres

/-- For equal grades and equal height drops, incoming congruence forces a
corresponding spacing between the two affine translations. -/
theorem positiveAffineCycle_bridge_sameDrop_spacing {x₁ x₂ M : ℕ} {y₁ y₂ ρ : ℝ}
    (hρ : ρ ≤ 1) (horder : x₁ < x₂) (hres : x₁ ≡ x₂ [MOD M])
    (hdrop : (x₁ : ℝ) - y₁ = (x₂ : ℝ) - y₂) :
    (1 - ρ) * (M : ℝ) ≤ (y₂ - ρ * (x₂ : ℝ)) - (y₁ - ρ * (x₁ : ℝ)) := by
  have hnat := Nat.le_of_dvd (Nat.sub_pos_of_lt horder) ((Nat.modEq_iff_dvd' horder.le).mp hres)
  have hgap : (M : ℝ) ≤ (x₂ : ℝ) - (x₁ : ℝ) := by
    have hcast : (M : ℝ) ≤ ((x₂ - x₁ : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub horder.le] at hcast
  calc
    _ ≤ (1 - ρ) * ((x₂ : ℝ) - (x₁ : ℝ)) := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hρ)
    _ = _ := by linarith only [hdrop]

/-- Several equally spaced nonnegative translations spend a triangular
part of the available route correction. -/
theorem positiveAffineCycle_bridge_spacing_sum (k : ℕ) (u : ℕ → ℝ) {g : ℝ}
    (h0 : 0 ≤ u 0) (hstep : ∀ j, j + 1 < k → u j + g ≤ u (j + 1)) :
    g * (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ ∑ j ∈ Finset.range k, u j := by
  have hpoint (j : ℕ) (hj : j < k) : g * (j : ℝ) ≤ u j := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [Nat.cast_succ]
      have hprev := ih (by omega)
      have hnext := hstep j hj
      nlinarith only [hprev, hnext]
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, g * (j : ℝ)) =
      g * (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← hsum]
  exact Finset.sum_le_sum (fun j hj => hpoint j (Finset.mem_range.mp hj))

/-- The residual correction budget bounds the allowed drop of an affine
stretch from above a cutoff to at most that cutoff. -/
theorem positiveAffineCycle_bridge_drop_interval {x y H defect B lo : ℝ}
    (hdefect : 0 < defect) (hbound : defect < 1) (hx : H < x) (hy : y ≤ H)
    (hlo : lo ≤ y - (1 - defect) * x) (hbudget : y - (1 - defect) * x ≤ H * B) :
    defect * H - H * B < x - y ∧ x - y ≤ (defect * H - lo) / (1 - defect) := by
  have he₁ := mul_lt_mul_of_pos_left hx hdefect
  have he₂ := mul_le_mul_of_nonneg_left hy hdefect.le
  refine ⟨by linarith only [he₁, hbudget], ?_⟩
  apply (le_div_iff₀ (sub_pos.mpr hbound)).mpr
  linarith only [hlo, he₂]

/-- Each direction of comparison between two cuts uses the omitted mass on
    the corresponding arc. The arc through the closing cut uses periodicity. -/
theorem cyclicDifference_le_two_arc_sums (n : ℕ) (u w : ℕ → ℝ)
    (hstep : ∀ k < n, u (k + 1) - u k ≤ w k) (hclosed : u n = u 0)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (u j - u i ≤ (∑ k ∈ Finset.range j, w k) - ∑ k ∈ Finset.range i, w k) ∧
    (u i - u j ≤ (∑ k ∈ Finset.range n, w k) + (∑ k ∈ Finset.range i, w k) -
      ∑ k ∈ Finset.range j, w k) := by
  let W : ℕ → ℝ := fun a => ∑ k ∈ Finset.range a, w k
  have hpath {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : u b - u a ≤ W b - W a := by
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with he | hlt
      · subst a; simp
      · have hprev := ih (by omega) (by omega)
        have hnext := hstep b (by omega)
        rw [show W (b + 1) = W b + w b by exact Finset.sum_range_succ w b]
        linarith only [hprev, hnext]
  have hstart := hpath (Nat.zero_le i) (hij.trans hj)
  have hend := hpath hj (le_refl n)
  have hzero : W 0 = 0 := by simp [W]
  change (u j - u i ≤ W j - W i) ∧ (u i - u j ≤ W n + W i - W j)
  exact ⟨hpath hij hj, by linarith only [hstart, hend, hclosed, hzero]⟩

/-- Comparing two normalized errors removes the closing defect from the
    determinant bound. Only the total normalized omitted translation remains. -/
theorem positiveAffineCycle_retained_determinant_le
    (n : ℕ) (z err slope omitted : ℕ → ℝ)
    (hz : ∀ i, 0 < z i) (he : ∀ i < n, 0 ≤ err i)
    (ho : ∀ i < n, 0 ≤ omitted i)
    (hpath : ∀ i < n, slope i * z i ≤ z (i + 1))
    (herr : ∀ i < n, err (i + 1) = slope i * err i + omitted i)
    (hzend : z n = z 0) (herrend : err n = err 0)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |z i * (z j - err j) - z j * (z i - err i)| ≤
      (z i * z j) * ∑ k ∈ Finset.range n, omitted k / z (k + 1) := by
  let u : ℕ → ℝ := fun k => err k / z k
  let w : ℕ → ℝ := fun k => omitted k / z (k + 1)
  have hstep (k : ℕ) (hk : k < n) : u (k + 1) - u k ≤ w k := by
    have hdiff := mul_le_mul_of_nonneg_right (hpath k hk) (he k hk)
    have hsmall : slope k * err k / z (k + 1) ≤ err k / z k := by
      apply (div_le_div_iff₀ (hz _) (hz _)).2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hdiff
    dsimp [u, w]
    rw [herr k hk, add_div]
    linarith only [hsmall]
  have hnorm : u n = u 0 := by simp [u, hzend, herrend]
  have hsum {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
      (∑ k ∈ Finset.range a, w k) ≤ ∑ k ∈ Finset.range b, w k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    intro k hk _
    exact div_nonneg (ho k ((Finset.mem_range.mp hk).trans_le hb)) (hz _).le
  have hordered {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
      |u a - u b| ≤ ∑ k ∈ Finset.range n, w k := by
    have ⟨hf, hr⟩ := cyclicDifference_le_two_arc_sums n u w hstep hnorm hab hb
    have ha := hsum (Nat.zero_le a) (hab.trans hb)
    have hb' := hsum hb (le_refl n)
    have hab' := hsum hab hb
    simp only [Finset.range_zero, Finset.sum_empty] at ha
    exact abs_le.mpr ⟨by linarith only [hf, ha, hb'], by linarith only [hr, hab']⟩
  have hrel : |u i - u j| ≤ ∑ k ∈ Finset.range n, w k := by
    rcases le_total i j with hij | hji
    · exact hordered hij hj
    · rw [abs_sub_comm]
      exact hordered hji hi
  have halg : z i * (z j - err j) - z j * (z i - err i) =
      (z i * z j) * (u i - u j) := by
    dsimp [u]
    field_simp [(hz i).ne', (hz j).ne']
    ring
  rw [halg, abs_mul, abs_of_pos (mul_pos (hz i) (hz j))]
  exact mul_le_mul_of_nonneg_left hrel (mul_nonneg (hz i).le (hz j).le)

#print axioms positiveAffinePath_normalized_error_le
#print axioms positiveAffineCycle_normalized_error_le
#print axioms ceil_of_retainedAffineReturn
#print axioms positiveAffineCycle_retained_unique_min
#print axioms positiveAffineCycle_retained_symmetry_fixes_min
#print axioms positiveAffineCycle_phase_eq_end_residue
#print axioms positiveAffineCycle_bridge_sameDrop_spacing
#print axioms positiveAffineCycle_bridge_spacing_sum
#print axioms positiveAffineCycle_bridge_drop_interval
#print axioms cyclicDifference_le_two_arc_sums
#print axioms positiveAffineCycle_retained_determinant_le

end CollatzConjecture
