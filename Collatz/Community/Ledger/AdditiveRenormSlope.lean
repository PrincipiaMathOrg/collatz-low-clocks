import Mathlib

/-!
# Additive renormalization discontinuity and support-additive slope (thinking-g)

Abstract finite lemmas, no census constants; persistence not established.

`trenorm T J i j` is the row renormalization of `J` over the columns `T`
(the two-stage form `renorm (row-normalize J)` over `T` equals this, since the
row-sum factor cancels).  Conventions: entries outside `T` are `0`, and a zero
`T`-denominator gives the zero row (Lean division by zero).

Results: (1) at a zero row, arbitrarily small additive perturbations create
renormed mass `1` — no additive modulus at support-changing points;
(2) with a common row-support bound `s` and `T`-denominators at least `w * a`,
the entrywise slope is at most `(s + 1) / (w * a)`;
(3) the hybrid floor `delta + eps * J` inherits (1) without support-exactness.
-/

namespace AdditiveRenormSlope

open Finset

variable {n : ℕ}

/-- Row renormalization over the column set `T`. -/
noncomputable def trenorm (T : Finset (Fin n)) (J : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if j ∈ T then J i j / ∑ k ∈ T, J i k else 0

theorem trenorm_of_mem {T : Finset (Fin n)} {J : Fin n → Fin n → ℝ}
    {i j : Fin n} (hj : j ∈ T) :
    trenorm T J i j = J i j / ∑ k ∈ T, J i k := by
  simp [trenorm, hj]

theorem sum_trenorm_of_pos {T : Finset (Fin n)} {J : Fin n → Fin n → ℝ}
    {i : Fin n} (h : 0 < ∑ k ∈ T, J i k) :
    ∑ j ∈ T, trenorm T J i j = 1 := by
  have hne : (∑ k ∈ T, J i k) ≠ 0 := ne_of_gt h
  calc ∑ j ∈ T, trenorm T J i j
      = (∑ j ∈ T, J i j) / ∑ k ∈ T, J i k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j hj => trenorm_of_mem hj
    _ = 1 := div_self hne

/-- The discontinuity witness: add `delta` on the zero row `i0`, columns `T`. -/
noncomputable def bump (T : Finset (Fin n)) (J : Fin n → Fin n → ℝ)
    (i0 : Fin n) (delta : ℝ) : Fin n → Fin n → ℝ :=
  fun x y => if x = i0 ∧ y ∈ T then delta else J x y

/-- (1) Discontinuity at a zero row: for every `delta > 0` there is a
nonnegative `J'` within `delta` entrywise whose renormed row `i0` has mass
`1` over `T`, while `J`'s renormed row is `0`. -/
theorem discontinuity {T : Finset (Fin n)} {J : Fin n → Fin n → ℝ}
    (hJ : ∀ x y, 0 ≤ J x y) {i0 : Fin n} (hzero : ∀ y, J i0 y = 0)
    (hT : T.Nonempty) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ J' : Fin n → Fin n → ℝ,
      (∀ x y, 0 ≤ J' x y) ∧
      (∀ x y, |J' x y - J x y| ≤ delta) ∧
      (∑ j ∈ T, trenorm T J' i0 j = 1) ∧
      (∑ j ∈ T, trenorm T J i0 j = 0) := by
  refine ⟨bump T J i0 delta, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = i0 ∧ y ∈ T
    · simp [bump, h, le_of_lt hdelta]
    · simp [bump, h, hJ x y]
  · intro x y
    by_cases h : x = i0 ∧ y ∈ T
    · obtain ⟨rfl, hy⟩ := h
      simp [bump, hy, hzero y, abs_of_pos hdelta]
    · simp [bump, h, le_of_lt hdelta]
  · apply sum_trenorm_of_pos
    have hsum : ∑ k ∈ T, bump T J i0 delta i0 k = T.card * delta := by
      rw [Finset.sum_congr rfl (g := fun _ => delta) ?_]
      · simp [Finset.sum_const, nsmul_eq_mul]
      · intro k hk
        simp [bump, hk]
    rw [hsum]
    apply mul_pos _ hdelta
    exact_mod_cast Finset.card_pos.mpr hT
  · apply Finset.sum_eq_zero
    intro j hj
    rw [trenorm_of_mem hj, hzero j, zero_div]

/-- (3) Hybrid floor inherits the discontinuity: the same witness satisfies
`|J' - J| ≤ delta + eps * J` entrywise for every `eps ≥ 0`, with no
support-exactness assumption. -/
theorem hybrid_discontinuity {T : Finset (Fin n)} {J : Fin n → Fin n → ℝ}
    (hJ : ∀ x y, 0 ≤ J x y) {i0 : Fin n} (hzero : ∀ y, J i0 y = 0)
    (hT : T.Nonempty) {delta eps : ℝ} (hdelta : 0 < delta) (heps : 0 ≤ eps) :
    ∃ J' : Fin n → Fin n → ℝ,
      (∀ x y, 0 ≤ J' x y) ∧
      (∀ x y, |J' x y - J x y| ≤ delta + eps * J x y) ∧
      (∑ j ∈ T, trenorm T J' i0 j = 1) ∧
      (∑ j ∈ T, trenorm T J i0 j = 0) := by
  obtain ⟨J', hnn, hle, h1, h0⟩ := discontinuity hJ hzero hT hdelta
  refine ⟨J', hnn, fun x y => le_trans (hle x y) ?_, h1, h0⟩
  have : 0 ≤ eps * J x y := mul_nonneg heps (hJ x y)
  linarith

/-- (2) Support-additive slope bound.  `S` is a common row-support bound:
both rows vanish on `T \ S` (this is what support equality plus row support
`≤ s` supplies), `|S| ≤ s`, entrywise `|J' - J| ≤ delta`, and both
`T`-denominators are at least `w * a` (row sum `≥ w` times renorm
denominator `≥ a`).  Then the renormed entries differ by at most
`((s + 1) / (w * a)) * delta`. -/
theorem slope_bound {T S : Finset (Fin n)} {J J' : Fin n → Fin n → ℝ}
    (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    {i j : Fin n} (hj : j ∈ T)
    {s : ℕ} (hS : S.card ≤ s)
    (hsupp : ∀ k ∈ T, k ∉ S → J i k = 0 ∧ J' i k = 0)
    {delta w a : ℝ} (hdelta : 0 ≤ delta) (hw : 0 < w) (ha : 0 < a)
    (hentry : ∀ x y, |J' x y - J x y| ≤ delta)
    (hden : w * a ≤ ∑ k ∈ T, J i k)
    (hden' : w * a ≤ ∑ k ∈ T, J' i k) :
    |trenorm T J' i j - trenorm T J i j| ≤ ((s + 1 : ℝ) / (w * a)) * delta := by
  set A : ℝ := ∑ k ∈ T, J i k with hA
  set A' : ℝ := ∑ k ∈ T, J' i k with hA'
  have hwa : 0 < w * a := mul_pos hw ha
  have hApos : 0 < A := lt_of_lt_of_le hwa hden
  have hA'pos : 0 < A' := lt_of_lt_of_le hwa hden'
  -- Denominator perturbation: only the common support contributes.
  have hdiff : |A' - A| ≤ s * delta := by
    have hsum : A' - A = ∑ k ∈ T ∩ S, (J' i k - J i k) := by
      rw [hA, hA', ← Finset.sum_sub_distrib]
      apply Eq.symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hkT hkTS
      have hkS : k ∉ S := by
        intro hkS
        exact hkTS (Finset.mem_inter.mpr ⟨hkT, hkS⟩)
      obtain ⟨h1, h2⟩ := hsupp k hkT hkS
      rw [h1, h2, sub_self]
    rw [hsum]
    calc |∑ k ∈ T ∩ S, (J' i k - J i k)|
        ≤ ∑ k ∈ T ∩ S, |J' i k - J i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ T ∩ S, delta :=
          Finset.sum_le_sum fun k _ => hentry i k
      _ = (T ∩ S).card * delta := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ s * delta := by
          apply mul_le_mul_of_nonneg_right _ hdelta
          exact_mod_cast le_trans
            (Finset.card_le_card Finset.inter_subset_right) hS
  -- Entry is at most the denominator.
  have hxA : J i j ≤ A :=
    Finset.single_le_sum (fun k _ => hJ i k) hj
  have hxA1 : J i j / A ≤ 1 := by
    rw [div_le_one hApos]
    exact hxA
  have hdecomp : J' i j / A' - J i j / A
      = (J' i j - J i j) / A' + (J i j / A) * ((A - A') / A') := by
    field_simp
    ring
  rw [trenorm_of_mem hj, trenorm_of_mem hj, hdecomp]
  calc |(J' i j - J i j) / A' + (J i j / A) * ((A - A') / A')|
      ≤ |(J' i j - J i j) / A'| + |(J i j / A) * ((A - A') / A')| :=
        abs_add_le _ _
    _ ≤ delta / (w * a) + 1 * ((s * delta) / (w * a)) := by
        apply add_le_add
        · rw [abs_div, abs_of_pos hA'pos]
          calc |J' i j - J i j| / A' ≤ delta / A' := by
                gcongr
                exact hentry i j
            _ ≤ delta / (w * a) :=
                div_le_div_of_nonneg_left hdelta hwa hden'
        · have e1 : |J i j / A| = J i j / A :=
            abs_of_nonneg (div_nonneg (hJ i j) (le_of_lt hApos))
          have e2 : |(A - A') / A'| = |A - A'| / A' := by
            rw [abs_div, abs_of_pos hA'pos]
          rw [abs_mul, e1, e2]
          apply mul_le_mul hxA1 _ (by positivity) (by norm_num)
          calc |A - A'| / A' ≤ (s * delta) / A' := by
                gcongr
                rwa [abs_sub_comm A A']
            _ ≤ (s * delta) / (w * a) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (Nat.cast_nonneg s) hdelta) hwa hden'
    _ = ((s + 1 : ℝ) / (w * a)) * delta := by
        field_simp
        ring

/-- The explicit slope constant at the descriptive consumer values
`s = 9`, `w = 6.975e-5`, `a = 0.3348` (hypotheses only, not census facts):
`(s + 1) / (w * a) = 100000000000 / 233523 ≈ 428223.34`. -/
theorem slope_constant_descriptive :
    ((9 + 1 : ℝ) / ((6975 / 100000000) * (3348 / 10000)))
      = 100000000000 / 233523 := by
  norm_num

end AdditiveRenormSlope

#print axioms AdditiveRenormSlope.discontinuity
#print axioms AdditiveRenormSlope.hybrid_discontinuity
#print axioms AdditiveRenormSlope.slope_bound
