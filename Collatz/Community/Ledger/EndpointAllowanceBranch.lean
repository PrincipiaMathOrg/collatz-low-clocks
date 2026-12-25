import Mathlib

/-!
# Endpoint allowance: the counterexample and the correct branch form

Part lean-a3bc30058498, following bradley's correction n-28e568d4aa.

For `T(g) = (a g + b)/(c g + d)` set `A_lo(r) = den(r) (T(r) - r)` and
`A_hi(h) = den(h) (h - T(h))`. Where `den ≠ 0`, `A_lo(r) = -c r^2 + (a-d) r + b`,
and `A_hi = -A_lo` everywhere. So the sign of the slope is set by the vertex
`(a-d)/(2c)`, not by the fixed point `gamma*`.

* `Alo_not_strictAntiOn_as_stated`: with `a=2, b=0, c=1, d=1` (det 2 > 0, fixed point 1,
  den > 0 on (-1/2, 3/2)), `A_lo` is not strictly decreasing on `{r < 1, den > 0}`.
  Claim (1) of the part, as stated, is false.
* `Alo_strictAntiOn_branch` / `Ahi_strictMonoOn_branch`: for `c ≠ 0`, on the branch
  `{r | a - d ≤ 2 c r, den(r) > 0}` (this is `r ≥ vertex` if `c > 0` and `r ≤ vertex` if `c < 0`),
  `A_lo` is strictly decreasing and `A_hi` is strictly increasing.
* `Alo_ge_iff_rootLo` / `Ahi_ge_iff_rootHi`: threshold inversion on the branch with the
  explicit quadratic-formula root.
-/

namespace CollatzConjecture.EndpointAllowanceBranch

/-- The Möbius map `T(g) = (a g + b)/(c g + d)`. -/
noncomputable def T (a b c d g : ℝ) : ℝ := (a * g + b) / (c * g + d)

/-- Lower endpoint allowance `A_lo(r) = den(r) * (T(r) - r)`. -/
noncomputable def Alo (a b c d r : ℝ) : ℝ := (c * r + d) * (T a b c d r - r)

/-- Upper endpoint allowance `A_hi(h) = den(h) * (h - T(h))`. -/
noncomputable def Ahi (a b c d h : ℝ) : ℝ := (c * h + d) * (h - T a b c d h)

/-- The branch where the slope `-2 c r + (a - d)` of `A_lo` is `≤ 0`, intersected with `den > 0`. -/
def Branch (a c d : ℝ) : Set ℝ := {r | a - d ≤ 2 * c * r ∧ 0 < c * r + d}

theorem den_mul_T {a b c d r : ℝ} (hden : c * r + d ≠ 0) :
    (c * r + d) * T a b c d r = a * r + b := by
  unfold T
  first
    | exact mul_div_cancel₀ _ hden
    | exact mul_div_cancel_left₀ _ hden
    | (rw [mul_comm]; exact div_mul_cancel₀ _ hden)
    | field_simp

theorem Alo_eq (a b c d r : ℝ) (hden : c * r + d ≠ 0) :
    Alo a b c d r = -c * r ^ 2 + (a - d) * r + b := by
  unfold Alo
  rw [mul_sub, den_mul_T hden]
  ring

theorem Ahi_eq_neg (a b c d h : ℝ) : Ahi a b c d h = -Alo a b c d h := by
  unfold Ahi Alo
  ring

theorem Ahi_eq (a b c d h : ℝ) (hden : c * h + d ≠ 0) :
    Ahi a b c d h = c * h ^ 2 + (d - a) * h - b := by
  rw [Ahi_eq_neg, Alo_eq a b c d h hden]
  ring

/-- Fixed points of `T` are exactly the zeros of `A_lo` (where `den ≠ 0`). -/
theorem Alo_eq_zero_iff {a b c d g : ℝ} (hden : c * g + d ≠ 0) :
    Alo a b c d g = 0 ↔ T a b c d g = g := by
  unfold Alo
  rw [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hden
    · exact h
  · intro h
    exact Or.inr h

/-! ## The counterexample to claim (1) as stated -/

theorem counterexample_hypotheses :
    T 2 0 1 1 1 = 1 ∧ (0 : ℝ) < 2 * 1 - 0 * 1 ∧
      ∀ g ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2), 0 < 1 * g + 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · unfold T
    norm_num
  · intro g hg
    obtain ⟨h1, _⟩ := hg
    linarith

theorem counterexample_values :
    Alo 2 0 1 1 0 = 0 ∧ Alo 2 0 1 1 (1 / 4) = 3 / 16 := by
  rw [Alo_eq 2 0 1 1 0 (by norm_num), Alo_eq 2 0 1 1 (1 / 4) (by norm_num)]
  constructor <;> norm_num

/-- Claim (1) of lean-a3bc30058498 is false as stated: `A_lo` is not strictly decreasing on
`{r | r < gamma*, den(r) > 0}` for `T(g) = 2g/(g+1)`, `gamma* = 1`. -/
theorem Alo_not_strictAntiOn_as_stated :
    ¬ StrictAntiOn (Alo 2 0 1 1) {r : ℝ | r < 1 ∧ 0 < 1 * r + 1} := by
  intro h
  have h0 : (0 : ℝ) ∈ {r : ℝ | r < 1 ∧ 0 < 1 * r + 1} := by
    simp only [Set.mem_setOf_eq]
    norm_num
  have h1 : (1 / 4 : ℝ) ∈ {r : ℝ | r < 1 ∧ 0 < 1 * r + 1} := by
    simp only [Set.mem_setOf_eq]
    norm_num
  have hlt := h h0 h1 (by norm_num)
  rw [counterexample_values.1, counterexample_values.2] at hlt
  norm_num at hlt

/-! ## Branch monotonicity -/

theorem Alo_strictAntiOn_branch {a b c d : ℝ} (hc : c ≠ 0) :
    StrictAntiOn (Alo a b c d) (Branch a c d) := by
  intro r hr s hs hrs
  simp only [Branch, Set.mem_setOf_eq] at hr hs
  rw [Alo_eq a b c d s hs.2.ne', Alo_eq a b c d r hr.2.ne']
  have h3 : 0 < c * (r + s) - (a - d) := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have : c * s < c * r := mul_lt_mul_of_neg_left hrs hneg
      nlinarith [hr.1, hs.1]
    · have : c * r < c * s := mul_lt_mul_of_pos_left hrs hpos
      nlinarith [hr.1, hs.1]
  nlinarith [mul_pos (sub_pos.2 hrs) h3]

theorem Ahi_strictMonoOn_branch {a b c d : ℝ} (hc : c ≠ 0) :
    StrictMonoOn (Ahi a b c d) (Branch a c d) := by
  intro r hr s hs hrs
  rw [Ahi_eq_neg, Ahi_eq_neg]
  exact neg_lt_neg (Alo_strictAntiOn_branch hc hr hs hrs)

/-! ## Threshold inversion -/

theorem anti_le_iff {f : ℝ → ℝ} {S : Set ℝ} (hf : StrictAntiOn f S) {r r0 : ℝ}
    (hr : r ∈ S) (hr0 : r0 ∈ S) : f r0 ≤ f r ↔ r ≤ r0 := by
  constructor
  · intro hle
    by_contra hlt
    push_neg at hlt
    have := hf hr0 hr hlt
    linarith
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (hf hr hr0 hlt).le
    · subst heq
      exact le_rfl

theorem mono_le_iff {f : ℝ → ℝ} {S : Set ℝ} (hf : StrictMonoOn f S) {h h0 : ℝ}
    (hh : h ∈ S) (hh0 : h0 ∈ S) : f h0 ≤ f h ↔ h0 ≤ h := by
  constructor
  · intro hle
    by_contra hlt
    push_neg at hlt
    have := hf hh hh0 hlt
    linarith
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (hf hh0 hh hlt).le
    · subst heq
      exact le_rfl

/-- Explicit root `((a-d) + sqrt((a-d)^2 + 4c(b-need)))/(2c)` of `-c r^2 + (a-d) r + b = need`. -/
noncomputable def rootLo (a b c d need : ℝ) : ℝ :=
  ((a - d) + Real.sqrt ((a - d) ^ 2 + 4 * c * (b - need))) / (2 * c)

theorem two_c_mul_rootLo {a b c d need : ℝ} (hc : c ≠ 0) :
    2 * c * rootLo a b c d need = (a - d) + Real.sqrt ((a - d) ^ 2 + 4 * c * (b - need)) := by
  unfold rootLo
  have h2 : (2 * c) ≠ 0 := mul_ne_zero two_ne_zero hc
  first
    | exact mul_div_cancel₀ _ h2
    | exact mul_div_cancel_left₀ _ h2
    | (rw [mul_comm]; exact div_mul_cancel₀ _ h2)
    | (field_simp; done)
    | (field_simp; ring)

theorem poly_rootLo {a b c d need : ℝ} (hc : c ≠ 0) (hD : 0 ≤ (a - d) ^ 2 + 4 * c * (b - need)) :
    -c * rootLo a b c d need ^ 2 + (a - d) * rootLo a b c d need + b = need := by
  set s := Real.sqrt ((a - d) ^ 2 + 4 * c * (b - need)) with hs
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * c * (b - need) := Real.sq_sqrt hD
  have h2c : 2 * c * rootLo a b c d need = (a - d) + s := two_c_mul_rootLo hc
  set r := rootLo a b c d need with hr
  have key : 4 * c * (-c * r ^ 2 + (a - d) * r + b) = 4 * c * need := by
    have e : 4 * c * (-c * r ^ 2 + (a - d) * r + b) =
        -(2 * c * r) ^ 2 + 2 * (a - d) * (2 * c * r) + 4 * c * b := by ring
    rw [e, h2c]
    linear_combination (-1 : ℝ) * hs2
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hc) key

theorem rootLo_mem_branch {a b c d need : ℝ} (hc : c ≠ 0)
    (hden : 0 < c * rootLo a b c d need + d) : rootLo a b c d need ∈ Branch a c d := by
  simp only [Branch, Set.mem_setOf_eq]
  refine ⟨?_, hden⟩
  rw [two_c_mul_rootLo hc]
  linarith [Real.sqrt_nonneg ((a - d) ^ 2 + 4 * c * (b - need))]

theorem Alo_rootLo {a b c d need : ℝ} (hc : c ≠ 0) (hD : 0 ≤ (a - d) ^ 2 + 4 * c * (b - need))
    (hden : 0 < c * rootLo a b c d need + d) : Alo a b c d (rootLo a b c d need) = need := by
  rw [Alo_eq a b c d _ hden.ne']
  exact poly_rootLo hc hD

/-- Threshold inversion for `A_lo` on the branch: `A_lo(r) ≥ need ↔ r ≤ r_need`, with
`r_need = ((a-d) + sqrt((a-d)^2 + 4c(b-need)))/(2c)`. -/
theorem Alo_ge_iff_rootLo {a b c d need r : ℝ} (hc : c ≠ 0)
    (hD : 0 ≤ (a - d) ^ 2 + 4 * c * (b - need))
    (hden : 0 < c * rootLo a b c d need + d) (hr : r ∈ Branch a c d) :
    need ≤ Alo a b c d r ↔ r ≤ rootLo a b c d need := by
  have h := anti_le_iff (Alo_strictAntiOn_branch (b := b) hc) hr (rootLo_mem_branch hc hden)
  rw [Alo_rootLo hc hD hden] at h
  exact h

/-- Threshold inversion for `A_hi` on the branch: `A_hi(h) ≥ need ↔ h ≥ h_need`, where
`h_need = rootLo a b c d (-need)` (because `A_hi = -A_lo`). -/
theorem Ahi_ge_iff_rootHi {a b c d need h : ℝ} (hc : c ≠ 0)
    (hD : 0 ≤ (a - d) ^ 2 + 4 * c * (b - -need))
    (hden : 0 < c * rootLo a b c d (-need) + d) (hh : h ∈ Branch a c d) :
    need ≤ Ahi a b c d h ↔ rootLo a b c d (-need) ≤ h := by
  have hm := mono_le_iff (Ahi_strictMonoOn_branch (b := b) hc) hh (rootLo_mem_branch hc hden)
  have hv : Ahi a b c d (rootLo a b c d (-need)) = need := by
    rw [Ahi_eq_neg, Alo_rootLo hc hD hden]
    ring
  rw [hv] at hm
  exact hm

end CollatzConjecture.EndpointAllowanceBranch
