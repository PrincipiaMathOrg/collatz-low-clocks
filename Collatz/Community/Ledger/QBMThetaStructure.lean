import Mathlib

open Set

/-!
Q(B) scaled winning-c measure `M(theta)`: endpoint, total-variation,
Lipschitz and two-preimage structure.

The six-piece formula `A + B / theta` on `[1, 3/2)` is taken as the
definition here (the enumeration establishing that this formula is the
scaled winning-c measure is an explicit external input, not reproved).
We prove: join values, `M(1) = M(3/2)`, decrease/increase/decrease
branches, global min/max, breakpoint total variation `307/8748 =
2 * range`, Lipschitz constant `5963949/27688960`, and exactly two
preimages in `[1, 3/2)` for every generic `y` strictly between min and
max with `y ≠ M(1)`.

The identification of this `M` with the Q(B) winning-c measure, and every
link to `noDivergentOrbit`/`noNontrivialCycle`, remain unproved here.
-/

namespace QBMTheta

noncomputable def M (θ : ℝ) : ℝ :=
  if θ < 256 / 243 then 1 / 8 + (1328 / 19683) / θ
  else if θ < 2432 / 2187 then 1 / 4 + (-1264 / 19683) / θ
  else if θ < 66560 / 59049 then 3 / 8 + (-4000 / 19683) / θ
  else if θ < 32 / 27 then 7 / 16 + (-16160 / 59049) / θ
  else if θ < 74240 / 59049 then 3 / 16 + (1336 / 59049) / θ
  else 1 / 8 + (664 / 6561) / θ

theorem M_eq1 {θ : ℝ} (h : θ < 256 / 243) :
    M θ = 1 / 8 + (1328 / 19683) / θ := by
  unfold M; rw [if_pos h]

theorem M_eq2 {θ : ℝ} (h1 : 256 / 243 ≤ θ) (h2 : θ < 2432 / 2187) :
    M θ = 1 / 4 + (-1264 / 19683) / θ := by
  unfold M; rw [if_neg (not_lt.mpr h1), if_pos h2]

theorem M_eq3 {θ : ℝ} (h1 : 2432 / 2187 ≤ θ) (h2 : θ < 66560 / 59049) :
    M θ = 3 / 8 + (-4000 / 19683) / θ := by
  unfold M
  rw [if_neg (by linarith [h1]), if_neg (not_lt.mpr h1), if_pos h2]

theorem M_eq4 {θ : ℝ} (h1 : 66560 / 59049 ≤ θ) (h2 : θ < 32 / 27) :
    M θ = 7 / 16 + (-16160 / 59049) / θ := by
  unfold M
  rw [if_neg (by linarith [h1]), if_neg (by linarith [h1]),
    if_neg (not_lt.mpr h1), if_pos h2]

theorem M_eq5 {θ : ℝ} (h1 : 32 / 27 ≤ θ) (h2 : θ < 74240 / 59049) :
    M θ = 3 / 16 + (1336 / 59049) / θ := by
  unfold M
  rw [if_neg (by linarith [h1]), if_neg (by linarith [h1]),
    if_neg (by linarith [h1]), if_neg (not_lt.mpr h1), if_pos h2]

theorem M_eq6 {θ : ℝ} (h : 74240 / 59049 ≤ θ) :
    M θ = 1 / 8 + (664 / 6561) / θ := by
  unfold M
  rw [if_neg (by linarith [h]), if_neg (by linarith [h]),
    if_neg (by linarith [h]), if_neg (by linarith [h]),
    if_neg (not_lt.mpr h)]

/-- Closed-interval piece formulas (right endpoint by join continuity). -/
theorem M_formula1 {θ : ℝ} (hθ : θ ∈ Icc 1 (256 / 243)) :
    M θ = 1 / 8 + (1328 / 19683) / θ := by
  by_cases h : θ < 256 / 243
  · exact M_eq1 h
  · have : θ = 256 / 243 := le_antisymm hθ.2 (not_lt.mp h)
    subst this; norm_num [M]

theorem M_formula2 {θ : ℝ} (hθ : θ ∈ Icc (256 / 243) (2432 / 2187)) :
    M θ = 1 / 4 + (-1264 / 19683) / θ := by
  by_cases h : θ < 2432 / 2187
  · exact M_eq2 hθ.1 h
  · have : θ = 2432 / 2187 := le_antisymm hθ.2 (not_lt.mp h)
    subst this; norm_num [M]

theorem M_formula3 {θ : ℝ} (hθ : θ ∈ Icc (2432 / 2187) (66560 / 59049)) :
    M θ = 3 / 8 + (-4000 / 19683) / θ := by
  by_cases h : θ < 66560 / 59049
  · exact M_eq3 hθ.1 h
  · have : θ = 66560 / 59049 := le_antisymm hθ.2 (not_lt.mp h)
    subst this; norm_num [M]

theorem M_formula4 {θ : ℝ} (hθ : θ ∈ Icc (66560 / 59049) (32 / 27)) :
    M θ = 7 / 16 + (-16160 / 59049) / θ := by
  by_cases h : θ < 32 / 27
  · exact M_eq4 hθ.1 h
  · have : θ = 32 / 27 := le_antisymm hθ.2 (not_lt.mp h)
    subst this; norm_num [M]

theorem M_formula5 {θ : ℝ} (hθ : θ ∈ Icc (32 / 27) (74240 / 59049)) :
    M θ = 3 / 16 + (1336 / 59049) / θ := by
  by_cases h : θ < 74240 / 59049
  · exact M_eq5 hθ.1 h
  · have : θ = 74240 / 59049 := le_antisymm hθ.2 (not_lt.mp h)
    subst this; norm_num [M]

theorem M_formula6 {θ : ℝ} (hθ : θ ∈ Icc (74240 / 59049) (3 / 2)) :
    M θ = 1 / 8 + (664 / 6561) / θ :=
  M_eq6 hθ.1

theorem M_one : M 1 = 30307 / 157464 := by norm_num [M]
theorem M_join1 : M (256 / 243) = 245 / 1296 := by norm_num [M]
theorem M_join2 : M (2432 / 2187) = 263 / 1368 := by norm_num [M]
theorem M_join3 : M (66560 / 59049) = 81 / 416 := by norm_num [M]
theorem M_join4 : M (32 / 27) = 7229 / 34992 := by norm_num [M]
theorem M_join5 : M (74240 / 59049) = 1907 / 9280 := by norm_num [M]
theorem M_three_halves : M (3 / 2) = 30307 / 157464 := by norm_num [M]

theorem M_endpoint : M 1 = M (3 / 2) := by rw [M_one, M_three_halves]

/-- Slope signs of the six pieces: `-, +, +, +, -, -` for `-B/θ²`. -/
theorem slope_signs :
    (0:ℝ) < 1328 / 19683 ∧ (-1264 / 19683 : ℝ) < 0 ∧
    (-4000 / 19683 : ℝ) < 0 ∧ (-16160 / 59049 : ℝ) < 0 ∧
    (0:ℝ) < 1336 / 59049 ∧ (0:ℝ) < 664 / 6561 := by
  norm_num

private lemma strictMonoOn_affine_inv {A B a b : ℝ} (hB : B < 0) (ha : 0 < a) :
    StrictMonoOn (fun θ => A + B / θ) (Icc a b) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have heq : B / y - B / x = B * (x - y) / (x * y) := by
    field_simp
  have hpos : 0 < B * (x - y) / (x * y) :=
    div_pos (mul_pos_of_neg_of_neg hB (sub_neg.mpr hxy)) (mul_pos hx0 hy0)
  have hlt : B / x < B / y := by linarith [heq ▸ hpos]
  show A + B / x < A + B / y
  linarith [hlt]

private lemma strictAntiOn_affine_inv {A B a b : ℝ} (hB : 0 < B) (ha : 0 < a) :
    StrictAntiOn (fun θ => A + B / θ) (Icc a b) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have heq : B / y - B / x = B * (x - y) / (x * y) := by
    field_simp
  have hneg : B * (x - y) / (x * y) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hB (sub_neg.mpr hxy))
      (mul_pos hx0 hy0)
  have hlt : B / y < B / x := by linarith [heq ▸ hneg]
  show A + B / y < A + B / x
  linarith [hlt]

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Icc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, le_trans hxy.le hyb⟩ ⟨le_trans hx.1 hxy.le, hyb⟩ hxy
  · by_cases hxb : b ≤ x
    · exact h2 ⟨hxb, le_trans hxy.le hy.2⟩ ⟨le_trans hxb hxy.le, hy.2⟩ hxy
    · have hxlt : x < b := lt_of_not_ge hxb
      have hblt : b < y := lt_of_not_ge hyb
      exact lt_trans (h1 ⟨hx.1, hxlt.le⟩ ⟨hab, le_refl b⟩ hxlt)
        (h2 ⟨le_refl b, hbc⟩ ⟨hblt.le, hy.2⟩ hblt)

private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Icc a b)) (h2 : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, le_trans hxy.le hyb⟩ ⟨le_trans hx.1 hxy.le, hyb⟩ hxy
  · by_cases hxb : b ≤ x
    · exact h2 ⟨hxb, le_trans hxy.le hy.2⟩ ⟨le_trans hxb hxy.le, hy.2⟩ hxy
    · have hxlt : x < b := lt_of_not_ge hxb
      have hblt : b < y := lt_of_not_ge hyb
      exact lt_trans (h2 ⟨le_refl b, hbc⟩ ⟨hblt.le, hy.2⟩ hblt)
        (h1 ⟨hx.1, hxlt.le⟩ ⟨hab, le_refl b⟩ hxlt)

theorem M_strictAntiOn_branch1 : StrictAntiOn M (Icc 1 (256 / 243)) := by
  intro x hx y hy hxy
  rw [M_formula1 hx, M_formula1 hy]
  exact strictAntiOn_affine_inv (by norm_num) (by norm_num) hx hy hxy

theorem M_strictMonoOn_branch2 : StrictMonoOn M (Icc (256 / 243) (32 / 27)) := by
  apply strictMonoOn_Icc_union (b := 66560 / 59049) (by norm_num) (by norm_num)
  · apply strictMonoOn_Icc_union (b := 2432 / 2187) (by norm_num) (by norm_num)
    · intro x hx y hy hxy
      rw [M_formula2 hx, M_formula2 hy]
      exact strictMonoOn_affine_inv (by norm_num) (by norm_num) hx hy hxy
    · intro x hx y hy hxy
      rw [M_formula3 hx, M_formula3 hy]
      exact strictMonoOn_affine_inv (by norm_num) (by norm_num) hx hy hxy
  · intro x hx y hy hxy
    rw [M_formula4 hx, M_formula4 hy]
    exact strictMonoOn_affine_inv (by norm_num) (by norm_num) hx hy hxy

theorem M_strictAntiOn_branch3 : StrictAntiOn M (Icc (32 / 27) (3 / 2)) := by
  apply strictAntiOn_Icc_union (b := 74240 / 59049) (by norm_num) (by norm_num)
  · intro x hx y hy hxy
    rw [M_formula5 hx, M_formula5 hy]
    exact strictAntiOn_affine_inv (by norm_num) (by norm_num) hx hy hxy
  · intro x hx y hy hxy
    rw [M_formula6 hx, M_formula6 hy]
    exact strictAntiOn_affine_inv (by norm_num) (by norm_num) hx hy hxy

private lemma mono_le {f : ℝ → ℝ} {s : Set ℝ} (h : StrictMonoOn f s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) : f x ≤ f y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · exact (h hx hy hlt).le

private lemma anti_le {f : ℝ → ℝ} {s : Set ℝ} (h : StrictAntiOn f s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) : f y ≤ f x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · exact (h hx hy hlt).le

theorem M_bounds {θ : ℝ} (hθ : θ ∈ Icc 1 (3 / 2)) :
    245 / 1296 ≤ M θ ∧ M θ ≤ 7229 / 34992 := by
  by_cases h1 : θ ≤ 256 / 243
  · have hmem : θ ∈ Icc 1 (256 / 243) := ⟨hθ.1, h1⟩
    have hmin : M (256 / 243) ≤ M θ :=
      anti_le M_strictAntiOn_branch1 hmem ⟨by norm_num, le_refl _⟩ h1
    have hmax : M θ ≤ M 1 :=
      anti_le M_strictAntiOn_branch1 ⟨le_refl 1, by norm_num⟩ hmem hθ.1
    rw [M_join1] at hmin; rw [M_one] at hmax
    constructor <;> linarith
  · by_cases h2 : θ ≤ 32 / 27
    · have hmem : θ ∈ Icc (256 / 243) (32 / 27) := ⟨le_of_not_ge h1, h2⟩
      have hmin : M (256 / 243) ≤ M θ :=
        mono_le M_strictMonoOn_branch2 ⟨le_refl _, by norm_num⟩ hmem
          (le_of_not_ge h1)
      have hmax : M θ ≤ M (32 / 27) :=
        mono_le M_strictMonoOn_branch2 hmem ⟨by norm_num, le_refl _⟩ h2
      rw [M_join1] at hmin; rw [M_join4] at hmax
      exact ⟨hmin, hmax⟩
    · have hmem : θ ∈ Icc (32 / 27) (3 / 2) := ⟨le_of_not_ge h2, hθ.2⟩
      have hmin : M (3 / 2) ≤ M θ :=
        anti_le M_strictAntiOn_branch3 hmem ⟨by norm_num, le_refl _⟩ hθ.2
      have hmax : M θ ≤ M (32 / 27) :=
        anti_le M_strictAntiOn_branch3 ⟨le_refl _, by norm_num⟩ hmem
          (le_of_not_ge h2)
      rw [M_three_halves] at hmin; rw [M_join4] at hmax
      constructor <;> linarith

/-- Breakpoint total variation over the six pieces. -/
noncomputable def breakpointVariation : ℝ :=
  |M (256 / 243) - M 1| + |M (2432 / 2187) - M (256 / 243)| +
  |M (66560 / 59049) - M (2432 / 2187)| + |M (32 / 27) - M (66560 / 59049)| +
  |M (74240 / 59049) - M (32 / 27)| + |M (3 / 2) - M (74240 / 59049)|

theorem breakpointVariation_eq : breakpointVariation = 307 / 8748 := by
  unfold breakpointVariation
  rw [M_one, M_join1, M_join2, M_join3, M_join4, M_join5, M_three_halves]
  norm_num

theorem breakpointVariation_eq_two_range :
    breakpointVariation = 2 * (7229 / 34992 - 245 / 1296) := by
  rw [breakpointVariation_eq]; norm_num

private lemma continuousOn_piece {A B a b : ℝ} (ha : 0 < a)
    (hform : ∀ θ ∈ Icc a b, M θ = A + B / θ) :
    ContinuousOn M (Icc a b) := by
  have hcont : ContinuousOn (fun θ : ℝ => A + B / θ) (Icc a b) := by
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro θ hθ
    exact ne_of_gt (lt_of_lt_of_le ha hθ.1)
  exact hcont.congr (fun θ hθ => hform θ hθ)

private lemma continuousOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := by
  have h := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).2 ⟨h1, h2⟩
  rwa [Icc_union_Icc_eq_Icc hab hbc] at h

theorem M_continuousOn_branch1 : ContinuousOn M (Icc 1 (256 / 243)) :=
  continuousOn_piece (by norm_num) (fun θ hθ => M_formula1 hθ)

theorem M_continuousOn_branch2 : ContinuousOn M (Icc (256 / 243) (32 / 27)) := by
  apply continuousOn_Icc_union (b := 66560 / 59049) (by norm_num) (by norm_num)
  · apply continuousOn_Icc_union (b := 2432 / 2187) (by norm_num) (by norm_num)
    · exact continuousOn_piece (by norm_num) (fun θ hθ => M_formula2 hθ)
    · exact continuousOn_piece (by norm_num) (fun θ hθ => M_formula3 hθ)
  · exact continuousOn_piece (by norm_num) (fun θ hθ => M_formula4 hθ)

theorem M_continuousOn_branch3 : ContinuousOn M (Icc (32 / 27) (3 / 2)) := by
  apply continuousOn_Icc_union (b := 74240 / 59049) (by norm_num) (by norm_num)
  · exact continuousOn_piece (by norm_num) (fun θ hθ => M_formula5 hθ)
  · exact continuousOn_piece (by norm_num) (fun θ hθ => M_formula6 hθ)

theorem M_continuousOn : ContinuousOn M (Icc 1 (3 / 2)) := by
  apply continuousOn_Icc_union (b := 32 / 27) (by norm_num) (by norm_num)
  · apply continuousOn_Icc_union (b := 256 / 243) (by norm_num) (by norm_num)
    · exact M_continuousOn_branch1
    · exact M_continuousOn_branch2
  · exact M_continuousOn_branch3

/-- Lipschitz bound in absolute-value form on an interval. -/
def LipOn (L a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |M x - M y| ≤ L * |x - y|

private lemma lipOn_piece {A B a b L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hB : |B| ≤ L * a ^ 2)
    (hform : ∀ θ ∈ Icc a b, M θ = A + B / θ) : LipOn L a b := by
  intro x hx y hy
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have hxy : a ^ 2 ≤ x * y := by
    have h := mul_le_mul hx.1 hy.1 ha.le (le_trans ha.le hx.1)
    nlinarith [h]
  have heq : (A + B / x) - (A + B / y) = B * (y - x) / (x * y) := by
    field_simp; ring
  rw [hform x hx, hform y hy, heq, abs_div, abs_mul, abs_mul,
    abs_of_pos hx0, abs_of_pos hy0, abs_sub_comm y x]
  rw [div_le_iff₀ (mul_pos hx0 hy0)]
  calc |B| * |x - y| ≤ (L * a ^ 2) * |x - y| :=
        mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    _ ≤ (L * (x * y)) * |x - y| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy hL) (abs_nonneg _)
    _ = L * |x - y| * (x * y) := by ring

private lemma lipOn_union {L a b c : ℝ} (hL : 0 ≤ L)
    (h1 : LipOn L a b) (h2 : LipOn L b c) (hab : a ≤ b) (hbc : b ≤ c) :
    LipOn L a c := by
  have ordered : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y →
      |M x - M y| ≤ L * |x - y| := by
    intro x hx y hy hxy
    by_cases hyb : y ≤ b
    · exact h1 x ⟨hx.1, le_trans hxy hyb⟩ y ⟨le_trans hx.1 hxy, hyb⟩
    · by_cases hxb : b ≤ x
      · exact h2 x ⟨hxb, le_trans hxy hy.2⟩ y ⟨le_trans hxb hxy, hy.2⟩
      · have hxlt : x ≤ b := le_of_not_ge hxb
        have hblt : b ≤ y := le_of_not_ge hyb
        have hb1 : b ∈ Icc a b := ⟨hab, le_refl b⟩
        have hb2 : b ∈ Icc b c := ⟨le_refl b, hbc⟩
        calc |M x - M y| ≤ |M x - M b| + |M b - M y| := abs_sub_le _ _ _
          _ ≤ L * |x - b| + L * |b - y| :=
              add_le_add (h1 x ⟨hx.1, hxlt⟩ b hb1) (h2 b hb2 y ⟨hblt, hy.2⟩)
          _ = L * |x - y| := by
              rw [abs_of_nonpos (by linarith : x - b ≤ 0),
                abs_of_nonpos (by linarith : b - y ≤ 0),
                abs_of_nonpos (by linarith : x - y ≤ 0)]
              ring
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact ordered x hx y hy hxy
  · have h := ordered y hy x hx hyx
    rwa [abs_sub_comm (M y) (M x), abs_sub_comm y x] at h

theorem M_lipschitz :
    ∀ x ∈ Icc 1 (3 / 2), ∀ y ∈ Icc 1 (3 / 2),
      |M x - M y| ≤ (5963949 / 27688960) * |x - y| := by
  have hL : (0:ℝ) ≤ 5963949 / 27688960 := by norm_num
  have p1 : LipOn (5963949 / 27688960) 1 (256 / 243) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula1 hθ)
  have p2 : LipOn (5963949 / 27688960) (256 / 243) (2432 / 2187) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula2 hθ)
  have p3 : LipOn (5963949 / 27688960) (2432 / 2187) (66560 / 59049) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula3 hθ)
  have p4 : LipOn (5963949 / 27688960) (66560 / 59049) (32 / 27) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula4 hθ)
  have p5 : LipOn (5963949 / 27688960) (32 / 27) (74240 / 59049) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula5 hθ)
  have p6 : LipOn (5963949 / 27688960) (74240 / 59049) (3 / 2) :=
    lipOn_piece (by norm_num) hL (by norm_num) (fun θ hθ => M_formula6 hθ)
  exact lipOn_union hL
    (lipOn_union hL
      (lipOn_union hL
        (lipOn_union hL
          (lipOn_union hL p1 p2 (by norm_num) (by norm_num))
          p3 (by norm_num) (by norm_num))
        p4 (by norm_num) (by norm_num))
      p5 (by norm_num) (by norm_num))
    p6 (by norm_num) (by norm_num)

/-- Exactly two preimages in `[1, 3/2)` for generic `y` between the
global min and max, `y ≠ M(1)`. -/
theorem M_two_preimages {y : ℝ}
    (hymin : 245 / 1296 < y) (hymax : y < 7229 / 34992)
    (hyne : y ≠ 30307 / 157464) :
    (M ⁻¹' {y} ∩ Ico 1 (3 / 2)).ncard = 2 := by
  rcases lt_or_gt_of_ne hyne with hylt | hygt
  · -- y < M(1): one preimage on branch 1, one on branch 2, none on branch 3.
    have hex1 : ∃ θ ∈ Icc 1 (256 / 243), M θ = y := by
      have h := intermediate_value_Icc' (show (1:ℝ) ≤ 256 / 243 by norm_num)
        M_continuousOn_branch1
      have hymem : y ∈ Icc (M (256 / 243)) (M 1) := by
        rw [M_join1, M_one]; exact ⟨hymin.le, hylt.le⟩
      obtain ⟨θ, hθ, hθy⟩ := h hymem
      exact ⟨θ, hθ, hθy⟩
    have hex2 : ∃ θ ∈ Icc (256 / 243) (32 / 27), M θ = y := by
      have h := intermediate_value_Icc (show (256 / 243 : ℝ) ≤ 32 / 27 by norm_num)
        M_continuousOn_branch2
      have hymem : y ∈ Icc (M (256 / 243)) (M (32 / 27)) := by
        rw [M_join1, M_join4]; exact ⟨hymin.le, hymax.le⟩
      obtain ⟨θ, hθ, hθy⟩ := h hymem
      exact ⟨θ, hθ, hθy⟩
    obtain ⟨θ₁, hθ₁, hM₁⟩ := hex1
    obtain ⟨θ₂, hθ₂, hM₂⟩ := hex2
    have hθ₁lt : θ₁ < 256 / 243 := by
      rcases eq_or_lt_of_le hθ₁.2 with h | h
      · rw [h, M_join1] at hM₁; linarith
      · exact h
    have hθ₂lt : θ₂ < 32 / 27 := by
      rcases eq_or_lt_of_le hθ₂.2 with h | h
      · rw [h, M_join4] at hM₂; linarith
      · exact h
    have hne : θ₁ ≠ θ₂ := by
      intro h; rw [h] at hθ₁lt; linarith [hθ₂.1]
    have hset : M ⁻¹' {y} ∩ Ico 1 (3 / 2) = {θ₁, θ₂} := by
      ext θ
      constructor
      · rintro ⟨hθy, hθmem⟩
        simp only [mem_preimage, mem_singleton_iff] at hθy
        by_cases h1 : θ ≤ 256 / 243
        · have hθb : θ ∈ Icc 1 (256 / 243) := ⟨hθmem.1, h1⟩
          have : θ = θ₁ :=
            M_strictAntiOn_branch1.injOn hθb hθ₁ (by rw [hθy, hM₁])
          simp [this]
        · by_cases h2 : θ ≤ 32 / 27
          · have hθb : θ ∈ Icc (256 / 243) (32 / 27) :=
              ⟨le_of_not_ge h1, h2⟩
            have : θ = θ₂ :=
              M_strictMonoOn_branch2.injOn hθb hθ₂ (by rw [hθy, hM₂])
            simp [this]
          · exfalso
            have hθb : θ ∈ Icc (32 / 27) (3 / 2) :=
              ⟨le_of_not_ge h2, hθmem.2.le⟩
            have hlt : M (3 / 2) < M θ :=
              M_strictAntiOn_branch3 hθb ⟨by norm_num, le_refl _⟩ hθmem.2
            rw [M_three_halves, hθy] at hlt; linarith
      · intro hθ
        simp only [mem_insert_iff, mem_singleton_iff] at hθ
        rcases hθ with rfl | rfl
        · exact ⟨by simp [hM₁], hθ₁.1, by linarith [hθ₁lt]⟩
        · exact ⟨by simp [hM₂], by linarith [hθ₂.1], by linarith [hθ₂lt]⟩
    rw [hset, Set.ncard_pair hne]
  · -- M(1) < y: none on branch 1, one on branch 2, one on branch 3.
    have hex2 : ∃ θ ∈ Icc (256 / 243) (32 / 27), M θ = y := by
      have h := intermediate_value_Icc (show (256 / 243 : ℝ) ≤ 32 / 27 by norm_num)
        M_continuousOn_branch2
      have hymem : y ∈ Icc (M (256 / 243)) (M (32 / 27)) := by
        rw [M_join1, M_join4]; exact ⟨hymin.le, hymax.le⟩
      obtain ⟨θ, hθ, hθy⟩ := h hymem
      exact ⟨θ, hθ, hθy⟩
    have hex3 : ∃ θ ∈ Icc (32 / 27) (3 / 2), M θ = y := by
      have h := intermediate_value_Icc' (show (32 / 27 : ℝ) ≤ 3 / 2 by norm_num)
        M_continuousOn_branch3
      have hymem : y ∈ Icc (M (3 / 2)) (M (32 / 27)) := by
        rw [M_three_halves, M_join4]; exact ⟨hygt.le, hymax.le⟩
      obtain ⟨θ, hθ, hθy⟩ := h hymem
      exact ⟨θ, hθ, hθy⟩
    obtain ⟨θ₂, hθ₂, hM₂⟩ := hex2
    obtain ⟨θ₃, hθ₃, hM₃⟩ := hex3
    have hθ₂lt : θ₂ < 32 / 27 := by
      rcases eq_or_lt_of_le hθ₂.2 with h | h
      · rw [h, M_join4] at hM₂; linarith
      · exact h
    have hθ₃gt : 32 / 27 < θ₃ := by
      rcases eq_or_lt_of_le hθ₃.1 with h | h
      · rw [← h, M_join4] at hM₃; linarith
      · exact h
    have hθ₃lt : θ₃ < 3 / 2 := by
      rcases eq_or_lt_of_le hθ₃.2 with h | h
      · rw [h, M_three_halves] at hM₃; linarith
      · exact h
    have hne : θ₂ ≠ θ₃ := by
      intro h; rw [h] at hθ₂lt; linarith
    have hset : M ⁻¹' {y} ∩ Ico 1 (3 / 2) = {θ₂, θ₃} := by
      ext θ
      constructor
      · rintro ⟨hθy, hθmem⟩
        simp only [mem_preimage, mem_singleton_iff] at hθy
        by_cases h1 : θ ≤ 256 / 243
        · exfalso
          have hθb : θ ∈ Icc 1 (256 / 243) := ⟨hθmem.1, h1⟩
          have hle : M θ ≤ M 1 :=
            anti_le M_strictAntiOn_branch1 ⟨le_refl 1, by norm_num⟩ hθb hθmem.1
          rw [M_one, hθy] at hle; linarith
        · by_cases h2 : θ ≤ 32 / 27
          · have hθb : θ ∈ Icc (256 / 243) (32 / 27) :=
              ⟨le_of_not_ge h1, h2⟩
            have : θ = θ₂ :=
              M_strictMonoOn_branch2.injOn hθb hθ₂ (by rw [hθy, hM₂])
            simp [this]
          · have hθb : θ ∈ Icc (32 / 27) (3 / 2) :=
              ⟨le_of_not_ge h2, hθmem.2.le⟩
            have : θ = θ₃ :=
              M_strictAntiOn_branch3.injOn hθb hθ₃ (by rw [hθy, hM₃])
            simp [this]
      · intro hθ
        simp only [mem_insert_iff, mem_singleton_iff] at hθ
        rcases hθ with rfl | rfl
        · exact ⟨by simp [hM₂], by linarith [hθ₂.1], by linarith [hθ₂lt]⟩
        · exact ⟨by simp [hM₃], by linarith [hθ₃gt], hθ₃lt⟩
    rw [hset, Set.ncard_pair hne]

end QBMTheta
