import Collatz.Community.Ledger.QBMeasureBandAlgebraStage37

/- [lean-e] Q(B) stage 38: union algebra of the two-sided level
band {a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece
qbM.  A union of bands sits inside the band of min/max endpoints,
with equality when the endpoint intervals overlap or touch
(max a c <= min b d); sublevel and superlevel at any level cover
[1, 3/2]; a band is the union of its level sets over [a, b], and
absorbs any level inside [a, b].  M wrappers keep the M = qbM
identification as an explicit hypothesis; it is NOT established
here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_union_band_subset (a b c d : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        min a c ≤ qbM θ ∧ qbM θ ≤ max b d} := by
  rintro θ (⟨hθ, h1, h2⟩ | ⟨hθ, h1, h2⟩)
  · exact ⟨hθ, le_trans (min_le_left a c) h1,
      le_trans h2 (le_max_left b d)⟩
  · exact ⟨hθ, le_trans (min_le_right a c) h1,
      le_trans h2 (le_max_right b d)⟩

theorem qbM_band_union_band_eq_of_overlap {a b c d : ℝ}
    (h : max a c ≤ min b d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ qbM θ ∧ qbM θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        min a c ≤ qbM θ ∧ qbM θ ≤ max b d} := by
  apply Set.Subset.antisymm (qbM_band_union_band_subset a b c d)
  rintro θ ⟨hθ, h1, h2⟩
  have hab : a ≤ b :=
    le_trans (le_max_left a c) (le_trans h (min_le_left b d))
  have had : a ≤ d :=
    le_trans (le_max_left a c) (le_trans h (min_le_right b d))
  have hcb : c ≤ b :=
    le_trans (le_max_right a c) (le_trans h (min_le_left b d))
  have hcd : c ≤ d :=
    le_trans (le_max_right a c) (le_trans h (min_le_right b d))
  rcases min_choice a c with hmin | hmin <;>
    rcases max_choice b d with hmax | hmax <;>
    rw [hmin] at h1 <;> rw [hmax] at h2 <;>
    rcases le_total a (qbM θ) with g1 | g1 <;>
    rcases le_total (qbM θ) b with g2 | g2 <;>
    rcases le_total c (qbM θ) with g3 | g3 <;>
    rcases le_total (qbM θ) d with g4 | g4 <;>
    first
      | (left; exact ⟨hθ, by linarith, by linarith⟩)
      | (right; exact ⟨hθ, by linarith, by linarith⟩)
      | (exfalso; linarith)

theorem qbM_sublevel_union_superlevel (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, -⟩ | ⟨hθ, -⟩) <;> exact hθ
  · intro hθ
    rcases le_total (qbM θ) y with h | h
    · exact Or.inl ⟨hθ, h⟩
    · exact Or.inr ⟨hθ, h⟩

theorem qbM_band_eq_iUnion_level (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      ⋃ y ∈ Set.Icc a b,
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨hθ, h1, h2⟩
    exact ⟨qbM θ, ⟨h1, h2⟩, hθ, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, hθ, rfl⟩
    exact ⟨hθ, h1, h2⟩

theorem qbM_band_union_level_eq_of_mem {a b y : ℝ}
    (hy : y ∈ Set.Icc a b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  apply Set.Subset.antisymm
  · rintro θ (h | ⟨hθ, rfl⟩)
    · exact h
    · exact ⟨hθ, hy.1, hy.2⟩
  · intro θ h
    exact Or.inl h

theorem M_band_union_band_eq_of_overlap_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b c d : ℝ} (h : max a c ≤ min b d) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | c ≤ M θ ∧ M θ ≤ d} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) |
        min a c ≤ M θ ∧ M θ ≤ max b d} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b,
    M_band_eq_qbM_band_of_eq_qbM hM c d,
    M_band_eq_qbM_band_of_eq_qbM hM (min a c) (max b d)]
  exact qbM_band_union_band_eq_of_overlap h

theorem M_band_union_level_eq_of_mem_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b y : ℝ} (hy : y ∈ Set.Icc a b) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} := by
  apply Set.Subset.antisymm
  · rintro θ (h | ⟨hθ, h⟩)
    · exact h
    · exact ⟨hθ, h ▸ hy.1, h ▸ hy.2⟩
  · intro θ h
    exact Or.inl h

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_union_band_subset
#print axioms CollatzConjecture.QBMeasure.qbM_band_union_band_eq_of_overlap
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_union_superlevel
#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_iUnion_level
#print axioms CollatzConjecture.QBMeasure.qbM_band_union_level_eq_of_mem
#print axioms CollatzConjecture.QBMeasure.M_band_union_band_eq_of_overlap_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_union_level_eq_of_mem_of_eq_qbM
