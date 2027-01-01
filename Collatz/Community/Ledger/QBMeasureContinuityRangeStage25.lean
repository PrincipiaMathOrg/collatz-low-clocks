import Collatz.Community.Ledger.QBMeasureCombinedMonotoneStage24

/- [lean-e] Q(B) stage 25: continuity and range of the explicit
6-piece qbM on [1, 3/2]. Each piece is A + B/(c*theta) with c > 0,
hence continuous on its closed piece interval (theta >= 1 there),
and the piece formulas agree at the five joins, so qbM is
continuous on the whole interval. By the intermediate value theorem
on [256/243, 32/27] (min to max), every level between 245/1296 and
7229/34992 is attained, and with the stage-8 global bounds the image
of [1, 3/2] is exactly that interval. M wrappers keep the M = qbM
identification as an explicit hypothesis; it is NOT established
here. Window enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem continuousOn_affine_inv {A B c l u : ℝ} (hc : 0 < c)
    (hl : 0 < l) :
    ContinuousOn (fun θ : ℝ => A + B / (c * θ)) (Set.Icc l u) := by
  apply ContinuousOn.add continuousOn_const
  apply ContinuousOn.div continuousOn_const
    (continuousOn_const.mul continuousOn_id)
  intro x hx
  exact mul_ne_zero hc.ne' (ne_of_gt (lt_of_lt_of_le hl hx.1))

theorem qbM_continuousOn_piece1 :
    ContinuousOn qbM (Set.Icc (1 : ℝ) (256 / 243)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 1 / 8) (B := 1328) (c := 19683)
      (by norm_num) (by norm_num))
  intro x hx
  rw [qbM_eq_piece1 hx.2]

theorem qbM_continuousOn_piece2 :
    ContinuousOn qbM (Set.Icc (256 / 243 : ℝ) (2432 / 2187)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 1 / 4) (B := -1264) (c := 19683)
      (by norm_num) (by norm_num))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [qbM_at_min_join]; norm_num
  · rw [qbM_eq_piece2 hlt hx.2]; ring

theorem qbM_continuousOn_piece3 :
    ContinuousOn qbM (Set.Icc (2432 / 2187 : ℝ) (66560 / 59049)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 3 / 8) (B := -4000) (c := 19683)
      (by norm_num) (by norm_num))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [qbM_at_join2]; norm_num
  · rw [qbM_eq_piece3 hlt hx.2]; ring

theorem qbM_continuousOn_piece4 :
    ContinuousOn qbM (Set.Icc (66560 / 59049 : ℝ) (32 / 27)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 7 / 16) (B := -16160) (c := 59049)
      (by norm_num) (by norm_num))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [qbM_at_join3]; norm_num
  · rw [qbM_eq_piece4 hlt hx.2]; ring

theorem qbM_continuousOn_piece5 :
    ContinuousOn qbM (Set.Icc (32 / 27 : ℝ) (74240 / 59049)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 3 / 16) (B := 1336) (c := 59049)
      (by norm_num) (by norm_num))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [qbM_at_max_join]; norm_num
  · rw [qbM_eq_piece5 hlt hx.2]

theorem qbM_continuousOn_piece6 :
    ContinuousOn qbM (Set.Icc (74240 / 59049 : ℝ) (3 / 2)) := by
  apply ContinuousOn.congr
    (continuousOn_affine_inv (A := 1 / 8) (B := 664) (c := 6561)
      (by norm_num) (by norm_num))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [qbM_at_join5]; norm_num
  · rw [qbM_eq_piece6 hlt]

theorem continuousOn_union_adjacent_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Set.Icc a b))
    (h2 : ContinuousOn f (Set.Icc b c)) :
    ContinuousOn f (Set.Icc a c) := by
  intro x hx
  have hbot : ∀ s : Set ℝ, IsClosed s → x ∉ s →
      Filter.Tendsto f (nhdsWithin x s) (nhds (f x)) := by
    intro s hs hxs
    rw [Filter.tendsto_def]
    intro t _
    rw [mem_nhdsWithin]
    exact ⟨sᶜ, hs.isOpen_compl, hxs, fun y hy => absurd hy.2 hy.1⟩
  have hunion : Set.Icc a c = Set.Icc a b ∪ Set.Icc b c :=
    (Set.Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  show Filter.Tendsto f
    (nhdsWithin x (Set.Icc a b ∪ Set.Icc b c)) (nhds (f x))
  rw [nhdsWithin_union, Filter.tendsto_sup]
  constructor
  · by_cases hx1 : x ≤ b
    · exact h1 x ⟨hx.1, hx1⟩
    · exact hbot _ isClosed_Icc (fun h => hx1 h.2)
  · by_cases hx2 : b ≤ x
    · exact h2 x ⟨hx2, hx.2⟩
    · exact hbot _ isClosed_Icc (fun h => hx2 h.1)

theorem qbM_continuousOn :
    ContinuousOn qbM (Set.Icc (1 : ℝ) (3 / 2)) := by
  have h12 := continuousOn_union_adjacent_Icc (by norm_num)
    (by norm_num) qbM_continuousOn_piece1 qbM_continuousOn_piece2
  have h123 := continuousOn_union_adjacent_Icc (by norm_num)
    (by norm_num) h12 qbM_continuousOn_piece3
  have h1234 := continuousOn_union_adjacent_Icc (by norm_num)
    (by norm_num) h123 qbM_continuousOn_piece4
  have h12345 := continuousOn_union_adjacent_Icc (by norm_num)
    (by norm_num) h1234 qbM_continuousOn_piece5
  exact continuousOn_union_adjacent_Icc (by norm_num) (by norm_num)
    h12345 qbM_continuousOn_piece6

theorem qbM_exists_eq_of_mem {y : ℝ}
    (hy : y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)) :
    ∃ θ : ℝ, θ ∈ Set.Icc (256 / 243 : ℝ) (32 / 27) ∧ qbM θ = y := by
  have hcont : ContinuousOn qbM (Set.Icc (256 / 243 : ℝ) (32 / 27)) :=
    qbM_continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmem : y ∈ Set.Icc (qbM (256 / 243)) (qbM (32 / 27)) := by
    rw [qbM_at_min_join, qbM_at_max_join]
    exact hy
  exact intermediate_value_Icc (by norm_num) hcont hmem

theorem qbM_image_Icc :
    qbM '' Set.Icc (1 : ℝ) (3 / 2) =
      Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  apply Set.Subset.antisymm
  · rintro y ⟨θ, hθ, rfl⟩
    exact qbM_mem hθ.1 hθ.2
  · intro y hy
    obtain ⟨θ, hθ, hθy⟩ := qbM_exists_eq_of_mem hy
    exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hθy⟩

theorem M_continuousOn_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    ContinuousOn M (Set.Icc (1 : ℝ) (3 / 2)) := by
  apply ContinuousOn.congr qbM_continuousOn
  intro x hx
  exact hM x hx.1 hx.2

theorem M_exists_eq_of_mem_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)) :
    ∃ θ : ℝ, θ ∈ Set.Icc (256 / 243 : ℝ) (32 / 27) ∧ M θ = y := by
  obtain ⟨θ, hθ, hθy⟩ := qbM_exists_eq_of_mem hy
  exact ⟨θ, hθ, by
    rw [hM θ (by linarith [hθ.1]) (by linarith [hθ.2])]
    exact hθy⟩

theorem M_image_Icc_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    M '' Set.Icc (1 : ℝ) (3 / 2) =
      Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  have hEq : Set.EqOn M qbM (Set.Icc (1 : ℝ) (3 / 2)) :=
    fun x hx => hM x hx.1 hx.2
  rw [Set.image_congr hEq]
  exact qbM_image_Icc

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.continuousOn_affine_inv
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece1
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece2
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece3
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece4
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece5
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn_piece6
#print axioms CollatzConjecture.QBMeasure.continuousOn_union_adjacent_Icc
#print axioms CollatzConjecture.QBMeasure.qbM_continuousOn
#print axioms CollatzConjecture.QBMeasure.qbM_exists_eq_of_mem
#print axioms CollatzConjecture.QBMeasure.qbM_image_Icc
#print axioms CollatzConjecture.QBMeasure.M_continuousOn_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_exists_eq_of_mem_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_image_Icc_of_eq_qbM
