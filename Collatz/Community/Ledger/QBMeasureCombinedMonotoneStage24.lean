import Collatz.Community.Ledger.QBMeasurePieceMonotoneStage23

/- [lean-e] Q(B) stage 24: combined strict monotonicity of the
explicit 6-piece qbM: strictly antitone on [1, 256/243] (stage 23
piece 1), strictly monotone on [256/243, 32/27] (pieces 2-4 joined
at the shared endpoints), strictly antitone on [32/27, 3/2]
(pieces 5-6), with injectivity on each combined interval and M
wrappers. The M = qbM identification is NOT established here and
remains an explicit hypothesis for the consumer. Window enumeration
and Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem strictMonoOn_union_adjacent_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Set.Icc a b))
    (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, le_trans hxy.le hyb⟩ ⟨le_trans hx.1 hxy.le, hyb⟩ hxy
  · by_cases hxb : b ≤ x
    · exact h2 ⟨hxb, hx.2⟩ ⟨le_trans hxb hxy.le, hy.2⟩ hxy
    · have hxb' : x < b := lt_of_not_ge hxb
      have hby : b < y := lt_of_not_ge hyb
      have hlt1 : f x < f b := h1 ⟨hx.1, hxb'.le⟩ ⟨hab, le_refl b⟩ hxb'
      have hlt2 : f b < f y := h2 ⟨le_refl b, hbc⟩ ⟨hby.le, hy.2⟩ hby
      linarith

theorem strictAntiOn_union_adjacent_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Set.Icc a b))
    (h2 : StrictAntiOn f (Set.Icc b c)) :
    StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, le_trans hxy.le hyb⟩ ⟨le_trans hx.1 hxy.le, hyb⟩ hxy
  · by_cases hxb : b ≤ x
    · exact h2 ⟨hxb, hx.2⟩ ⟨le_trans hxb hxy.le, hy.2⟩ hxy
    · have hxb' : x < b := lt_of_not_ge hxb
      have hby : b < y := lt_of_not_ge hyb
      have hlt1 : f b < f x := h1 ⟨hx.1, hxb'.le⟩ ⟨hab, le_refl b⟩ hxb'
      have hlt2 : f y < f b := h2 ⟨le_refl b, hbc⟩ ⟨hby.le, hy.2⟩ hby
      linarith

theorem qbM_strictMonoOn_min_to_max :
    StrictMonoOn qbM (Set.Icc (256 / 243 : ℝ) (32 / 27)) := by
  have h23 : StrictMonoOn qbM (Set.Icc (256 / 243 : ℝ) (66560 / 59049)) :=
    strictMonoOn_union_adjacent_Icc (by norm_num) (by norm_num)
      qbM_strictMonoOn_piece2 qbM_strictMonoOn_piece3
  exact strictMonoOn_union_adjacent_Icc (by norm_num) (by norm_num)
    h23 qbM_strictMonoOn_piece4

theorem qbM_strictAntiOn_max_to_end :
    StrictAntiOn qbM (Set.Icc (32 / 27 : ℝ) (3 / 2)) :=
  strictAntiOn_union_adjacent_Icc (by norm_num) (by norm_num)
    qbM_strictAntiOn_piece5 qbM_strictAntiOn_piece6

theorem qbM_injOn_start_to_min :
    Set.InjOn qbM (Set.Icc (1 : ℝ) (256 / 243)) :=
  qbM_strictAntiOn_piece1.injOn

theorem qbM_injOn_min_to_max :
    Set.InjOn qbM (Set.Icc (256 / 243 : ℝ) (32 / 27)) :=
  qbM_strictMonoOn_min_to_max.injOn

theorem qbM_injOn_max_to_end :
    Set.InjOn qbM (Set.Icc (32 / 27 : ℝ) (3 / 2)) :=
  qbM_strictAntiOn_max_to_end.injOn

theorem M_strictMonoOn_min_to_max_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictMonoOn M (Set.Icc (256 / 243 : ℝ) (32 / 27)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictMonoOn_min_to_max hx hy hxy

theorem M_strictAntiOn_max_to_end_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictAntiOn M (Set.Icc (32 / 27 : ℝ) (3 / 2)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictAntiOn_max_to_end hx hy hxy

theorem M_injOn_min_to_max_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    Set.InjOn M (Set.Icc (256 / 243 : ℝ) (32 / 27)) :=
  (M_strictMonoOn_min_to_max_of_eq_qbM hM).injOn

theorem M_injOn_max_to_end_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    Set.InjOn M (Set.Icc (32 / 27 : ℝ) (3 / 2)) :=
  (M_strictAntiOn_max_to_end_of_eq_qbM hM).injOn

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.strictMonoOn_union_adjacent_Icc
#print axioms CollatzConjecture.QBMeasure.strictAntiOn_union_adjacent_Icc
#print axioms CollatzConjecture.QBMeasure.qbM_strictMonoOn_min_to_max
#print axioms CollatzConjecture.QBMeasure.qbM_strictAntiOn_max_to_end
#print axioms CollatzConjecture.QBMeasure.qbM_injOn_start_to_min
#print axioms CollatzConjecture.QBMeasure.qbM_injOn_min_to_max
#print axioms CollatzConjecture.QBMeasure.qbM_injOn_max_to_end
#print axioms CollatzConjecture.QBMeasure.M_strictMonoOn_min_to_max_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_strictAntiOn_max_to_end_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_injOn_min_to_max_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_injOn_max_to_end_of_eq_qbM
