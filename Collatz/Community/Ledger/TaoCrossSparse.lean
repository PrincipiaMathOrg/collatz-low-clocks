import Mathlib
import Collatz.Community.Ledger.TaoCrossTime

/-! # Crossing into a sparse set of columns (Tao, Lemma 7.10, probabilistic core)

If `J ⊆ ℤ` is `q`-separated and the crossing step `t+2` must put the column `c + t` into one of
the windows `[j, j+H)`, `j ∈ J`, with `t ∈ [a, a+W]`, then this happens with probability at most
`H ((W+H)/(q+1) + 1) · 8/√(2a+2)` (`cross_sparse`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical

/-- A `q`-separated set meets an interval of length `ℓ+1` in at most `ℓ/(q+1)+1` points. -/
lemma sep_card (J : Set ℤ) {q : ℕ} (hsep : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 → j1 + q < j2)
    (lo : ℤ) (ℓ : ℕ) :
    ((Finset.Icc lo (lo + ℓ)).filter (· ∈ J)).card ≤ ℓ / (q + 1) + 1 := by
  set S := (Finset.Icc lo (lo + ℓ)).filter (· ∈ J)
  have hmap : ∀ j ∈ S, (fun j : ℤ => ((j - lo) / (q + 1)).toNat) j ∈ Finset.range (ℓ / (q + 1) + 1) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    have h1 : (j - lo) / (q + 1) ≤ (ℓ : ℤ) / (q + 1) :=
      Int.ediv_le_ediv (by positivity) (by omega)
    have h2 : ((ℓ / (q + 1) : ℕ) : ℤ) = (ℓ : ℤ) / ((q : ℤ) + 1) := by
      rw [Int.natCast_div]; push_cast; rfl
    have h0 : 0 ≤ (j - lo) / (q + 1) := Int.ediv_nonneg (by omega) (by positivity)
    omega
  have hinj : Set.InjOn (fun j : ℤ => ((j - lo) / (q + 1)).toNat) S := by
    intro j1 hj1 j2 hj2 he
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hj1 hj2
    simp only at he
    have q0 : (0:ℤ) < q + 1 := by positivity
    have e1 : 0 ≤ (j1 - lo) / (q + 1) := Int.ediv_nonneg (by omega) q0.le
    have e2 : 0 ≤ (j2 - lo) / (q + 1) := Int.ediv_nonneg (by omega) q0.le
    have he' : (j1 - lo) / (q + 1) = (j2 - lo) / (q + 1) := by omega
    have r1 := Int.emod_add_mul_ediv (j1 - lo) (q + 1)
    have r2 := Int.emod_add_mul_ediv (j2 - lo) (q + 1)
    have m1 := Int.emod_nonneg (j1 - lo) q0.ne'
    have m2 := Int.emod_nonneg (j2 - lo) q0.ne'
    have m1' := Int.emod_lt_of_pos (j1 - lo) q0
    have m2' := Int.emod_lt_of_pos (j2 - lo) q0
    rw [he'] at r1
    rcases lt_trichotomy j1 j2 with h | h | h
    · have := hsep j1 hj1.2 j2 hj2.2 h; nlinarith
    · exact h
    · have := hsep j2 hj2.2 j1 hj1.2 h; nlinarith
  calc S.card = (S.image fun j : ℤ => ((j - lo) / (q + 1)).toNat).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (ℓ / (q + 1) + 1)).card :=
        Finset.card_le_card (fun i hi => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi; exact hmap j hj)
    _ = _ := Finset.card_range _

/-- Times whose column falls in a window `[j, j+H)`, `j ∈ J`. -/
lemma window_card (J : Set ℤ) {q : ℕ} (hsep : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 → j1 + q < j2)
    (c : ℤ) (H a W : ℕ) :
    ((Finset.Icc a (a + W)).filter (fun t : ℕ => ∃ j ∈ J, j ≤ c + t ∧ c + t < j + H)).card ≤
      H * ((W + H) / (q + 1) + 1) := by
  set T := (Finset.Icc a (a + W)).filter (fun t : ℕ => ∃ j ∈ J, j ≤ c + t ∧ c + t < j + H)
  set lo : ℤ := c + a - H
  set S := (Finset.Icc lo (lo + (W + H : ℕ))).filter (· ∈ J)
  have hsub : T.image (fun t : ℕ => c + t) ⊆ S.biUnion (fun j => Finset.Ico j (j + H)) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨ha, hb⟩, j, hj, h1, h2⟩ := ht
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    refine ⟨j, ?_, h1, h2⟩
    simp only [S, lo, Finset.mem_filter, Finset.mem_Icc]
    push_cast
    refine ⟨⟨by omega, by omega⟩, hj⟩
  calc T.card = (T.image (fun t : ℕ => c + t)).card :=
        (Finset.card_image_of_injective _ (fun t1 t2 h => by simpa using h)).symm
    _ ≤ (S.biUnion (fun j => Finset.Ico j (j + H))).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S, (Finset.Ico j (j + H)).card := Finset.card_biUnion_le
    _ = S.card * H := by simp
    _ ≤ ((W + H) / (q + 1) + 1) * H := Nat.mul_le_mul_right _ (sep_card J hsep lo (W + H))
    _ = _ := mul_comm _ _

theorem cross_sparse (L y : ℤ) (J : Set ℤ) {q : ℕ}
    (hsep : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 → j1 + q < j2) (c : ℤ) (H a W K : ℕ)
    (hK : a + W + 2 ≤ K) :
    PE K (fun h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ (∃ j ∈ J, j ≤ c + t ∧ c + t < j + H) ∧
      Cross L y (t + 2) h then 1 else 0) [] ≤
      (H * ((W + H) / (q + 1) + 1) : ℕ) * (8 / sqrt (2 * a + 2)) := by
  set T := (Finset.Icc a (a + W)).filter (fun t : ℕ => ∃ j ∈ J, j ≤ c + t ∧ c + t < j + H)
  have hT : ∀ t ∈ T, t + 2 ≤ K := fun t ht => by
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at ht; omega
  have h1 := cross_union L y T K hT
  have heq : (fun h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ (∃ j ∈ J, j ≤ c + t ∧ c + t < j + H) ∧
      Cross L y (t + 2) h then (1:ℝ) else 0) = fun h => if ∃ t ∈ T, Cross L y (t + 2) h
      then 1 else 0 := by
    funext h
    refine if_congr ?_ rfl rfl
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨t, h1, h2, h3, h4⟩; exact ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨t, h1, h2, h3, h4⟩
  rw [heq]
  refine h1.trans ?_
  have hs0 : 0 < sqrt (2 * (a : ℝ) + 2) := sqrt_pos.mpr (by positivity)
  calc ∑ t ∈ T, 8 / sqrt (2 * (t : ℝ) + 2) ≤ ∑ t ∈ T, 8 / sqrt (2 * (a : ℝ) + 2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [T, Finset.mem_filter, Finset.mem_Icc] at ht
        have : (a : ℝ) ≤ t := by exact_mod_cast ht.1.1
        gcongr
    _ = T.card * (8 / sqrt (2 * (a : ℝ) + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast window_card J hsep c H a W

end CollatzConjecture.TaoWalk
