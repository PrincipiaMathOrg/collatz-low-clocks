import Mathlib

namespace CollatzConjecture.CyclicCollisionMatching

theorem pair_disjoint_of_avoids {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (i j : α) (hji : j ≠ i) (hjσ : j ≠ σ i) (hjinv : j ≠ σ.symm i) :
    Disjoint ({j, σ j} : Finset α) {i, σ i} := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | hx
  · exact hy.elim hji hjσ
  · rcases hy with rfl | hy
    · apply hjinv
      exact σ.injective (by simpa using hx.symm)
    · exact hji (σ.injective (hx.symm.trans hy))

/-- A cyclic equality family has a disjoint matching of at least one third
of its edges, even for antipodal duplicate equalities. -/
theorem exists_disjoint_pairs {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (S : Finset α) :
    ∃ T : Finset α, T ⊆ S ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        Disjoint ({i, σ i} : Finset α) {j, σ j}) ∧
      S.card ≤ 3 * T.card := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases he : S = ∅
  · exact ⟨∅, by simp, by simp, by simp [he]⟩
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let R : Finset α := {i, σ i, σ.symm i}
  let U := S \ R
  have hiR : i ∈ R := by simp [R]
  have hUS : U ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro hu
    have hui : i ∈ U := hu.symm ▸ hi
    exact (Finset.mem_sdiff.mp hui).2 hiR
  obtain ⟨T, hTU, hp, hc⟩ := ih U hUS
  have hiT : i ∉ T := by
    intro hit
    exact (Finset.mem_sdiff.mp (hTU hit)).2 hiR
  have hR : R.card ≤ 3 := by
    have h1 := Finset.card_insert_le i ({σ i, σ.symm i} : Finset α)
    have h2 := Finset.card_insert_le (σ i) ({σ.symm i} : Finset α)
    simp only [Finset.card_singleton] at h2
    dsimp [R]
    omega
  have hcover : S ⊆ U ∪ R := by
    intro x hx
    by_cases hr : x ∈ R
    · exact Finset.mem_union_right U hr
    · exact Finset.mem_union_left R (Finset.mem_sdiff.mpr ⟨hx, hr⟩)
  have hcard : S.card ≤ U.card + 3 :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le U R).trans (Nat.add_le_add_left hR _))
  refine ⟨insert i T, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · exact (Finset.mem_sdiff.mp (hTU hx)).1
  · intro x hx y hy hxy
    by_cases hxi : x = i
    · have hyT : y ∈ T := (Finset.mem_insert.mp hy).resolve_left (by
        intro hyi
        exact hxy (hxi.trans hyi.symm))
      have hynR := (Finset.mem_sdiff.mp (hTU hyT)).2
      have havoid : y ≠ i ∧ y ≠ σ i ∧ y ≠ σ.symm i := by simpa [R] using hynR
      simpa only [hxi] using
        (pair_disjoint_of_avoids σ i y havoid.1 havoid.2.1 havoid.2.2).symm
    · have hxT : x ∈ T := (Finset.mem_insert.mp hx).resolve_left hxi
      by_cases hyi : y = i
      · have hxnR := (Finset.mem_sdiff.mp (hTU hxT)).2
        have havoid : x ≠ i ∧ x ≠ σ i ∧ x ≠ σ.symm i := by simpa [R] using hxnR
        simpa only [hyi] using
          pair_disjoint_of_avoids σ i x havoid.1 havoid.2.1 havoid.2.2
      · exact hp x hxT y ((Finset.mem_insert.mp hy).resolve_left hyi) hxy
  · rw [Finset.card_insert_of_notMem hiT]
    omega
#print axioms pair_disjoint_of_avoids
#print axioms exists_disjoint_pairs

end CollatzConjecture.CyclicCollisionMatching
