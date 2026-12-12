import Collatz.Community.Ledger.TriplingOrbitComponentQuotient

namespace CollatzConjecture.TriplingBandSeparation

open Function TriplingOrbitComponentResidual TriplingOrbitComponentQuotient

/-- A purchase that stays within an ordinary component leaves connectivity unchanged. -/
theorem reachable_iff_ordinary_of_redundant {B M : ℕ}
    (redundant : ∀ ⦃x y : Fin M⦄, Special B x y → (ordinaryGraph M).Reachable x y)
    (x y : Fin M) :
    (boundedGraph B M).Reachable x y ↔ (ordinaryGraph M).Reachable x y := by
  refine ⟨?_, bounded_of_ordinary⟩
  intro joined
  apply map_reachable id (G := boundedGraph B M) _ joined
  intro a b edge
  have directed {u v : Fin M} (h : Ordinary u v ∨ Special B u v) :
      (ordinaryGraph M).Reachable u v := h.elim reaches_edge (fun special => redundant special)
  rcases edge.2 with f | b
  · exact directed f
  · exact (directed b).symm

theorem redundant_special_below_wallet {B M : ℕ} {sink : Fin M}
    (price : B < 196609)
    (earlier : ∀ a b : Fin M, TriplingMersenneSupport.S (value a) → value a < B →
      value b = upper (value a) →
      (ordinaryGraph M).Reachable a sink ∧ (ordinaryGraph M).Reachable b sink)
    {x y : Fin M} (h : Special B x y) : (ordinaryGraph M).Reachable x y := by
  rcases h with ⟨hit, lt, eq⟩ | ⟨_, fee⟩
  · obtain ⟨lo, up⟩ := earlier x y hit lt eq
    exact lo.trans up.symm
  · have p := Nat.le_mul_of_pos_right 196609 (value_pos y)
    omega

theorem rep_of_fixed {M : ℕ} {x : Fin M} (fixed : stopped x = x) : rep x = x := by
  have iter : ∀ n, stopped^[n] x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, fixed]
  obtain ⟨j, _, eq⟩ := mem_cycleVertices.mp (representative_mem stopped x)
  rw [iter M, iter j] at eq
  exact eq.symm

private theorem stopped_le_two {M : ℕ} {x : Fin M} (h : value x ≤ 2) :
    value (stopped x) ≤ 2 := by
  have casesx : value x = 1 ∨ value x = 2 := by
    have := value_pos x
    omega
  rw [value_stopped]
  rcases casesx with hx | hx
  · rw [hx, show shortcutStep 1 = 2 by decide]
    split <;> decide
  · rw [hx, show shortcutStep 2 = 1 by decide]
    split <;> decide

theorem rep_le_two {M : ℕ} {x : Fin M} (hx : value x ≤ 2) : value (rep x) ≤ 2 := by
  have iter (x : Fin M) (hx : value x ≤ 2) (n : ℕ) : value (stopped^[n] x) ≤ 2 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [iterate_succ_apply']; exact stopped_le_two ih
  obtain ⟨j, _, eq⟩ := mem_cycleVertices.mp (representative_mem stopped x)
  change value (representative stopped x) ≤ 2
  rw [← eq]
  exact iter _ (iter x hx M) j

theorem separated_from_fixed {M : ℕ} {x y : Fin M} (small : value x ≤ 2)
    (large : 2 < value y) (fixed : stopped y = y) : ¬ (ordinaryGraph M).Reachable x y := by
  intro connected
  have same := (ordinary_reachable_iff x y).mp connected
  rw [rep_of_fixed fixed] at same
  have bound := rep_le_two small
  rw [same] at bound
  exact (not_le.mpr large) bound

theorem not_join_of_separated {B M : ℕ} {x y : Fin M} (hx : value x = B)
    (hy : value y = upper B)
    (redundant : ∀ ⦃a b : Fin M⦄, Special B a b → (ordinaryGraph M).Reachable a b)
    (separate : ¬ (ordinaryGraph M).Reachable x y) : ¬ Join B M := by
  rintro ⟨a, b, ha, hb, walk⟩
  have hax : a = x := value_injective (ha.trans hx.symm)
  have hby : b = y := value_injective (hb.trans hy.symm)
  subst a
  subst b
  exact separate ((reachable_iff_ordinary_of_redundant redundant x y).mp walk)

#print axioms reachable_iff_ordinary_of_redundant
#print axioms separated_from_fixed

end CollatzConjecture.TriplingBandSeparation
