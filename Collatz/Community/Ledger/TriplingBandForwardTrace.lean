import Collatz.Community.Ledger.TriplingOrbitComponentResidual

namespace CollatzConjecture.TriplingBandForwardTrace

open Function TriplingOrbitComponentResidual

/-- Check for a forward hit within a height cap and a step budget. -/
def hitWithin (M dest : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ M) && decide (x = dest)
  | j+1, x => decide (x ≤ M) &&
      (decide (x = dest) || hitWithin M dest j (shortcutStep x))

theorem hitWithin_iff (M dest fuel x : ℕ) :
    hitWithin M dest fuel x = true ↔
      ∃ j ≤ fuel, shortcutStep^[j] x = dest ∧ ∀ i ≤ j, shortcutStep^[i] x ≤ M := by
  induction fuel generalizing x with
  | zero =>
    constructor
    · intro done
      have facts := Bool.and_eq_true_iff.mp done
      have hx : x ≤ M := of_decide_eq_true facts.1
      have eq : x = dest := of_decide_eq_true facts.2
      refine ⟨0, le_rfl, eq, ?_⟩
      intro i hi
      have iz := Nat.eq_zero_of_le_zero hi
      simpa [iz] using hx
    · rintro ⟨j, hj, eq, cap⟩
      have jz := Nat.eq_zero_of_le_zero hj
      subst j
      have hx : x ≤ M := cap 0 le_rfl
      have he : x = dest := eq
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx, decide_eq_true he⟩
  | succ fuel ih =>
    simp only [hitWithin, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨bound, eq | ⟨j, hj, hit, cap⟩⟩
      · exact ⟨0, Nat.zero_le _, eq, fun i hi => by
          have iz := Nat.eq_zero_of_le_zero hi
          simpa [iz] using bound⟩
      · refine ⟨j+1, Nat.succ_le_succ hj, ?_, ?_⟩
        · simpa only [iterate_succ_apply] using hit
        · intro i hi
          cases i with
          | zero => exact bound
          | succ i => simpa only [iterate_succ_apply] using cap i (Nat.le_of_succ_le_succ hi)
    · rintro ⟨j, hj, hit, cap⟩
      refine ⟨cap 0 (Nat.zero_le _), ?_⟩
      cases j with
      | zero => exact Or.inl hit
      | succ j =>
        refine Or.inr ⟨j, Nat.le_of_succ_le_succ hj, ?_, ?_⟩
        · simpa only [iterate_succ_apply] using hit
        · intro i hi
          simpa only [iterate_succ_apply] using cap (i+1) (Nat.succ_le_succ hi)

theorem hitWithin_mono {M N dest fuel x : ℕ} (bound : M ≤ N)
    (hit : hitWithin M dest fuel x = true) : hitWithin N dest fuel x = true := by
  obtain ⟨j, hj, destEq, safe⟩ := (hitWithin_iff ..).mp hit
  exact (hitWithin_iff ..).mpr ⟨j, hj, destEq, fun i hi => (safe i hi).trans bound⟩

theorem ordinary_of_hit {M fuel : ℕ} {x y : Fin M}
    (h : hitWithin M (value y) fuel (value x) = true) :
    (ordinaryGraph M).Reachable x y := by
  obtain ⟨i, _, endpoint, cap⟩ := (hitWithin_iff ..).mp h
  have eq : stopped^[i] x = y :=
    value_injective ((value_iterate_stopped x i cap).trans endpoint)
  simpa only [eq] using reaches_iterate_stopped x i

theorem join_of_hits {B M y j k : ℕ} (pos : 0 < B) (cap : B ≤ M)
    (pup : 0 < upper B) (cup : upper B ≤ M) (py : 0 < y) (cy : y ≤ M)
    (left : hitWithin M y j B = true) (right : hitWithin M y k (upper B) = true) :
    Join B M := by
  let x := vertex B pos cap
  let z := vertex (upper B) pup cup
  let t := vertex y py cy
  have a : (ordinaryGraph M).Reachable x t :=
    ordinary_of_hit (by simpa only [x, t, value_vertex] using left)
  have b : (ordinaryGraph M).Reachable z t :=
    ordinary_of_hit (by simpa only [z, t, value_vertex] using right)
  exact ⟨x, z, by simp [x], by simp [z], bounded_of_ordinary (a.trans b.symm)⟩

theorem stopped_fixed_of_exit {M : ℕ} {x : Fin M} (h : M < shortcutStep (value x)) :
    stopped x = x := by
  apply value_injective
  rw [value_stopped, ite_eq_right (not_le.mpr h)]

#print axioms hitWithin_iff
#print axioms join_of_hits

end CollatzConjecture.TriplingBandForwardTrace
