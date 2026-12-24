import Mathlib.Tactic

namespace CollatzConjecture.TransportIterationMass

/-- Nested transport cylinders: each generation is contained in the
    previous one.  The identification of `U` with the concrete
    E-transport cylinders is not asserted here. -/
structure NestedTransport (α : Type*) where
  U : ℕ → Set α
  step_subset : ∀ k : ℕ, U (k + 1) ⊆ U k

namespace NestedTransport

variable {α : Type*} (T : NestedTransport α)

/-- Every later generation is contained in the first generation:
    iteration never adds mass. -/
theorem subset_first : ∀ k : ℕ, T.U (k + 1) ⊆ T.U 1 := by
  intro k
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      exact Set.Subset.trans (T.step_subset (k + 1)) ih

/-- Antitone in the generation index. -/
theorem antitone : Antitone T.U := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this
      exact Set.Subset.rfl
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact Set.Subset.trans (T.step_subset b) (ih (by omega))
      · have : a = b + 1 := by omega
        subst this
        exact Set.Subset.rfl

/-- Finite generations have nonincreasing cardinal. -/
theorem card_le_first {k : ℕ} (hfin : (T.U 1).Finite) :
    (T.U (k + 1)).ncard ≤ (T.U 1).ncard :=
  Set.ncard_le_ncard (T.subset_first k) hfin

end NestedTransport

/-- Exact second-generation ratio certificate value, as stated in the
    part: `2095318837 / 6578110464`.  The enumeration identifying this
    with `U2/U1` at `C2 = 19` is explicit certificate data, not proved
    here; only the exact rational bounds are checked. -/
def secondGenRatio : ℚ := 2095318837 / 6578110464

theorem secondGenRatio_pos : 0 < secondGenRatio := by
  norm_num [secondGenRatio]

theorem secondGenRatio_lt_third : secondGenRatio < 1 / 3 := by
  norm_num [secondGenRatio]

theorem secondGenRatio_gt : (31 : ℚ) / 100 < secondGenRatio := by
  norm_num [secondGenRatio]

/-- If the second generation has the certified ratio of the first,
    then it is strictly smaller whenever the first has positive mass. -/
theorem second_gen_mass_lt {m : ℚ} (hm : 0 < m) :
    secondGenRatio * m < m := by
  have h1 : secondGenRatio < 1 := by
    have := secondGenRatio_lt_third
    linarith
  nlinarith [secondGenRatio_pos, hm, h1]

end CollatzConjecture.TransportIterationMass
