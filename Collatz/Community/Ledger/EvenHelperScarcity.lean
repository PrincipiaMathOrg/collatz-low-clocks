import Collatz.Community.Ledger.WholeParentSaving

namespace CollatzConjecture.EvenHelperScarcity
open Finset EvenCoverParentDensity WholeParentPowerBlocks

/-- The common-clock finite search is defined at every physical input,
including the even helpers 10+288j that are not Bottom parents. -/
def unaccepted (X : ℕ) := (Icc 1 X).filter fun c => Accepted c ≠ true

private theorem step (n : ℕ) (depth : 2420≤n) (X : ℕ) (room : period^n≤X) :
    gain^n*(unaccepted X).card ≤ gain^n*(unaccepted (period^n)).card+6*X := by
  have width : period^n=2^(680*n) := by unfold period;rw [pow_mul]
  have sub : unaccepted X ⊆ unaccepted (period^n) ∪ WholeParentRarePrefix.bad n X := by
    intro c hc
    obtain ⟨within,off⟩:=mem_filter.mp hc
    by_cases early : c≤period^n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp within).1,early⟩,off⟩)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨within,?_⟩
    by_contra! both
    exact off (accepts_of (WholeParentSaving.parent680 depth (by omega) both.1 both.2))
  have sum:=Nat.mul_le_mul_left (gain^n) ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.mul_add] at sum
  have cap:=WholeParentRarePrefix.counts n X
  change gain^n*(WholeParentRarePrefix.bad n X).card ≤ 2*(X+1+2^(680*n)) at cap
  have pos:=Nat.two_pow_pos (680*n)
  omega

theorem all {X : ℕ} (large : cutoff≤X) : (unaccepted X).card^20 ≤ constant*X^19 := by
  apply power (fun k=>(unaccepted k).card) _ step large
  intro k
  exact (card_filter_le ..).trans (by simp)

/-- Sparse callbacks from any chosen physical list, independent of its price test. -/
theorem subset {s : Finset ℕ} {X : ℕ} (large : cutoff≤X)
    (source : ∀ c∈s, 0<c ∧ c≤X ∧ Accepted c≠true) : s.card^20 ≤ constant*X^19 := by
  have included : s ⊆ unaccepted X := by
    intro c hc
    obtain ⟨pos,bound,off⟩:=source c hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,bound⟩,off⟩
  exact (Nat.pow_le_pow_left (card_le_card included) 20).trans (all large)

#print axioms all
#print axioms subset
end CollatzConjecture.EvenHelperScarcity
