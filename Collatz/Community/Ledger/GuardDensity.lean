import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.GuardDensityCore

namespace CollatzConjecture.GuardDensity

open Row314CommonRank (Guard)

theorem firstTwo_of_guard {h : ℕ} (hg : Guard h) :
    GuardDensityCore.FirstTwo h := by
  intro hor
  apply hg
  rcases hor with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

theorem residue_ne_of_guard {h : ℕ} (hg : Guard h) :
    h % 32 ≠ 11 ∧ h % 32 ≠ 25 ∧ h % 32 ≠ 27 :=
  GuardDensityCore.residue_ne_of_firstTwo (firstTwo_of_guard hg)

/-- Guard density at most 29/32 = 90.625% on complete 32-blocks. -/
theorem card_guard_blocks {S : Finset ℕ} {k : ℕ}
    (hS : S ⊆ Finset.range (32 * k))
    (hguard : ∀ h ∈ S, Guard h) :
    S.card ≤ 29 * k := by
  classical
  have hsub : S ⊆ (Finset.range (32 * k)).filter GuardDensityCore.FirstTwo := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨hS hh, firstTwo_of_guard (hguard h hh)⟩
  exact le_trans (Finset.card_le_card hsub)
    (GuardDensityCore.card_firstTwo_blocks k)

/-- Finite Guard density form: `32|S| ≤ 29N + 928` for `S ⊆ range N`
consisting of Guard heights. -/
theorem card_guard_finite {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ Finset.range N)
    (hguard : ∀ h ∈ S, Guard h) :
    32 * S.card ≤ 29 * N + 928 := by
  classical
  have hsub : S ⊆ (Finset.range N).filter GuardDensityCore.FirstTwo := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨hS hh, firstTwo_of_guard (hguard h hh)⟩
  have hcard := Finset.card_le_card hsub
  have hfin := GuardDensityCore.card_firstTwo_finite N
  omega

end CollatzConjecture.GuardDensity
