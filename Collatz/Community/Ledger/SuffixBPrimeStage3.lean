import Mathlib

/- All-zero suffix + Lemma B-prime stage 3 (lean-280ba41f576b).
Counting skeleton for the all-zero suffix theorem (n-15a8df44ec),
subset model only: subsets of an n-element set number 2^n, and
those of size j number C(n, j). Applied with n = s - 1 this is
the claimed 2^(s-1) backward states with h - 1 binomial C(s-1, j)
IF backward states are in bijection with subsets via step-type
choices with h - 1 = subset size. That bijection, the predecessor
characterization from the coin-BFS step definition, and sw = 0 for
all such states are NOT established here; they remain explicit
remaining goals. Abstract-conditional only; mu/Gamma NOT
established. -/

namespace SuffixBPrimeStage3

theorem subset_count (n : ℕ) :
    Fintype.card (Finset (Fin n)) = 2 ^ n := by
  rw [Fintype.card_finset, Fintype.card_fin]

theorem subset_size_count (n j : ℕ) :
    (Finset.univ.filter (fun A : Finset (Fin n) => A.card = j)).card
      = Nat.choose n j := by
  have hfilter : Finset.univ.filter (fun A : Finset (Fin n) => A.card = j)
      = Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Conditional counting: any state type equiv to subsets of
`Fin n` (consumer must supply the equiv from the predecessor
characterization) has exactly `2 ^ n` states. -/
theorem state_count_of_equiv {α : Type} [Fintype α] {n : ℕ}
    (e : α ≃ Finset (Fin n)) : Fintype.card α = 2 ^ n := by
  rw [Fintype.card_congr e, subset_count]

end SuffixBPrimeStage3
