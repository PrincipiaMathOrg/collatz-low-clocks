import Collatz.Community.Ledger.CycleRepetitionModuli
import Collatz.Community.Ledger.CycleConstantRoot

/-! Simultaneous divisibility alone cannot distinguish repetitions of the trivial cycle. -/

namespace CollatzConjecture.CycleRepetition

theorem trivial_countermodel (S : Finset ℕ) (B : ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ Nat.Coprime 2 m ∧ Nat.Coprime 3 m) :
    ∃ k > B, cycleRoot (List.replicate k 2) = 1 ∧
      ∀ m ∈ S, m ∣ wordNumerator (List.replicate k 2) ∧
        (m : ℤ) ∣ cycleDenominator (List.replicate k 2) := by
  obtain ⟨k, hk, h⟩ := simultaneous_denominators S B hS
  refine ⟨k, hk, CycleConstant.twos k (by omega), ?_⟩
  intro m hm
  refine ⟨?_, h m hm⟩
  have hd := h m hm
  rw [← CycleConstant.twos_numerator] at hd
  exact_mod_cast hd

#print axioms trivial_countermodel

end CollatzConjecture.CycleRepetition
