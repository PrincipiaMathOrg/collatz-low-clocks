import Collatz.Ledger.TriplingUpperTwoOddShallow
import Collatz.Ledger.TriplingPositiveTailSync

namespace CollatzConjecture

/-- The free residue of the variable odd-run split after any two consecutive upper odd steps. -/
def TriplingTwoOddFreeRunCovered (b : ℕ) : Prop :=
  ∃ d D u g G X j y : ℕ, (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧ 2 ≤ g ∧ g + 2 ≤ G ∧
    3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X ∧
    X + 1 = 2 ^ j * y ∧ Odd y ∧ (3 ^ j * y) % 4 = 3 ∧
    ∃ p : TriplingShiftedPositiveLanding (D + 2) ((2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2),
      p.excess = 0 ∧ G = p.clock + 1

/-- All free variable odd runs close without a weighted comparison. -/
theorem triplingAgreement_of_twoOddFreeRunCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddFreeRunCovered b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, G, X, j, y, hphase, hbase, hg, hG, hZ, hX, hy, hfree, p, hE, hpG⟩ := h
  have hu : 0 < u := by
    by_contra! hzero
    have : u = 0 := by omega
    simp [hbase, this] at hb
  obtain ⟨v, hv, _, _, hrun, ha⟩ := triplingTwoOddShallow_prefix hu hg hG hZ
  exact (triplingUpperPrefix_positiveOddRunSplit hp p hphase hbase hg hv hrun ha rfl
    hE (by omega) hX hy).2 (Or.inl hfree)

#print axioms triplingAgreement_of_twoOddFreeRunCovered

end CollatzConjecture
