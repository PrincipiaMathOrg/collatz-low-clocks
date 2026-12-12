import Collatz.Community.Ledger.WidePaidRationalDischarge
import Collatz.Community.Ledger.WidePaidInfinitude

/-! The complete constructed blocks of sparse, delayed-paid parents for which the old
four-recognizer test fails at its original clock and wallet. The limiting share below
is relative to these blocks. The comparison on the remaining unpaid residual is open. -/
namespace CollatzConjecture.WidePaidSeparation

open WidePaidInfinitude

/-- Arbitrarily large old residuals admit the delayed comparison at the original rank.
Inside the complete constructed blocks the share of paid misses tends to one, and there
are at least `2^(200*m)` distinct parents per sufficiently large block. -/
theorem full_clock_separation :
    {B : ℕ | Qualifies B}.Infinite ∧
    Filter.Tendsto (fun m => ((paidMisses m).card : ℝ) / (population m).card)
      Filter.atTop (nhds 1) ∧
    (∃ m₀ : ℕ, ∀ m ≥ m₀, (population m).card = WidePaidEnumeration.count m ∧
      2 ^ (200 * m) ≤ (population m).card ∧
      98 * (population m).card < 100 * (paidMisses m).card) ∧
    (∀ M : ℕ, ∃ B > M, TriplingMersenneSupport.S B ∧
      TriplingFullHorizonResidual.Residual4 B ∧ ¬ DelayedUpperEscape.R B ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        OneFamilyBoundedRank.Step P (B / 144)) := by
  have cz := CorvajaZannier.rational23
  refine ⟨Set.infinite_of_forall_exists_gt ?_, paid_share_tends_one cz,
    full_clock_share cz, cofinal_residual_difference cz⟩
  intro M
  obtain ⟨B, above, sparse, paid, missed⟩ := cofinal_paid_misses cz M
  exact ⟨B, ⟨sparse, paid, missed⟩, above⟩

#print axioms full_clock_separation

end CollatzConjecture.WidePaidSeparation
