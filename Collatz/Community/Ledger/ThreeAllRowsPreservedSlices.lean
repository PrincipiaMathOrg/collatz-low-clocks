import Collatz.Community.Ledger.ThreeAllRowsDropRank
import Collatz.Community.Ledger.ThreeHeightFourOrdinaryGate

/- Preserve the two later root slices at the unchanged accepted common rank.
The 314 bank is recovered only at its actual fully scaled caller. -/
namespace CollatzConjecture.ThreeAllRowsPreservedSlices

open private ordinary_ray from Collatz.Community.Ledger.ThreeHeightFourOrdinaryGate
open private new_ray from Collatz.Community.Ledger.ThreeHeightOneLeafTransfer
open private prior_below full314_of_ns from Collatz.Community.Ledger.ThreeAllRowsDropRank

private theorem leaf_at_common_rank {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith ThreeAllRowsDropRank.W P (497746 + 746496 * u)) :
    P (497746 + 746496 * u) ↔ P (9 * (497746 + 746496 * u) - 1) := by
  have ns : (82 + 288 * (1728 + 2592 * u)) % 9437184 ≠ 6010930 := by omega
  have full := full314_of_ns (1728 + 2592 * u) ns
  have form : 82 + 288 * (1728 + 2592 * u) = 497746 + 746496 * u := by omega
  rw [form] at full
  exact new_ray hp u (prior_below full below)

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^13 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith ThreeAllRowsDropRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^12 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ ThreeHeightFourNineRank.Nine (91 + 144 * i) → i % 512 ≠ 440 →
        TriplingAgreementBelowWith ThreeAllRowsDropRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^11 ∣ 46 + 162 * h) ∨ (2^15 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) → h % 2592 ≠ 1728 →
        TriplingAgreementBelowWith ThreeAllRowsDropRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro global
    refine ⟨?_, ?_, ?_⟩
    · intro k _ _
      exact global _ (by omega) (by omega)
    · intro i _ _ _ _ _
      exact global _ (by omega) (by omega)
    · intro h _ _ _
      exact global _ (by omega) (by omega)
  · rintro ⟨row224, row303, row314⟩
    apply (ThreeAllRowsDropRank.residue_agreement_iff_remaining hp).2
    refine ⟨row224, ?_, ?_⟩
    · intro i low mali nine below
      by_cases phase : i % 512 = 440
      · have form : 91 + 144 * i = 63451 + 73728 * (i / 512) := by omega
        rw [form]
        exact ordinary_ray hp (i / 512)
      · exact row303 i low mali nine phase below
    · intro h unpaid below
      by_cases phase : h % 2592 = 1728
      · have form : 82 + 288 * h = 497746 + 746496 * (h / 2592) := by omega
        rw [form] at below ⊢
        exact leaf_at_common_rank hp (h / 2592) below
      · exact row314 h unpaid phase below

end CollatzConjecture.ThreeAllRowsPreservedSlices
#print axioms CollatzConjecture.ThreeAllRowsPreservedSlices.residue_agreement_iff_remaining
