import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingFreePhase
import Collatz.Ledger.TriplingMinusSeventeenExit

namespace CollatzConjecture

/-- The actual odd cofactor permits an ordinary merger after a cheaper comparison. -/
def ExtendedTriplingFreePhase (b : ℕ) : Prop :=
  ∃ g u : ℕ, 3 * b + 1 = 4 * (2 ^ g * u) ∧ Odd u ∧ (3 ^ g * u) % 4 = 1 ∧
    extendedTriplingWeight (2 ^ g * u) < extendedTriplingWeight b

private theorem triplingCofactor_mod_mismatch {n d m r : ℕ} (hdiv : d ∣ m)
    (hm : n % d ≠ r % d) : n % m ≠ r := by
  intro h
  exact hm ((Nat.mod_mod_of_dvd n hdiv).symm.trans (congrArg (· % d) h))

private theorem triplingCofactor_light (k : ℕ) : extendedTriplingWeight (190 + 1944 * k) = 190 + 1944 * k := by
  let c := 190 + 1944 * k
  have h8 : c % 8 = 6 := by dsimp [c]; omega
  have h81 : c % 81 = 28 := by dsimp [c]; omega
  have hd0 : c % 1099511627776 ≠ 0 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  have hd1 : c % 1099511627776 ≠ 1099511627775 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  have hd8 : c % 1099511627776 ≠ 1099511627768 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  have hd17 : c % 1099511627776 ≠ 1099511627759 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  have ht1 : c % 4782969 ≠ 1 := triplingCofactor_mod_mismatch (d := 81)
    (by decide) (by rw [h81]; decide)
  have ht17 : c % 4782969 ≠ 4782952 := triplingCofactor_mod_mismatch (d := 81)
    (by decide) (by rw [h81]; decide)
  have hnew1 : c % 16 ≠ 1 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  have hnew17 : c % 8192 ≠ 2031 := triplingCofactor_mod_mismatch (d := 8)
    (by decide) (by rw [h8]; decide)
  change extendedTriplingWeight c = c
  rw [extendedTriplingWeight_eq_joint hnew1 hnew17]
  simp [jointTriplingWeight, hd0, hd1, hd8, hd17, ht1, ht17]

/-- An entire admissible progression reaches the affordable free phase. -/
theorem extendedTriplingFreePhase_of_mod2592 {b : ℕ} (h : b % 2592 = 253) :
    ExtendedTriplingFreePhase b := by
  let k := b / 2592
  have hb : b = 253 + 2592 * k := by
    dsimp [k]
    rw [← h]
    exact (Nat.mod_add_div b 2592).symm
  refine ⟨1, 95 + 972 * k, ?_, ?_, ?_, ?_⟩
  · rw [hb]; norm_num; omega
  · rw [Nat.odd_iff]; omega
  · norm_num; omega
  · rw [show (2 : ℕ) ^ 1 * (95 + 972 * k) = 190 + 1944 * k by omega,
      triplingCofactor_light]
    exact lt_of_lt_of_le (by omega) (extendedTriplingWeight_ge b)

theorem triplingAgreement_of_extendedFreePhase {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : 1 < b) (hb9 : b % 9 = 1)
    (h : ExtendedTriplingFreePhase b) (hbelow : ExtendedTriplingAgreementBelow P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨g, u, hshape, hu, hphase, hlt⟩ := h
  obtain ⟨hc, hc9, _⟩ := triplingFreePhase_smallerBase hb hb9 hshape
  exact triplingAgreement_of_freePhase hp hshape hu hphase (hbelow _ hc hc9 hlt)

/-- The revised induction also consumes the unbounded cofactor returns. -/
theorem collatz_of_extendedTriplingCofactorComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      b % 2359296 ≠ 718831 → ¬ ExtendedTriplingFreePhase b →
      ExtendedTriplingAgreementBelow ReachesOne b → (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_extendedTriplingComplement ?_ n hn
  intro b hb hb9 hcovered hbelow
  by_cases he : b % 2359296 = 718831
  · refine triplingAgreement_of_minusSeventeenExit hp he (extendedTriplingWeight_ge b) ?_ hbelow
    intro c hc h16 h8192
    rw [extendedTriplingWeight_eq_joint h16 h8192, hc]
  by_cases hfree : ExtendedTriplingFreePhase b
  · have hb1 : 1 < b := by
      by_contra! h
      have heq : b = 1 := by omega
      subst b
      exact hcovered (Or.inl (Or.inr (Or.inl (by decide))))
    exact triplingAgreement_of_extendedFreePhase hp hb1 hb9 hfree hbelow
  · exact hs b hb hb9 hcovered he hfree hbelow

#print axioms extendedTriplingFreePhase_of_mod2592
#print axioms triplingAgreement_of_extendedFreePhase
#print axioms collatz_of_extendedTriplingCofactorComplement

end CollatzConjecture
