import Collatz.Ledger.TriplingCofactorReturns

namespace CollatzConjecture

/-- The guard is determined by the actual odd cofactor of the lower return. -/
def TriplingFreePhaseBase (b : ℕ) : Prop :=
  ∃ g u : ℕ, 3 * b + 1 = 4 * (2 ^ g * u) ∧ Odd u ∧ (3 ^ g * u) % 4 = 1

/-- Raise the budget at free phases and at the depth-eleven paired replay. -/
noncomputable def adaptiveTriplingWeight (b : ℕ) : ℕ := by
  classical
  exact if TriplingFreePhaseBase b ∨ b % 262144 = 194543 then 1048576 * b
    else extendedTriplingWeight b

theorem adaptiveTriplingWeight_compatible : TriplingRaisedWeightCompatible adaptiveTriplingWeight := by
  classical
  have cap (b : ℕ) : extendedTriplingWeight b ≤ 1048576 * b := by
    unfold extendedTriplingWeight
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold adaptiveTriplingWeight
    split_ifs
    · exact cap b
    · exact le_rfl
  · intro b
    unfold adaptiveTriplingWeight
    split_ifs
    · exact le_rfl
    · exact cap b
  · intro b hweight hguard hexit
    have hfree : ¬ TriplingFreePhaseBase b := by
      intro h
      obtain ⟨hmod, hne⟩ := triplingFreePhase_guard_residues h
      exact hguard.elim (fun hl => hl hmod) hne
    simp [adaptiveTriplingWeight, hfree, hexit, hweight]

private theorem adaptiveTriplingWeight_of_charge {b : ℕ}
    (h : TriplingFreePhaseBase b ∨ b % 262144 = 194543) :
    adaptiveTriplingWeight b = 1048576 * b := by
  classical
  simp only [adaptiveTriplingWeight, h, ite_true]

/-- The free phase and paired replay remain covered under a compatible increase of weight. -/
theorem triplingAgreement_of_adaptiveComplementWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hraise : ∀ b, adaptiveTriplingWeight b ≤ W b)
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      TriplingAgreementBelowWith W P b → (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  refine triplingAgreement_of_compatibleComplement hcompat hp ?_ hb hb9
  intro a ha ha9 hcovered hbelow
  have contracts (c : ℕ) (hsmall : c < a)
      (hcharge : TriplingFreePhaseBase a ∨ a % 262144 = 194543) : W c < W a := by
    have target := hraise a
    rw [adaptiveTriplingWeight_of_charge hcharge] at target
    exact (hcompat.2.1 c).trans_lt
      ((Nat.mul_lt_mul_of_pos_left hsmall (by decide)).trans_le target)
  by_cases he : a % 2359296 = 718831
  · have hd := Nat.mod_mod_of_dvd a (show 262144 ∣ 2359296 by decide)
    rw [he] at hd
    have hr : a % 262144 = 194543 := hd.symm
    refine triplingAgreement_of_minusSeventeenExit_of_contraction hp he ?_ hbelow
    intro c _ _ _ hsmall
    exact contracts c hsmall (Or.inr hr)
  by_cases hfree : TriplingFreePhaseBase a
  · have ha1 : 1 < a := by
      by_contra! h
      have heq : a = 1 := by omega
      subst a
      exact hcovered (Or.inl (Or.inr (Or.inl (by decide))))
    obtain ⟨g, u, hshape, hu, hphase⟩ := hfree
    obtain ⟨hc, hc9, hsmall⟩ := triplingFreePhase_smallerBase ha1 ha9 hshape
    exact triplingAgreement_of_freePhase hp hshape hu hphase
      (hbelow _ hc hc9 (contracts _ hsmall (Or.inl ⟨g, u, hshape, hu, hphase⟩)))
  · exact hs a ha ha9 hcovered hfree he hbelow

/-- The complementary step under the adaptive weight would prove the conjecture. -/
theorem collatz_of_adaptiveTriplingComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      TriplingAgreementBelowWith adaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 _ _
  exact triplingAgreement_of_adaptiveComplementWith adaptiveTriplingWeight_compatible
    (fun _ => le_rfl) hp hs hb hb9

#print axioms adaptiveTriplingWeight_compatible
#print axioms triplingAgreement_of_adaptiveComplementWith
#print axioms collatz_of_adaptiveTriplingComplement

end CollatzConjecture
