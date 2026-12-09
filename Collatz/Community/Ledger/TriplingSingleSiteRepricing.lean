import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture.TriplingSingleSiteRepricing

/-- Assign the least compatible weight to one site. -/
def reset (W : ℕ → ℕ) (c n : ℕ) : ℕ :=
  if n = c then extendedTriplingWeight c else W n

theorem compatible {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (c : ℕ) :
    TriplingRaisedWeightCompatible (reset W c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases h : n = c
    · subst n
      simp [reset]
    · simpa [reset, h] using hw.1 n
  · intro n
    by_cases h : n = c
    · subst n
      simpa [reset] using (hw.1 c).trans (hw.2.1 c)
    · simpa [reset, h] using hw.2.1 n
  · intro n raw safe residue
    by_cases h : n = c
    · subst n
      simp [reset, raw]
    · simpa [reset, h] using hw.2.2 n raw safe residue

/-- All strict predecessors at the reset site come from the original induction hypothesis. -/
theorem below_reset {W : ℕ → ℕ} {P : ℕ → Prop} {B c : ℕ}
    (below : TriplingAgreementBelowWith W P B) (price : extendedTriplingWeight c ≤ W B) :
    TriplingAgreementBelowWith (reset W c) P c := by
  intro a pos adm lt
  by_cases h : a = c
  · subst a
    exact (Nat.lt_irrefl _ lt).elim
  · apply below a pos adm
    exact (show W a < extendedTriplingWeight c by simpa [reset, h] using lt).trans_le price

/-- A result uniform in the compatible weight transfers at its least allowed price. -/
theorem of_local {W : ℕ → ℕ} {P : ℕ → Prop} {B c : ℕ} {result : Prop}
    (hw : TriplingRaisedWeightCompatible W) (below : TriplingAgreementBelowWith W P B)
    (price : extendedTriplingWeight c ≤ W B)
    (solve : ∀ V : ℕ → ℕ, TriplingRaisedWeightCompatible V →
      TriplingAgreementBelowWith V P c → result) : result :=
  solve (reset W c) (compatible hw c) (below_reset below price)

/-- A raw-light site below the numerical parent meets the original price bound. -/
theorem of_raw {W : ℕ → ℕ} {P : ℕ → Prop} {B c : ℕ} {result : Prop}
    (hw : TriplingRaisedWeightCompatible W) (below : TriplingAgreementBelowWith W P B)
    (raw : extendedTriplingWeight c = c) (less : c ≤ B)
    (solve : ∀ V : ℕ → ℕ, TriplingRaisedWeightCompatible V →
      TriplingAgreementBelowWith V P c → result) : result := by
  apply of_local hw below (c := c) _ solve
  rw [raw]
  exact less.trans ((extendedTriplingWeight_ge B).trans (hw.1 B))

#print axioms compatible
#print axioms below_reset
#print axioms of_local
#print axioms of_raw

end CollatzConjecture.TriplingSingleSiteRepricing
