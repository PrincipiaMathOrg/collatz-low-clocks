import Collatz.Community.Ledger.OneFamilySparseWeightThreeFlanks

namespace CollatzConjecture.OneFamilySparseRawLowerSection

open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseWeightThreeFlanks (selected label)
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

def buyer (k : ℕ) := 55852426 + 150994944*k

/-- One positive input pays the entire v = 387864 mod 2^20 lower port. -/
theorem lower (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer k)) : P (buyer k) ↔ P 1 := by
  apply (move inv ((row 55852426 150994944 24 809 2187 k (by decide) (by decide +kernel)).trans
    (row 159 432 4 809 2187 k (by decide) (by decide +kernel)).symm)).trans
  apply price inv below <;> (try dsimp [buyer]) <;> omega

theorem comparison (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer k)) :
    Q P (buyer k) ↔ (P (9 * buyer k - 1) ↔ P 1) := by
  change (P (buyer k) ↔ P (9*buyer k-1)) ↔ (P (9*buyer k-1) ↔ P 1)
  have lo := lower k inv below
  exact ⟨fun h => h.symm.trans lo, fun h => lo.trans h.symm⟩

/-- Every binary and ternary lift of v = 65399576 mod 2^26 at its actual Sparse price. -/
theorem original26 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (9417538954+9663676416*j)) :
    Q P (9417538954+9663676416*j) := by
  rw [show 9417538954+9663676416*j=buyer (62+64*j) by dsimp [buyer]; omega] at below ⊢
  apply (comparison _ inv below).mpr
  rw [show 9*buyer (62+64*j)-1=84757850585+86973087744*j by dsimp [buyer]; omega]
  apply (move inv ((row 84757850585 86973087744 30 57545 59049 j (by decide) (by decide +kernel)).trans
    (row 25575 26244 2 57545 59049 j (by decide) (by decide +kernel)).symm)).trans
  apply price inv below <;> (try dsimp [buyer]) <;> omega

/-- The signed coefficient at 69711+177147j chooses the upper label on the real v = 52816664 mod 2^27 section. -/
theorem original27 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (7605599626+19327352832*j)) :
    Q P (7605599626+19327352832*j) := by
  rw [show 7605599626+19327352832*j=buyer (50+128*j) by dsimp [buyer]; omega] at below ⊢
  apply (comparison _ inv below).mpr
  let F := 69711+177147*j
  have physical : P (9*buyer (50+128*j)-1) ↔ P (F-1) := by
    rw [show 9*buyer (50+128*j)-1=68450396633+173946175488*j by dsimp [buyer]; omega,
        show F-1=69710+177147*j by dsimp [F]; omega]
    exact move inv ((row 68450396633 173946175488 31 69710 177147 j (by decide) (by decide +kernel)).trans
      (row 69710 177147 0 69710 177147 j (by decide) (by decide +kernel)).symm)
  have hi : P (2*F-1) ↔ P 1 := by
    rw [show 2*F-1=139421+354294*j by dsimp [F]; omega]
    apply (move inv ((row 139421 354294 0 139421 354294 j (by decide) (by decide +kernel)).trans
      (row 10879 27648 9 139421 354294 j (by decide) (by decide +kernel)).symm)).trans
    apply price inv below <;> (try dsimp [buyer]) <;> omega
  apply (physical.trans (label F (by dsimp [F]; omega) inv)).trans
  exact OneFamilySparseWeightThreeFlanks.selected_paid inv below (by dsimp [F]; omega)
    (by dsimp [F,buyer]; omega) hi

#print axioms lower
#print axioms comparison
#print axioms original26
#print axioms original27

end CollatzConjecture.OneFamilySparseRawLowerSection
