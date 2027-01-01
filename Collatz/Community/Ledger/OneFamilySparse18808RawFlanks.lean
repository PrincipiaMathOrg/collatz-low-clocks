import Collatz.Community.Ledger.OneFamilySparseWeightThreeFlanks

namespace CollatzConjecture.OneFamilySparse18808RawFlanks
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseWeightThreeFlanks (selected label)
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

def buyer (j : ℕ) : ℕ := 93058877373834+140737488355328*j
def degree (j : ℕ) : ℕ := 768514124+1162261467*j

/-- Two original interval inputs and the unconditional two-flank coefficient theorem. -/
theorem raw_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  let F := degree j
  have lo : P (buyer j) ↔ P 1 := by
    apply (move inv ((row 93058877373834 140737488355328 24 1347858143 2038431744 j (by decide) (by decide +kernel)).trans
      (row 399365375 603979776 3 1347858143 2038431744 j (by decide) (by decide +kernel)).symm)).trans
    exact price inv below (by omega) (by dsimp [buyer]; omega)
  have receiver : P (9*buyer j-1) ↔ P (F-1) := by
    rw [show 9*buyer j-1=837529896364505+1266637395197952*j by dsimp [buyer]; omega,
        show F-1=768514123+1162261467*j by dsimp [F,degree]; omega]
    exact move inv ((row 837529896364505 1266637395197952 47 768514123 1162261467 j (by decide) (by decide +kernel)).trans
      (row 768514123 1162261467 0 768514123 1162261467 j (by decide) (by decide +kernel)).symm)
  have upper : P (2*F-1) ↔ P (319853055+483729408*j) := by
    rw [show 2*F-1=1537028247+2324522934*j by dsimp [F,degree]; omega]
    exact move inv ((row 1537028247 2324522934 1 2305542371 3486784401 j (by decide) (by decide +kernel)).trans
      (row 319853055 483729408 13 2305542371 3486784401 j (by decide) (by decide +kernel)).symm)
  have funded : P (selected F) ↔ P 1 := by
    exact OneFamilySparseWeightThreeFlanks.selected_paid inv below (by dsimp [F,degree]; omega)
      (by dsimp [F,degree,buyer]; omega) (upper.trans (price inv below (by omega) (by dsimp [buyer]; omega)))
  exact lo.trans ((receiver.trans (label F (by dsimp [F,degree]; omega) inv)).trans funded).symm

/-- Original row 18808 for the full native progression, including its least natural cofactor. -/
theorem original29983 (j : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(29983+32768*j))) :
    Q P (326743752981898+253613523861504*(29983+32768*j)) := by
  have e : 326743752981898+253613523861504*(29983+32768*j)=buyer (54032+59049*j) := by dsimp [buyer]; omega
  rw [e] at below ⊢
  exact raw_original _ inv below

#print axioms raw_original
#print axioms original29983
end CollatzConjecture.OneFamilySparse18808RawFlanks
