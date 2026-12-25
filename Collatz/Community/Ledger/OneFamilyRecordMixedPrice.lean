import Collatz.Community.Ledger.OneFamilySparseMaximumIssuersCatalogue

namespace CollatzConjecture.OneFamilyRecordMixedPrice

open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseMaximumIssuers (comparison18717 issuer18717)
open OneFamilySparseMaximumIssuersCatalogue (catalogue)
open private row label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

def rowIndex (k : ℕ) := 8165 + 177147*k
def issuer (k : ℕ) := 877814131483 + 19042491875328*k
def sender (k : ℕ) := 810958440447 + 17592186044416*k
def buyer (k : ℕ) := 196608*issuer k + 212362

private theorem row_source (k : ℕ) : 113994523+107495424*rowIndex k = issuer k := by
  dsimp [rowIndex,issuer]; omega

private theorem row_buyer (k : ℕ) : 22412235390346+21134460321792*rowIndex k = buyer k := by
  dsimp [buyer,issuer,rowIndex]; omega

/-- The published all-owner test forces the original source's full size guard. -/
theorem retained (k : ℕ) (hit : TriplingMersenneSupport.S (buyer k)) :
    drops (issuer k) (Nat.size (issuer k)) (issuer k) = false := by
  rw [← row_buyer] at hit
  simpa only [row_source] using issuer18717 catalogue (rowIndex k) hit

/-- An all-lift incoming ordinary path fits the original universal interval. -/
theorem contact (k : ℕ) : shortcutStep^[30] (sender k) = issuer k ∧
    196609*sender k ≤ buyer k := by
  constructor
  · exact row 810958440447 17592186044416 30 877814131483 19042491875328 k
      (by decide) (by decide +kernel)
  · dsimp [sender,buyer,issuer]; omega

/-- Original Q for the entire pure-trit section of R18717. The published
comparison obtains the earlier sibling from the same genuine live issuer. -/
theorem original (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer k)) : Q P (buyer k) := by
  have h := comparison18717 catalogue (rowIndex k) inv (row_buyer k ▸ below)
  rw [row_buyer,row_source] at h
  apply h.mpr
  have lab := label inv 30 (sender k)
  rw [(contact k).1] at lab
  exact lab.symm.trans (price inv below (by dsimp [sender]; omega) (contact k).2)

def mixedSource (t : ℕ) :=
  256767140431910619731520446200721766566887622843446125462904635667905637378843 +
  2005408458470672852335248878819236390690541164942903912890067956944001520631808*t

/-- The literal two-prime section is an arithmetic restriction of the trit result. -/
theorem original_mixed (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (196608*mixedSource t + 212362)) :
    Q P (196608*mixedSource t + 212362) := by
  let k := 13483904423484906913245953359934259857197874509282689276392820495 +
    105312291668557186697918027683670432318895095400549111254310977536*t
  have b : 196608*mixedSource t + 212362 = buyer k := by
    dsimp [mixedSource,buyer,issuer,k]; omega
  rw [b] at below ⊢
  exact original k inv below

#print axioms retained
#print axioms contact
#print axioms original
#print axioms original_mixed

end CollatzConjecture.OneFamilyRecordMixedPrice
