import Collatz.Community.Ledger.OneFamilySparseWeightThreeFlanks

namespace CollatzConjecture.OneFamilySparse12233TwoPorts
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

/-- Both original positive wallets on every lift of the retained row-12233 progression. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (113587702921656586+74793671549043867648*j)) :
    Q P (113587702921656586+74793671549043867648*j) := by
  have lo : P (113587702921656586+74793671549043867648*j) ↔ P 1 := by
    apply (move inv ((row 113587702921656586 74793671549043867648 23 3290392376180 2166612408926208 j (by decide) (by decide +kernel)).trans
      (row 192578977663 126806761930752 7 3290392376180 2166612408926208 j (by decide) (by decide +kernel)).symm)).trans
    apply price inv below <;> omega
  have hi : P (1022289326294909273+673143043941394808832*j) ↔ P 1 := by
    apply (move inv ((row 1022289326294909273 673143043941394808832 47 938048644847 617673396283947 j (by decide) (by decide +kernel)).trans
      (row 370587118951 244019119519584 5 938048644847 617673396283947 j (by decide) (by decide +kernel)).symm)).trans
    apply price inv below <;> omega
  change P (113587702921656586+74793671549043867648*j) ↔ P (9*(113587702921656586+74793671549043867648*j)-1)
  rw [show 9*(113587702921656586+74793671549043867648*j)-1=1022289326294909273+673143043941394808832*j by omega]
  exact lo.trans hi.symm

/-- The authentic catalogue row has parent base 27879850 and stride 17006112. -/
theorem original12233 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (27879850+17006112*(6679228203+4398046511104*j))) :
    Q P (27879850+17006112*(6679228203+4398046511104*j)) := by
  rw [show 27879850+17006112*(6679228203+4398046511104*j)=113587702921656586+74793671549043867648*j by omega] at below ⊢
  exact original j inv below

#print axioms original
#print axioms original12233
end CollatzConjecture.OneFamilySparse12233TwoPorts
