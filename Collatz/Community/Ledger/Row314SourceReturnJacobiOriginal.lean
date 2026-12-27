import Collatz.Community.Ledger.Row314SourceReturn29Wallets
import Collatz.Community.Ledger.Row314SourceReturn39Wallets
import Collatz.Community.Ledger.Row314SourceReturn41Wallets

namespace CollatzConjecture.Row314SourceReturnJacobiOriginal
open Row314SourceReturnWallet (Offer check Reading)
def offers := Row314SourceReturn29Wallets.offers ++ Row314SourceReturn39Wallets.offers ++ Row314SourceReturn41Wallets.offers
theorem count : offers.length=82 := rfl
theorem verified : offers.all check = true := by
  simp only [offers,List.all_append,Row314SourceReturn29Wallets.verified,
    Row314SourceReturn39Wallets.verified,Row314SourceReturn41Wallets.verified, Bool.and_self]
theorem original {B : ℕ} (picked : ∃ c∈offers, Reading c B) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P B) :
    ThreeLowPairRank.Q P B := by
  obtain ⟨c,h,hit⟩ := picked
  exact Row314SourceReturnWallet.observed_original c (List.all_eq_true.mp verified c h) hit inv prior
#print axioms count
#print axioms original
end CollatzConjecture.Row314SourceReturnJacobiOriginal
