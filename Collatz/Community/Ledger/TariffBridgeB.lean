import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace TariffBridgeB

#check @CollatzConjecture.Row314ExternalBudget.Purchased
#check @CollatzConjecture.Row314PrepaidFrontier.NewPurchase
#check @CollatzConjecture.Row314PaidCrossed.PaidCrossed
#check @CollatzConjecture.ThreeLowPairRank.Q
#check @CollatzConjecture.shortcutStep
#check @CollatzConjecture.Row314CommonRank.parent

open CollatzConjecture.Row314CommonRank (parent)
open CollatzConjecture.ThreeLowPairRank (Q)

theorem not_source_of_external_purchased {h : ℕ}
    (hit : CollatzConjecture.Row314ExternalBudget.Purchased (parent h)) :
    ¬ CollatzConjecture.Row314ResidualBuyerRank.Source h :=
  fun src => src.external hit

theorem not_source_of_new_purchase {h : ℕ}
    (hit : CollatzConjecture.Row314PrepaidFrontier.NewPurchase (parent h)) :
    ¬ CollatzConjecture.Row314ResidualBuyerRank.Source h :=
  fun src => src.prepaid hit

theorem not_source_of_paid_crossed {h : ℕ}
    (hit : CollatzConjecture.Row314PaidCrossed.PaidCrossed
      CollatzConjecture.Row314PrepaidFrontier.old h) :
    ¬ CollatzConjecture.Row314ResidualBuyerRank.Source h :=
  fun src => src.crossed hit

def kelvinDonor (n : ℕ) : ℕ := 170422476850 + 61917364224 * n

theorem kelvinDonor_pos (n : ℕ) : 0 < kelvinDonor n := by
  unfold kelvinDonor; omega

theorem kelvinDonor_mod9 (n : ℕ) : kelvinDonor n % 9 = 1 := by
  unfold kelvinDonor; omega

theorem not_source_of_kelvin_receipt_checked {h n : ℕ}
    (hext : CollatzConjecture.Row314ExternalBudget.External (kelvinDonor n))
    (hprev : ¬ CollatzConjecture.Row314ExternalBudget.previous (kelvinDonor n) <
      CollatzConjecture.Row314ExternalBudget.previous (parent h))
    (hrank : CollatzConjecture.Row314ExternalBudget.rank (kelvinDonor n) <
      CollatzConjecture.Row314ExternalBudget.rank (parent h))
    (htrans : ∀ P : ℕ → Prop, (∀ m, P m ↔ P (CollatzConjecture.shortcutStep m)) →
      Q P (kelvinDonor n) → Q P (parent h)) :
    ¬ CollatzConjecture.Row314ResidualBuyerRank.Source h :=
  not_source_of_external_purchased
    ⟨kelvinDonor n, kelvinDonor_pos n, kelvinDonor_mod9 n, hext, hprev, hrank, htrans⟩

theorem not_source_of_kelvin_receipt_new_checked {h n : ℕ}
    (hold : ¬ CollatzConjecture.Row314PrepaidFrontier.old (kelvinDonor n) <
      CollatzConjecture.Row314PrepaidFrontier.old (parent h))
    (hrank : CollatzConjecture.Row314PrepaidFrontier.rank (kelvinDonor n) <
      CollatzConjecture.Row314PrepaidFrontier.rank (parent h))
    (htrans : ∀ P : ℕ → Prop, (∀ m, P m ↔ P (CollatzConjecture.shortcutStep m)) →
      Q P (kelvinDonor n) → Q P (parent h)) :
    ¬ CollatzConjecture.Row314ResidualBuyerRank.Source h :=
  not_source_of_new_purchase
    ⟨kelvinDonor n, kelvinDonor_pos n, kelvinDonor_mod9 n, hold, hrank, htrans⟩

end TariffBridgeB
