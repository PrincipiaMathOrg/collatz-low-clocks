import Mathlib
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-! Transition predecessor own-one + Shield price cases,
abstract-price packaging (delegate lean-311f78634db1, source
thinking-k n-d161990aa0). The concrete price/old/L names live
only in the Ledger PowerDirectBid chain, whose direct import
duplicates Community definitions and blocks the Community
aggregate build (land checks a299d840/644055c2 compile alone
sorry-free but fail lake build Collatz.Community; no Community
PowerDirectBid copy exists). Price, old, L, Changed and Marked
therefore enter as explicit variables with the exact
kept/raised/unit hypothesis shapes used; instantiating them
with PowerOwnerRelease.price etc. is NOT done here. Guard hat
is the at_shield conclusion, explicit, NOT discharged (landed
at_shield needs not-Discounted, unlisted in the delegate
statement, name inaccessible from Community imports). Below
unproved; shape A neither excluded nor exhibited. Nothing here
proves S-cover, persistence, or Collatz. -/

namespace CollatzConjecture.TransitionPredecessorPricePkg

theorem caller_mod576 {b : ℕ}
    (h : Row314ConditionalInterior.Caller b) : b % 576 = 82 := by
  unfold Row314ConditionalInterior.Caller at h
  omega

theorem transition_caller_mod576 {b v : ℕ}
    (_ht : Row314ConditionalInterior.Transition b v)
    (hc : Row314ConditionalInterior.Caller b) : b % 576 = 82 :=
  caller_mod576 hc

variable {price old : ℕ → ℕ} {L : ℕ} {Changed Marked : ℕ → Prop}

theorem shield_price_cases {b : ℕ} (hb : b % 576 = 82)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hat : b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b →
      old b = L * b)
    (hraised : ∀ x, Changed x → price x = L * x)
    (hkept : ∀ x, ¬ Changed x → price x = old x)
    (hunit : ∀ x, Marked x → old x = x) :
    price b = b ∨ price b = L * b := by
  by_cases hC : Changed b
  · exact Or.inr (hraised b hC)
  · have hprice : price b = old b := hkept b hC
    by_cases hm : Marked b
    · exact Or.inl (hprice.trans (hunit b hm))
    · exact Or.inr (hprice.trans (hat hb hs))

theorem predecessor_price_gt {b v : ℕ}
    (ht : Row314ConditionalInterior.Transition b v)
    (hc : Row314ConditionalInterior.Caller b)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hat : b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b →
      old b = L * b)
    (hraised : ∀ x, Changed x → price x = L * x)
    (hkept : ∀ x, ¬ Changed x → price x = old x)
    (hunit : ∀ x, Marked x → old x = x)
    (hL : 0 < L)
    (hvb : v < b) :
    (price b = b ∨ price b = L * b) ∧ v < price b := by
  have hb : b % 576 = 82 := transition_caller_mod576 ht hc
  have hcases := shield_price_cases hb hs hat hraised hkept hunit
  refine ⟨hcases, ?_⟩
  rcases hcases with h | h <;> rw [h]
  · exact hvb
  · exact hvb.trans_le (Nat.le_mul_of_pos_left b hL)

end CollatzConjecture.TransitionPredecessorPricePkg
