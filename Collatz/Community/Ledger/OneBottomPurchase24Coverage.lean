import Collatz.Community.Ledger.OneBottomPurchase24
import Collatz.Community.Ledger.OneBottomExactCount

namespace CollatzConjecture.OneBottomPurchase24Coverage
open Function Finset
open OneBottomTransport (d G)
open OneBottomPurchase24 (hit24)

set_option maxHeartbeats 1200000


theorem hit24_iff_leaf (q : ℕ) :
    hit24 q ↔ OneBottomExactCount.leaf 17 OneBottomExactCount.lower q =
      OneBottomExactCount.leaf 17 OneBottomExactCount.upper q := by
  let r := q % 2^17
  have hitIff (s : ℕ) :
      shortcutStep^[24] (9*d s-1) = shortcutStep^[36] (9*G s-1) ↔
      OneBottomExactCount.leaf 17 OneBottomExactCount.lower s =
        OneBottomExactCount.leaf 17 OneBottomExactCount.upper s :=
    OneBottomExactCount.contact_iff 17 s OneBottomExactCount.clean24
  have period :
      (OneBottomExactCount.leaf 17 OneBottomExactCount.lower r =
        OneBottomExactCount.leaf 17 OneBottomExactCount.upper r) ↔
      (OneBottomExactCount.leaf 17 OneBottomExactCount.lower q =
        OneBottomExactCount.leaf 17 OneBottomExactCount.upper q) := by
    simp only [r, OneBottomExactCount.leaf_mod_period]
  rw [← period, ← hitIff]
  change OneBottomTransport.check 17 r = true ↔ _
  constructor
  · exact fun h => (of_decide_eq_true h).1
  · intro h
    have leaf := (hitIff r).mp h
    have lifted := (hitIff (r + 2^17*1)).mpr (by
      rw [OneBottomExactCount.leaf_add_period, OneBottomExactCount.leaf_add_period]
      exact leaf)
    have lowForm : 9*d (r + 2^17*1)-1 = (9*d r-1) + 2^24*243 := by
      unfold d
      omega
    have highForm : 9*G (r + 2^17*1)-1 = (9*G r-1) + 2^36*81 := by
      unfold G
      omega
    rw [lowForm, highForm, shortcutIterate_add_pow, shortcutIterate_add_pow, h] at lifted
    have slope : 3 * shortcutSlope 24 (9*d r-1) = shortcutSlope 36 (9*G r-1) := by
      omega
    exact decide_eq_true ⟨h, slope⟩

theorem purchased_residue_count :
    ((Finset.range (2^17)).filter hit24).card = 3223 := by
  have filters : (Finset.range (2^17)).filter hit24 =
      (Finset.range (2^17)).filter (fun q =>
        OneBottomExactCount.leaf 17 OneBottomExactCount.lower q =
          OneBottomExactCount.leaf 17 OneBottomExactCount.upper q) := by
    ext q
    simp only [mem_filter, hit24_iff_leaf]
  exact (congrArg Finset.card filters).trans OneBottomExactCount.bounded_contact24_count

#print axioms hit24_iff_leaf
#print axioms purchased_residue_count
end CollatzConjecture.OneBottomPurchase24Coverage
