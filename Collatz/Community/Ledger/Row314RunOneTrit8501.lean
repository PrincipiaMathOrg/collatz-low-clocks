import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314RunOneTrit8501
open Row314DirectAffineCoupons (Bought val valid grant stock)
open Row314RunOneSourceOriginalClient (consume funded_of_witness selected_stock)
open Row314CommonRank (Below parent)

abbrev index (k : ℕ) := 8501 + 177147*k
abbrev owner (k : ℕ) := 273737926450 + 990677827584*index k
abbrev d : ℕ × ℕ := (130536661527664968634930,2720083094132915643088896)
abbrev s : ℕ × ℕ := (8422025950218034,175495605123022848)

theorem witness (k : ℕ) : Bought (owner k) := by
  have h : ∀ j, stock (val d j) ≤ 1 * val d j := by
    intro j
    have w := Row314Shared54Coupons.wallet7 (108063768618359 + 2251799813685248*j)
    have ix : val d j = 372019762 + 1207959552*(108063768618359 + 2251799813685248*j) := by
      dsimp [d,val]
      omega
    rw [ix, w, one_mul]
  have got := grant (s := s) (d := d) (hs := 24) (hd := 78) (fee := 1) (cross := false)
    h (by decide +kernel) k
  have same : val s k = owner k := by dsimp [val,s,owner,index]; omega
  rwa [same] at got

/-- A whole natural progression of original buyers on the common run-one tube. -/
theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(321148848+1162261467*index k)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(321148848+1162261467*index k))) := by
  refine consume _ ?_ inv prior
  intro h t atSource hit
  have eqn : t = index k := by omega
  subst t
  exact funded_of_witness atSource (selected_stock _) (witness k)

#print axioms witness
#print axioms original
end CollatzConjecture.Row314RunOneTrit8501
