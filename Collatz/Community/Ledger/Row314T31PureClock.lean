import Collatz.Community.Ledger.Row314BoardM331ExactPrice
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314T31PureClock

open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314M331MiddleDonor (owner issuer stock owner_budget parent_issuer)
open Row314DirectAffineCoupons (Form val valid Bought grant)
open Row314PaidCrossed (PaidCrossed)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- The physical native issuer above the progression s=a+m*k. -/
def source (a m : ℕ) : Form := (owner a,36691771392*m)

private theorem origin (a m k : ℕ) : owner (a+m*k) = val (source a m) k := by
  simp only [Row314M331MiddleDonor.owner, source, val, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- An authentic strict 2^65 comparison fits the source's actual stock threshold. -/
theorem of_bought (s : ℕ) (w : Bought (owner s)) : PaidCrossed stock (issuer s) := by
  obtain ⟨d,pos,unit,less,paths⟩ := w
  have cheaper := less.trans_le (owner_budget s)
  rw [← parent_issuer s] at cheaper paths
  rcases paths with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,pos,unit,cheaper,lo,hi⟩)))
  · exact Or.inr ⟨d,pos,unit,cheaper,lo,hi⟩

/-- Two affine physical contacts at independently specified issuer and donor clocks.
The Boolean check includes strict origin price, stride price, unit and orientation. -/
theorem purchase (a m : ℕ) (d : Form) (hs hd fee : ℕ) (cross : Bool)
    (wallet : ∀ k, stock (val d k) ≤ fee*val d k)
    (verified : valid (source a m) d hs hd fee cross = true) (k : ℕ) :
    PaidCrossed stock (issuer (a+m*k)) := by
  apply of_bought
  rw [origin]
  exact grant wallet verified k

/-- An arbitrary checked native clock pair pays the original marked buyer at its own Below. -/
theorem original (a m : ℕ) (d : Form) (hs hd fee : ℕ) (cross : Bool)
    (wallet : ∀ k, stock (val d k) ≤ fee*val d k)
    (verified : valid (source a m) d hs hd fee cross = true)
    (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (a+m*k)))) : ThreeLowPairRank.Q P (buyer (markedIndex (a+m*k))) :=
  Row314BoardM331ExactPrice.physical inv _ (purchase a m d hs hd fee cross wallet verified k) below

private abbrev D : Form := (9289880867299996716850,10625324586456701730816)

private theorem registered (k : ℕ) : stock (val D k) ≤ 1*val D k := by
  have eqn : val D k = 269733682+301989888*(30762224950061+35184372088832*k) := by
    change 9289880867299996716850+10625324586456701730816*k = _
    ring
  rw [one_mul,eqn]
  exact (Row314Shared54Coupons.wallet24 _).le

/-- Original 1/47 straight comparison from the 3^14 level of the new portfolio. -/
theorem control : valid (source 4181821 (3^14)) D 1 47 1 false = true := by decide +kernel

theorem original4181821 (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (4181821+3^14*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (4181821+3^14*k))) :=
  original 4181821 (3^14) D 1 47 1 false registered control k inv below

#print axioms of_bought
#print axioms purchase
#print axioms original
#print axioms control
#print axioms original4181821

end CollatzConjecture.Row314T31PureClock
