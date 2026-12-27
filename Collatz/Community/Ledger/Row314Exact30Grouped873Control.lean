import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30P00873To00877Original

namespace CollatzConjecture.Row314Exact30Grouped873Control

open Row314Exact30CoupledRays (Page Ray On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00873ViaPortable.coupons, fun _ h => Row314Exact30Physical32D542D647Page00873ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00874ViaPortable.coupons, fun _ h => Row314Exact30Physical32D542D647Page00874ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00875ViaPortable.coupons, fun _ h => Row314Exact30Physical32D542D647Page00875ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00876ViaPortable.coupons, fun _ h => Row314Exact30Physical32D542D647Page00876ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00877ViaPortable.coupons, fun _ h => Row314Exact30Physical32D542D647Page00877ViaPortable.authentic h⟩]

/-- Progressions paid by a single original donor for both physical signs. -/
def rays : List Ray := domains pages []

def contains (t : Nat) : Bool :=
  rays.any fun r => decide (t = r.1 + r.2 * ((t - r.1) / r.2))

theorem original {t : Nat} (covered : On rays t) {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original covered inv below

theorem original_on_residue {t : Nat} (h : contains t = true) {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) := by
  obtain ⟨r, member, hit⟩ := List.any_eq_true.mp h
  exact original ⟨r, member, _, of_decide_eq_true hit⟩ inv below

#print axioms original
#print axioms original_on_residue

end CollatzConjecture.Row314Exact30Grouped873Control
