import Collatz.Community.Ledger.Axis36ReturnPrice

namespace CollatzConjecture.Row314OriginalShieldSeed

open Row314CommonRank (parent Paid Below)
open Axis36ShortReturn (Unmarked)
open Row314CrossedFloorBatchCriterion (weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314PositiveSeedNeighborhoods (Ready)
open Row314CostedPointed (K)
open Row314SeedLapDescent (buyer helper)
open ThreeLowPairRank (Q)
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private actual_even shield_rate from Collatz.Community.Ledger.Axis36ShortReturn
open private bounds rate from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private loop_of_cycle from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

theorem on_ray {a j r t base step : ℕ} (member : ∃ k, parent a = base + step*k)
    (multiple : step ∣ 288*2^j*3^r) (stock : ∀ k, Shield (base + step*k)) :
    Shield (parent (helper a j r t)) := by
  obtain ⟨n,head⟩ := member
  obtain ⟨k,displacement⟩ := multiple
  rw [(forms a j r t).1,head,show 3^r*(288*2^j*t) = (288*2^j*3^r)*t by ring,displacement]
  convert stock (n+k*t) using 1 <;> ring

private theorem caller {a j : ℕ} (even : a % 2 = 0) (jpos : 0 < j) (r t : ℕ) :
    parent (helper a j r t) % 576 = 82 ∧ parent (buyer a j r t) % 576 = 82 := by
  obtain ⟨x,hx⟩ : ∃ x, a=2*x := ⟨a/2, by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, j=q+1 := ⟨j-1, by omega⟩
  rw [(forms a (q+1) r t).1,(forms a (q+1) r t).2,hx,pow_succ 2 q]
  have val : parent (2*x)=82+576*x := by unfold parent; ring
  rw [val]
  constructor
  · rw [show 82+576*x+3^r*(288*(2^q*2)*t)=82+576*(x+3^r*2^q*t) by ring]
    simp
  · rw [show 82+576*x+4^r*(288*(2^q*2)*t)=82+576*(x+4^r*2^q*t) by ring]
    simp

theorem short_paid {a j r t : ℕ} (even : a % 2 = 0) (jpos : 0 < j)
    (ready : Ready a j) (rpos : 0 < r) (pos : 0 < t) (stock : Shield (parent (helper a j r t)))
    (unmarked : Unmarked (parent (buyer a j r t))) : Paid weight (buyer a j r t) := by
  obtain ⟨hc,hb⟩ := caller even jpos r t
  exact Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2) r t weight
    (Axis36ShortReturn.cheaper hc hb stock unmarked (Row314SeedLapDescent.smaller a j r t rpos pos))

theorem gap : (K*2^30)*(3^865+1) ≤ 4^865 ∧ 4^864 < (K*2^30)*(3^864+1) := by decide +kernel

theorem paid865 {a j t : ℕ} (even : a % 2 = 0) (jpos : 0 < j)
    (ready : Ready a j) (size : parent a ≤ 288*2^j) (pos : 0 < t)
    (stock : Shield (parent (helper a j 865 t))) : Paid weight (buyer a j 865 t) := by
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2) 865 t weight
  obtain ⟨hc,hb⟩ := caller even jpos 865 t
  rw [actual_even hc,actual_even hb]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (shield_rate hc stock))
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (bounds _).1)
  rw [(forms a j 865 t).1,(forms a j 865 t).2]
  let D := 288*2^j*t
  have head : parent a ≤ D := size.trans (Nat.le_mul_of_pos_right _ pos)
  have positive : 0 < parent a := by unfold parent; omega
  change K*2^30*(parent a+3^865*D) < 1*(parent a+4^865*D)
  calc
    K*2^30*(parent a+3^865*D) ≤ K*2^30*(D+3^865*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = (K*2^30*(3^865+1))*D := by ring
    _ ≤ 4^865*D := Nat.mul_le_mul_right _ gap.1
    _ < 1*(parent a+4^865*D) := by rw [one_mul]; omega

theorem whole865 {a j base step : ℕ} (even : a % 2 = 0) (jpos : 0 < j)
    (ready : Ready a j) (size : parent a ≤ 288*2^j)
    (member : ∃ k, parent a = base + step*k) (multiple : step ∣ 288*2^j*3^865)
    (stock : ∀ k, Shield (base+step*k)) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (buyer a j 865 t))) : Q P (parent (buyer a j 865 t)) := by
  rcases Nat.eq_zero_or_pos t with z|pos
  · subst t
    simpa [buyer] using Row314PositiveSeedNeighborhoods.centre ready inv
  · exact Row314CommonRank.pay inv (paid865 even jpos ready size pos (on_ray member multiple stock)) below

/-- A registered donor on ray 10. The receiver may have the genuine discount. -/
theorem ray10 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (buyer 535264434 133 865 t))) :
    Q P (parent (buyer 535264434 133 865 t)) := by
  have center : Ready 535264434 133 := by decide +kernel
  exact whole865 (a := 535264434) (j := 133) (base := 154156157074) (step := 77309411328)
    (by decide) (by decide) center (by decide +kernel) ⟨0, by decide +kernel⟩
    (by decide +kernel) (fun k => Row314CarrySixShield.direct (.ray10 k)) t inv below

#print axioms on_ray
#print axioms short_paid
#print axioms gap
#print axioms paid865
#print axioms whole865
#print axioms ray10
end CollatzConjecture.Row314OriginalShieldSeed
