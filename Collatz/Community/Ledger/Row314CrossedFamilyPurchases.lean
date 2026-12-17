import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314CrossedShieldGeometry
import Collatz.Community.Ledger.Row314CrossedCarryCatalog
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.Row314CrossedFamilyPurchases

open Row314BatchCrossedShield (buyer helper contacts)
open Row314CrossedCarryCore (Risk)
open Row314BatchPointed (Discounted weight Callback)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent Below)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open Original54CrossedRank (Swapped)
open ThreeLowPairRank (Q)
open private shield_stock ordinary_price marked_price from Collatz.Community.Ledger.Row314BatchCrossedShield

abbrev index (u : ℕ) := 3714869530+19327352832*u

theorem physical (u : ℕ) : parent (index u)=buyer u := by
  change 82+288*(3714869530+19327352832*u)=1069882424722+5566277615616*u; omega

/-- A Shield caller elsewhere on this chart brings a Shield helper, at the original
external source of its cheapness. The exception is a named gate with a specific price test. -/
theorem shield_transfer {u : ℕ} (hit : Shield (buyer u)) (safe : ¬Risk u) : Shield (helper u) := by
  generalize eq : buyer u=x at hit
  cases hit with
  | seed prior reason =>
    rcases reason with direct | ⟨b,price,edge⟩
    · rw [←eq] at direct
      exact Row314CarrySixShield.direct (Row314CrossedShieldGeometry.direct_transfer direct)
    · rw [←eq] at edge
      exact Row314CrossedCarryCore.carry Row314CrossedCarryCatalog.registered price edge safe
  | next prior transition =>
    rw [←eq] at transition
    exact (Row314CrossedShieldGeometry.buyer_no_transition transition).elim

private theorem bphase (u : ℕ) : buyer u%576=82 := by
  change (1069882424722+5566277615616*u)%576=82; omega

private theorem cphase (u : ℕ) : helper u%576=82 := by
  change (237751649938+1236950581248*u)%576=82; omega

private theorem physical_order (u : ℕ) : helper u<buyer u := by
  change 237751649938+1236950581248*u < 1069882424722+5566277615616*u; omega

private theorem swap {W : ℕ → ℕ} {u : ℕ} (lt : W (helper u)<W (buyer u)) : Swapped W (buyer u) := by
  refine ⟨helper u,30,31,36,37,?_,?_,lt,(contacts u).1,(contacts u).2⟩
  · change 0<237751649938+1236950581248*u; omega
  · change (237751649938+1236950581248*u)%9=1; omega

private theorem promoted_price {b : ℕ} (addr : b%576=82) (sh : Shield b) (E : ℕ → Prop) (L : ℕ) :
    Row314MiddleRaise.weight E L b=2^30*b := by
  have live : Live b := by
    have eq : b=parent (2*(b/576)) := by unfold parent; omega
    rw [eq]; exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  change ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ b=_
  rw [ThreeRow314Price.at_open314 live (by omega),Row314MiddleRaise.non_five (by omega),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_low grade addr sh]
  rfl

theorem buyer_purchase {u : ℕ} (sh : Shield (buyer u)) (safe : ¬Risk u) (E : ℕ → Prop) (L : ℕ) :
    Swapped (Row314MiddleRaise.weight E L) (buyer u) := by
  apply swap
  rw [promoted_price (bphase u) sh E L,promoted_price (cphase u) (shield_transfer sh safe) E L]
  exact Nat.mul_lt_mul_of_pos_left (physical_order u) (by decide)

theorem batch_purchase {u : ℕ} (sh : Shield (buyer u)) (safe : ¬Risk u)
    (unmarked : ¬Discounted (buyer u)) : Swapped weight (buyer u) := by
  apply swap
  have small := physical_order u
  have kp : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [ordinary_price unmarked,shield_stock (bphase u) sh]
  by_cases cm : Discounted (helper u)
  · rw [marked_price cm]
    exact small.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (Nat.le_mul_of_pos_left _ kp))
  · rw [ordinary_price cm,shield_stock (cphase u) (shield_transfer sh safe)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by decide)) kp

/-- Once graph exclusion is known, every active height-one caller on this family
is on the Shield, so the complementary cases require no separate footprint premise. -/
theorem callback_purchase {u : ℕ} (cb : Callback (index u)) (safe : ¬Risk u)
    (unmarked : ¬Discounted (buyer u)) : Swapped weight (buyer u) := by
  rcases cb with ⟨res,_⟩|mark
  · rcases res.1 with ⟨_,sh⟩|⟨five,_⟩
    · change Shield (parent (index u)) at sh
      rw [physical] at sh; exact batch_purchase sh safe unmarked
    · unfold index at five; omega
  · rw [physical] at mark; exact (unmarked mark).elim

#print axioms shield_transfer
#print axioms buyer_purchase
#print axioms callback_purchase
end CollatzConjecture.Row314CrossedFamilyPurchases
