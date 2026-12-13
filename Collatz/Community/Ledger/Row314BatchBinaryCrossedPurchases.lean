import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314CrossedBinaryBook
import Collatz.Community.Ledger.Row314BatchSeedCriterion

namespace CollatzConjecture.Row314BatchBinaryCrossedPurchases

open Row314CrossedBinaryBook (buyer helper p)
open Row314BatchPointed (Callback Discounted weight)
open Row314CommonRank (parent Guard Below Paid)
open ThreeLowPairRank (Q)
open Original54CrossedRank (Swapped)
open Row314RepriceLower (DirectImages)
open private shield_stock ordinary_price marked_price from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

inductive Phase : ℕ → Prop where
  | row31 (v : ℕ) : Phase (54+243*v)
  | row35 (v : ℕ) : Phase (216+243*v)
  | row29 (v : ℕ) : Phase (1318+2187*v)

theorem images {t : ℕ} (hit : Phase t) : DirectImages (buyer t) ∧ DirectImages (helper t) := by
  cases hit with
  | row31 v =>
    constructor
    · convert DirectImages.ray31 (6+32*v) using 1 <;> simp only [buyer,p] <;> omega
    · convert DirectImages.ray18 (6+32*v) using 1 <;> simp only [helper,p] <;> omega
  | row35 v =>
    constructor
    · convert DirectImages.ray35 (27+32*v) using 1 <;> simp only [buyer,p] <;> omega
    · convert DirectImages.ray23 (27+32*v) using 1 <;> simp only [helper,p] <;> omega
  | row29 v =>
    constructor
    · convert DirectImages.ray29 (307+512*v) using 1 <;> simp only [buyer,p] <;> omega
    · convert DirectImages.ray17 (307+512*v) using 1 <;> simp only [helper,p] <;> omega

theorem price {t : ℕ} (phase : Phase t) (unmarked : ¬Discounted (buyer t)) :
    weight (helper t) < weight (buyer t) := by
  classical
  obtain ⟨b,c⟩ := images phase
  have bs := shield_stock (x:=buyer t) (by simp only [buyer,p]; omega) (Row314CarrySixShield.direct b)
  have cs := shield_stock (x:=helper t) (by simp only [helper,p]; omega) (Row314CarrySixShield.direct c)
  have small : helper t < buyer t := by simp only [helper,buyer,p]; omega
  have kp : 0 < Row314CostedPointed.K := Nat.succ_pos _
  rw [ordinary_price unmarked,bs]
  by_cases marked : Discounted (helper t)
  · rw [marked_price marked]
    exact small.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (Nat.le_mul_of_pos_left _ kp))
  · rw [ordinary_price marked,cs]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by decide)) kp

theorem purchase {t : ℕ} (hit : Row314CrossedBinaryBook.Covered t) (phase : Phase t)
    (unmarked : ¬Discounted (buyer t)) : Swapped weight (buyer t) :=
  Row314CrossedBinaryBook.swap hit (price phase unmarked)

abbrev index (t : ℕ) := 2*(649475213+1207959552*t)

theorem physical (t : ℕ) : parent (index t) = buyer t := by
  simp only [parent,index,buyer,p]
  omega

def Covered (h : ℕ) : Prop := ∃ t, h=index t ∧ Row314CrossedBinaryBook.Covered t ∧
  Phase t ∧ ¬Discounted (buyer t)

theorem cover {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : Below weight P (parent h)) :
    Q P (parent h) := by
  obtain ⟨t,rfl,cell,phase,unmarked⟩ := hit
  rw [physical] at below ⊢
  exact Original54CrossedRank.buy inv (purchase cell phase unmarked) below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314BatchSeedCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro all h guard cb unpaid seed _ below
    exact all h guard cb unpaid seed below
  · intro rest h guard cb unpaid seed below
    by_cases hit : Covered h
    · exact cover hit inv below
    · exact rest h guard cb unpaid seed hit below

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.collatz_iff.trans (remaining_iff invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (remaining_iff invariant)

#print axioms purchase
#print axioms cover
#print axioms collatz_iff
end CollatzConjecture.Row314BatchBinaryCrossedPurchases
