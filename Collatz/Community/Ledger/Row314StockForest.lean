import Collatz.Community.Ledger.Row314MergeForest
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314StockForest

open Row314MergeForest (Offer Ready low high Tape visit key view)
open ThreeHeightSixGateCertificates (Form value)
open Row314PositiveFloor (Pool Ticket cheap)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314CertifiedBudgetRank (Supports)
open Row314Ray40Price (buyer)
open Row314Ray29Transfer (B)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {n i j : ℕ} {r x : Offer}

/-- The tests are on the original, unsplit parameter. Only the
constant inequality is strict. -/
def Fits (r x : Offer) : Prop :=
  0 < x.1.constant ∧ 2^x.2 ∣ x.1.slope ∧
  x.1.constant < 2^30*r.1.constant ∧ x.1.slope ≤ 2^30*r.1.slope

instance (r x : Offer) : Decidable (Fits r x) := by
  unfold Fits
  infer_instance

abbrev Item (r : Offer) :=
  {x : Offer // Fits r x ∧ ∀ u, Ticket (value x.1 u)}

theorem fee (e : Item r) (n : ℕ) :
    old (value e.val.1 n) ≤ K*value e.val.1 n :=
  Row314PositiveFloor.cap (e.property.2 n)

theorem fits (p : Fits r x) (n : ℕ) :
    value x.1 n < 2^30*value r.1 n := by
  unfold value
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le p.2.2.1 (Nat.mul_le_mul_right n p.2.2.2)

def menu {r : Offer} : List (Item r) → ℕ → Offer
  | [], _ => (⟨0,0⟩,0)
  | e::_, 0 => e.val
  | _::s, i+1 => menu s i

theorem available (inv : Inv P) (pool : Pool P (old (value r.1 n)))
    (budget : L*value r.1 n ≤ old (value r.1 n))
    (xs : List (Item r)) (i : ℕ) : Ready P n (menu xs i) := by
  induction xs generalizing i with
  | nil => exact Iff.rfl
  | cons e xs ih =>
    cases i with
    | zero =>
      have ok := e.property.1
      exact (Row314MergeForest.lifted inv e.val ok.1 ok.2.1).mp
        (cheap pool (e.property.2 n) (fits ok n) budget)
    | succ i => exact ih i

/-- A single finite object with each offer carrying its own validated
catalogue witness. No coverage assumption about predicates occurs here. -/
def Certificate (r : Offer) :=
  ∃ (xs : List (Item r)) (height : ℕ) (t : Tape),
    visit height (view r (menu xs)) key t=some []

theorem supports (proof : Certificate r)
    (positive : 0 < r.1.constant) (clock : 2^r.2 ∣ r.1.slope)
    (budget : L*value r.1 n ≤ old (value r.1 n)) :
    Supports old (value r.1 n) (old (value r.1 n)) := by
  obtain ⟨xs,h,t,run⟩ := proof
  intro P inv pool
  exact Row314MergeForest.payment inv positive clock run (available inv pool budget xs)

abbrev ray40 : Offer := (⟨27023769890578,21134460321792⟩,30)
abbrev ray29 : Offer := (⟨5004055690642,2972033482752⟩,24)

theorem price40 (t : ℕ) : old (buyer t)=K*(2^30*buyer t) := by
  rw [original_buyer,L,Nat.mul_assoc]

theorem price29 (t : ℕ) : old (B t)=K*(2^30*B t) := by
  rw [Row314UnitContacts.price29,L,Nat.mul_assoc]

theorem support40 (c : Certificate ray40) (t : ℕ) :
    Supports old (buyer t) (old (buyer t)) :=
  supports (n:=t) c (by decide +kernel) (by decide +kernel) (original_buyer t).ge

theorem support29 (c : Certificate ray29) (t : ℕ) :
    Supports old (B t) (old (B t)) :=
  supports (n:=t) c (by decide +kernel) (by decide +kernel) (Row314UnitContacts.price29 t).ge

theorem step40 (c : Certificate ray40) (inv : Inv P) (t : ℕ) :
    Below rank P (buyer t) → Q P (buyer t) :=
  (Row314CriticalHead.step inv _).mp (support40 c t P inv)

theorem step29 (c : Certificate ray29) (inv : Inv P) (t : ℕ) :
    Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (support29 c t P inv)

theorem sparse40 (c : Certificate ray40) (t : ℕ) : Row314CommonSparse.Paid (buyer t) :=
  fun _ inv => Row314CommonSparse.replay (b:=buyer t) (by unfold buyer;omega) inv (step40 c inv t)

theorem sparse29 (c : Certificate ray29) (t : ℕ) : Row314CommonSparse.Paid (B t) :=
  fun _ inv => Row314CommonSparse.replay (b:=B t) (by unfold B;omega) inv (step29 c inv t)

def Outside (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) → (∀ t, parent h≠buyer t) →
    Below rank P (parent h) → Q P (parent h)

theorem off40 (inv : Inv P) (c : Certificate ray40) :
    Row314Ray40ThreeGates.Remaining P ↔ Outside P := by
  constructor
  · intro all h src np miss
    exact all h src np (fun t eq => (miss t eq).elim)
  intro rest h src np _
  by_cases e : ∃ t, parent h=buyer t
  · obtain ⟨t,addr⟩ := e
    rw [addr]
    exact step40 c inv t
  exact rest h src np (fun t eq => e ⟨t,eq⟩)

theorem open_steps_iff (c : Certificate ray40) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (off40 reachesOne_shortcut_invariant c)

def Both (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h≠buyer t) → (∀ t, parent h≠B t) →
    Below rank P (parent h) → Q P (parent h)

theorem reduce (inv : Inv P) (c : Certificate ray40) (d : Certificate ray29) :
    Row314FilteredPairs.Original P ↔ Both P := by
  refine ⟨fun all h a _ _ => all h a,?_⟩
  intro rest h a
  by_cases f : ∃ t, parent h=buyer t
  · obtain ⟨t,addr⟩ := f
    rw [addr]
    exact step40 c inv t
  by_cases g : ∃ t, parent h=B t
  · obtain ⟨t,addr⟩ := g
    rw [addr]
    exact step29 d inv t
  exact rest h a (fun t e => f ⟨t,e⟩) (fun t e => g ⟨t,e⟩)

theorem both_iff (c : Certificate ray40) (d : Certificate ray29) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Both ReachesOne :=
  Row314FilteredPairs.open_steps_iff.trans (reduce reachesOne_shortcut_invariant c d)

#print axioms fee
#print axioms available
#print axioms supports
#print axioms price40
#print axioms price29
#print axioms support40
#print axioms support29
#print axioms step40
#print axioms step29
#print axioms sparse40
#print axioms sparse29
#print axioms open_steps_iff
#print axioms both_iff
end CollatzConjecture.Row314StockForest
