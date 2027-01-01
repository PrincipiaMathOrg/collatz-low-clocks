import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314HeavyWords

/-!
Same-side persistence for the height-one residual, checked with Community imports. This reconstructs the
statements described by @kapoiosallos in n-57eb52548e, §1 (standalone
check b43a5925), with the Community port of the buyer rank.

The blocked side is fixed before choosing the scale. More generally,
every positive vertex at most twelve times the buyer in that funded
component has a heavy word at every eligible scale. Paths keep the
original absolute budget. No live comparison is discharged here.
-/

namespace CollatzConjecture.Row314GapSidePersistent

open Relation (EqvGen)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap intervalCost)
open Row314ResidualBuyerRank (Live live_facts)
open Row314FundedBasin (Path of_meets supports_iff_path)
open Row314SmallerTransfers (Meets)
open Row314HeavyWords (buyer period length lower upper shifts compress)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

variable {b c q x y : ℕ}

/-- No positive endpoint in the funded interval is accessible from x. -/
def Blocked (b x : ℕ) : Prop :=
  ∀ a, 0 < a → a ≤ previous b / intervalCost → ¬ Path previous (previous b) x a

def LowerBlocked (b : ℕ) : Prop := Blocked b b
def UpperBlocked (b : ℕ) : Prop := Blocked b (9*b-1)

theorem gap_iff : Gap b ↔ LowerBlocked b ∨ UpperBlocked b := Iff.rfl

theorem physical (one : b % 576 = 82) : b ≤ previous b :=
  Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra one)

theorem along (blocked : Blocked b x) (route : Path previous (previous b) x y) :
    Blocked b y := fun a ap fit tail => blocked a ap fit (EqvGen.trans _ _ _ route tail)

theorem above_of_path (blocked : Blocked b x) (route : Path previous (previous b) x y)
    (yp : 0 < y) (i : ℕ) : previous b / intervalCost < shortcutStep^[i] y := by
  apply Nat.lt_of_not_ge
  intro small
  have hit : Meets y (shortcutStep^[i] y) := ⟨i,0,rfl⟩
  exact along blocked route _ (Monks.shortcut_iterate_pos yp i) small (of_meets hit)

theorem lower_orbit_above (bp : 0 < b) (blocked : LowerBlocked b) (i : ℕ) :
    previous b / intervalCost < shortcutStep^[i] b :=
  above_of_path blocked (EqvGen.refl b) bp i

theorem upper_orbit_above (bp : 0 < b) (blocked : UpperBlocked b) (i : ℕ) :
    previous b / intervalCost < shortcutStep^[i] (9*b-1) :=
  above_of_path blocked (EqvGen.refl (9*b-1)) (by omega) i

theorem funded_edge (cp : 0 < c) (unit : c % 9 = 1) (fee : previous c < previous b) :
    Path previous (previous b) c (9*c-1) :=
  (supports_iff_path ..).mp (fun _ _ below => below c cp unit fee)

/-- Either contact transfers exclusion to both endpoints of a funded comparison.
The interval still belongs to b. -/
theorem reroute (blocked : Blocked b x) (cp : 0 < c) (unit : c % 9 = 1)
    (fee : previous c < previous b) (touch : Meets x c ∨ Meets x (9*c-1)) :
    Blocked b c ∧ Blocked b (9*c-1) := by
  have edge := funded_edge cp unit fee
  rcases touch with lo | hi
  · have stop := along blocked (of_meets lo)
    exact ⟨stop, along stop edge⟩
  · have stop := along blocked (of_meets hi)
    exact ⟨along stop (EqvGen.symm _ _ edge), stop⟩

theorem reroute_lower (blocked : LowerBlocked b) (cp : 0 < c) (unit : c % 9 = 1)
    (fee : previous c < previous b) (touch : Meets b c ∨ Meets b (9*c-1)) (i : ℕ) :
    previous b / intervalCost < shortcutStep^[i] c ∧
    previous b / intervalCost < shortcutStep^[i] (9*c-1) := by
  obtain ⟨lo,hi⟩ := reroute blocked cp unit fee touch
  exact ⟨above_of_path lo (EqvGen.refl c) cp i,
    above_of_path hi (EqvGen.refl (9*c-1)) (by omega) i⟩

theorem reroute_upper (blocked : UpperBlocked b) (cp : 0 < c) (unit : c % 9 = 1)
    (fee : previous c < previous b)
    (touch : Meets (9*b-1) c ∨ Meets (9*b-1) (9*c-1)) (i : ℕ) :
    previous b / intervalCost < shortcutStep^[i] c ∧
    previous b / intervalCost < shortcutStep^[i] (9*c-1) := by
  obtain ⟨lo,hi⟩ := reroute blocked cp unit fee touch
  exact ⟨above_of_path lo (EqvGen.refl c) cp i,
    above_of_path hi (EqvGen.refl (9*c-1)) (by omega) i⟩

/-- The obstruction propagates through arbitrary funded paths, with no
bound on their length. The scale condition concerns b, even for y ≠ b. -/
theorem path_heavy {n : ℕ} (one : b % 576 = 82) (blocked : Blocked b x)
    (route : Path previous (previous b) x y) (yp : 0 < y) (size : y ≤ 12*b)
    (big : 2746 ≤ n) (room : period n ≤ b) :
    21*n < shortcutOddCount (length n) y := by
  apply Nat.lt_of_not_ge
  intro light
  have low : intervalCost * shortcutStep^[length n] y ≤ previous b :=
    Nat.le_trans (Nat.le_of_lt (compress big room size light)) (physical one)
  have pos : 0 < intervalCost := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  apply (Nat.not_le_of_lt (above_of_path blocked route yp (length n)))
  exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact low)

/-- The side is chosen outside the quantifier over eligible scales. -/
def Persistent (q a s : ℕ) : Prop :=
  ∀ n, 2746 ≤ n → period n ≤ buyer q →
    21*n < shortcutOddCount (length n) (a+s*q)

theorem lower_persistent (blocked : LowerBlocked (buyer q)) :
    Persistent q 107 729 := by
  intro n big room
  have touch : Meets (buyer q) (lower q) := ⟨6,0,(shifts q).1⟩
  exact path_heavy (y:=lower q) (by unfold buyer; omega) blocked (of_meets touch)
    (by unfold lower; omega) (by unfold lower buyer; omega) big room

theorem upper_persistent (blocked : UpperBlocked (buyer q)) :
    Persistent q 935 6561 := by
  intro n big room
  have touch : Meets (9*buyer q-1) (upper q) := ⟨6,0,(shifts q).2⟩
  exact path_heavy (y:=upper q) (by unfold buyer; omega) blocked (of_meets touch)
    (by unfold upper; omega) (by unfold upper buyer; omega) big room

theorem live_side (live : Live b) :
    ∃ q, b = buyer q ∧
      ((LowerBlocked b ∧ Persistent q 107 729) ∨ (UpperBlocked b ∧ Persistent q 935 6561)) := by
  obtain ⟨one,gap,_⟩ := live_facts live
  have eq : b = buyer (b/576) := by unfold buyer; omega
  refine ⟨b/576,eq,?_⟩
  rcases gap_iff.mp gap with lo | hi
  · exact Or.inl ⟨lo,lower_persistent (q:=b/576) (by rw [← eq]; exact lo)⟩
  · exact Or.inr ⟨hi,upper_persistent (q:=b/576) (by rw [← eq]; exact hi)⟩

theorem gap_of_small (small : previous b < intervalCost) :
    LowerBlocked b ∧ UpperBlocked b := by
  have empty : previous b / intervalCost = 0 := Nat.div_eq_of_lt small
  have all (x : ℕ) : Blocked b x := by
    intro a ap fit _
    rw [empty] at fit
    exact (Nat.not_le_of_lt ap) fit
  exact ⟨all b, all (9*b-1)⟩

/-- Two light windows on opposite sides refute Live. Their lengths
can be chosen independently. -/
theorem two_light {i j : ℕ} (ib : 2746 ≤ i) (ir : period i ≤ buyer q)
    (jb : 2746 ≤ j) (jr : period j ≤ buyer q)
    (lo : shortcutOddCount (length i) (lower q) ≤ 21*i)
    (hi : shortcutOddCount (length j) (upper q) ≤ 21*j) :
    ¬ Live (buyer q) := by
  intro live
  rcases gap_iff.mp (live_facts live).2.1 with left | right
  · exact (Nat.not_le_of_lt (lower_persistent left i ib ir)) lo
  · exact (Nat.not_le_of_lt (upper_persistent right j jb jr)) hi

#print axioms gap_iff
#print axioms physical
#print axioms lower_orbit_above
#print axioms upper_orbit_above
#print axioms reroute_lower
#print axioms reroute_upper
#print axioms path_heavy
#print axioms lower_persistent
#print axioms upper_persistent
#print axioms live_side
#print axioms gap_of_small
#print axioms two_light
end CollatzConjecture.Row314GapSidePersistent
