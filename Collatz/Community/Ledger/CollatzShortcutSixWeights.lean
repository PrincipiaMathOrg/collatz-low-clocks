import Collatz.Community.Ledger.CollatzCoefficientForms
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

namespace CollatzConjecture.CollatzShortcutSixWeights
open CoefficientForms (shortcut)

def weight (y : Nat) : Nat :=
  match y%9 with
  | 1 => 1292 | 2 => 1816 | 4 => 1254 | 5 => 921 | 7 => 657 | 8 => 1759 | _ => 0

private def extra (y : Nat) : Prop := y%9=2 ∨ y%9=8
private instance (y : Nat) : Decidable (extra y) := inferInstanceAs (Decidable (_ ∨ _))

private theorem local_bound (y : Nat) :
    32 * (weight (2*y) + if extra y then weight ((2*y-1)/3) else 0) ≤ 45*weight y := by
  let r := y%27
  have bound : r < 27 := Nat.mod_lt _ (by decide)
  have q : y%9 = r%9 := by dsimp [r]; omega
  have d : (2*y)%9 = (2*r)%9 := by dsimp [r]; omega
  by_cases e : extra y
  · have er : r%9=2 ∨ r%9=8 := by simpa [extra,q] using e
    have o : ((2*y-1)/3)%9 = ((2*r-1)/3)%9 := by dsimp [r] at *; omega
    simp only [ite_eq_left e, weight, q, d, o]
    interval_cases r <;> first | decide | norm_num at er
  · simp only [ite_eq_right e, weight, q, d]
    interval_cases r <;> decide

private theorem pos_weight {y : Nat} (hu : y%3 ≠ 0) : 657 ≤ weight y := by
  have bound := Nat.mod_lt y (by decide : 0<9)
  have not3 : y%9 ≠ 3 := by omega
  have not6 : y%9 ≠ 6 := by omega
  have not0 : y%9 ≠ 0 := by omega
  unfold weight
  generalize eq : y%9 = r at *
  interval_cases r <;> first | decide | contradiction

/-- The finite tree of ternary units whose h-th ordinary shortcut iterate is y. -/
def tree : Nat → Nat → Finset Nat
  | 0, y => if y%3 = 0 then ∅ else {y}
  | h+1, y => tree h (2*y) ∪ (if extra y then tree h ((2*y-1)/3) else ∅)

private theorem unit_step {x : Nat} (hx : x%3 ≠ 0) : shortcut x%3 ≠ 0 := by
  change (if x%2=0 then x/2 else (3*x+1)/2)%3 ≠ 0
  split <;> omega

private theorem after_unit {x : Nat} (hx : x%3 ≠ 0) (h : Nat) : shortcut^[h] x %3 ≠ 0 := by
  induction h with
  | zero => exact hx
  | succ h ih => rw [Function.iterate_succ_apply']; exact unit_step ih

theorem mem_tree {x y h : Nat} (unit : x%3 ≠ 0) (hit : shortcut^[h] x = y) :
    x ∈ tree h y := by
  induction h generalizing y with
  | zero => change x=y at hit; subst y; simp [tree, unit]
  | succ h ih =>
    let z := shortcut^[h] x
    have zunit := after_unit unit h
    change z%3 ≠ 0 at zunit
    rw [Function.iterate_succ_apply'] at hit
    change (if z%2=0 then z/2 else (3*z+1)/2) = y at hit
    have low : x ∈ tree h z := ih rfl
    change x ∈ tree h (2*y) ∪ _
    by_cases ev : z%2=0
    · rw [ite_eq_left ev] at hit
      exact Finset.mem_union_left _ ((show z=2*y by omega) ▸ low)
    · rw [ite_eq_right ev] at hit
      have good : extra y := by unfold extra; omega
      have oddForm : z=(2*y-1)/3 := by omega
      exact Finset.mem_union_right _ (by simpa only [ite_eq_left good, ← oddForm] using low)

/-- A denominator-cleared pointwise bound for an actual depth-h inverse tree. -/
theorem tree_bound (h y : Nat) : 32^h * 657 * (tree h y).card ≤ 45^h * weight y := by
  induction h generalizing y with
  | zero =>
    by_cases unit : y%3=0
    · simp [tree,unit]
    · simpa [tree,unit] using pos_weight unit
  | succ h ih =>
    let a := (tree h (2*y)).card
    let b := if extra y then (tree h ((2*y-1)/3)).card else 0
    let w := if extra y then weight ((2*y-1)/3) else 0
    have cc : (tree (h+1) y).card ≤ a+b := by
      unfold tree
      by_cases e : extra y <;> simp [a,b,e,Finset.card_union_le]
    have hb : 32^h*657*b ≤ 45^h*w := by
      by_cases e : extra y <;> simp [b,w,e,ih]
    have ab := Nat.add_le_add (ih (2*y)) hb
    change 32^h*657*a + 32^h*657*b ≤ 45^h*weight (2*y) + 45^h*w at ab
    rw [←Nat.mul_add,←Nat.mul_add] at ab
    calc
      _ ≤ 32^(h+1)*657*(a+b) := Nat.mul_le_mul_left _ cc
      _ = 32*(32^h*657*(a+b)) := by rw [pow_succ]; ring
      _ ≤ 32*(45^h*(weight (2*y)+w)) := Nat.mul_le_mul_left _ ab
      _ = 45^h*(32*(weight (2*y)+w)) := by ring
      _ ≤ 45^h*(45*weight y) := Nat.mul_le_mul_left _ (local_bound y)
      _ = _ := by rw [pow_succ]; ring

private theorem two_values (k : Nat) : shortcut^[k] 1 = 1 ∨ shortcut^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with one|two
    · rw [one]; decide
    · rw [two]; decide

/-- All ternary units in S reach 1 within h ordinary steps. -/
theorem count (S : Finset Nat) (h : Nat)
    (arrive : ∀ x ∈ S, x%3 ≠ 0 ∧ ∃ t ≤ h, shortcut^[t] x = 1) :
    32^h*657*S.card ≤ 3108*45^h := by
  have sub : S ⊆ tree h 1 ∪ tree h 2 := by
    intro x hx
    obtain ⟨unit,t,ht,at_one⟩ := arrive x hx
    have padded : shortcut^[h] x = shortcut^[h-t] 1 := by
      rw [←at_one,←Function.iterate_add_apply, Nat.sub_add_cancel ht]
    rcases two_values (h-t) with a|b
    · exact Finset.mem_union_left _ (mem_tree unit (padded.trans a))
    · exact Finset.mem_union_right _ (mem_tree unit (padded.trans b))
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have two := Nat.add_le_add (tree_bound h 1) (tree_bound h 2)
  rw [←Nat.mul_add] at two
  calc
    _ ≤ 32^h*657*((tree h 1).card + (tree h 2).card) := Nat.mul_le_mul_left _ card
    _ ≤ _ := two
    _ = 3108*45^h := by change 45^h*1292+45^h*1816=3108*45^h; ring

/-- Squared form convenient for products across many distinct physical inputs. -/
theorem square_count (S : Finset Nat) (h : Nat)
    (arrive : ∀ x ∈ S, x%3 ≠ 0 ∧ ∃ t ≤ h, shortcut^[t] x = 1) :
    S.card^2 ≤ 25*2^h := by
  have hcount := count S h arrive
  have simple : 32^h*S.card ≤ 5*45^h := by
    rw [show 32^h*657*S.card=657*(32^h*S.card) by ring] at hcount
    omega
  have squared := Nat.pow_le_pow_left simple 2
  have growth := Nat.pow_le_pow_left (by decide : 45^2 ≤ 32^2*2) h
  have swap (a : Nat) : (a^2)^h = (a^h)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 h]
  rw [mul_pow,swap 45,swap 32] at growth
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (32^h)^2)
  calc
    (32^h)^2*S.card^2 = (32^h*S.card)^2 := by rw [mul_pow]
    _ ≤ (5*45^h)^2 := squared
    _ = 25*(45^h)^2 := by ring
    _ ≤ 25*((32^h)^2*2^h) := Nat.mul_le_mul_left _ growth
    _ = _ := by ring

#print axioms tree_bound
#print axioms count
#print axioms square_count
end CollatzConjecture.CollatzShortcutSixWeights
