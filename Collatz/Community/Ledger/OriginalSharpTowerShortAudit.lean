import Collatz.Community.Ledger.OriginalDyadicFourthPriceBarrier

/-! # A finite inverse certificate at the first integer fee above 155669

The target is the upper state 176 steps into the long odd run. The list
of reachable maxima for the available clock is built once and passed
down the inverse tree.
-/
namespace CollatzConjecture.OriginalSharpTowerShortAudit

open Function
open private limit excludes excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

abbrev anchor : ℕ :=
  8519666605675019490763107315709809797155232616275989464661084318697217893258572360261147773080840677301955385576634850362801549
abbrev rate : ℕ := 8705306727385122343360714906406066031

private def ceilings (m : ℕ) : ℕ→List ℕ
  | 0 => []
  | d+1 => limit m (d+1)::ceilings m d

private def check (m : ℕ) : List ℕ→ℕ→Bool
  | [],x => decide (m<x)
  | cap::cs,x => if x ≤ m then false else
      if x%3=0 ∨ cap<x then true else
      check m cs (2*x) && (if x%3=2 then check m cs ((2*x-1)/3) else true)

private theorem same (m k : ℕ) : ∀ a,check m (ceilings m k) a=excludes m k a := by
  induction k with
  | zero => exact fun _=>rfl
  | succ k ih =>
    intro a
    simp only [ceilings,check,excludes,ih]

private abbrev wallet := anchor/rate

private def spine : ℕ→ℕ
  | 0 => anchor
  | i+1 => (2*spine i-1)/3

private def side (i : ℕ) : Bool :=
  decide (wallet<spine i) && check wallet (ceilings wallet (264-i)) (2*spine i)

private abbrev Group (g : ℕ) := ∀ i : Fin 16,side (16*g+i.val)=true

private theorem group0 : Group 0 := by intro i;fin_cases i <;> decide +kernel
private theorem group1 : Group 1 := by intro i;fin_cases i <;> decide +kernel
private theorem group2 : Group 2 := by intro i;fin_cases i <;> decide +kernel
private theorem group3 : Group 3 := by intro i;fin_cases i <;> decide +kernel
private theorem group4 : Group 4 := by intro i;fin_cases i <;> decide +kernel
private theorem group5 : Group 5 := by intro i;fin_cases i <;> decide +kernel
private theorem group6 : Group 6 := by intro i;fin_cases i <;> decide +kernel
private theorem group7 : Group 7 := by intro i;fin_cases i <;> decide +kernel
private theorem group8 : Group 8 := by intro i;fin_cases i <;> decide +kernel
private theorem group9 : Group 9 := by intro i;fin_cases i <;> decide +kernel
private theorem group10 : Group 10 := by intro i;fin_cases i <;> decide +kernel

private theorem checked {i : ℕ} (lt : i<176) : side i=true := by
  have allg : ∀ g : Fin 11,Group g.val := by
    intro g;fin_cases g
    exacts [group0,group1,group2,group3,group4,group5,group6,group7,group8,group9,group10]
  have yes:=allg ⟨i/16,by omega⟩ ⟨i%16,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.div_add_mod] using yes

private theorem tip : check wallet (ceilings wallet 89) (spine 176)=true := by decide +kernel

private theorem assemble (r i : ℕ) (level : r+i=176) :
    check wallet (ceilings wallet (265-i)) (spine i)=true := by
  induction r generalizing i with
  | zero => simpa only [show i=176 by omega] using tip
  | succ r ih =>
    have left:=checked (by omega : i<176)
    rw [side,Bool.and_eq_true,decide_eq_true_eq] at left
    rw [show 265-i=264-i+1 by omega,ceilings,check,ite_eq_right (by omega : ¬spine i ≤ wallet)]
    split
    · rfl
    · rw [Bool.and_eq_true]
      refine ⟨left.2,?_⟩
      split
      · simpa only [show 265-(i+1)=264-i by omega,spine] using ih (i+1) (by omega)
      · rfl

private theorem audit : check wallet (ceilings wallet 265) anchor=true := assemble 176 0 rfl

theorem missing {z j : ℕ} (cheap : z≤anchor/rate) (time : j≤265) : T^[j] z≠anchor :=
  excludes_sound ((same ..) ▸ audit) cheap time

#print axioms missing
end CollatzConjecture.OriginalSharpTowerShortAudit
