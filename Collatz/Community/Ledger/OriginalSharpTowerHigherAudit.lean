import Collatz.Community.Ledger.OriginalSharpTowerShortAudit
import Collatz.Community.Ledger.OriginalSharpTowerReference

/-! # The doubled neighbour at the exit of the odd run

Its dyadic reference has denominator exponent 88. Positivity at every
height follows from the finite initial check and its stable reverse branch.
The short prefix calculation at height 176 uses the full original fee.
-/
namespace CollatzConjecture.OriginalSharpTowerHigherAudit

open Function
open OriginalSharpTowerReference (mass term all_heights)
open OriginalDyadicWordClearance (PositiveTail)
open OriginalDyadicOddTailStability (tree)
open private clearTail from Collatz.Community.Ledger.OriginalDyadicWordClearance
open private earlier_heights from Collatz.Community.Ledger.OriginalSharpTowerReference
open private check same ceilings from Collatz.Community.Ledger.OriginalSharpTowerShortAudit
open private excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

private theorem tip_clear : clearTail (88+20) (term 88 mass 20)=true := by decide +kernel
private theorem branch : tree 108 (term 88 mass 21) 2=true := by decide +kernel

theorem positive (h : ℕ) : PositiveTail (88+h) (term 88 mass h) := by
  have base : 2^88 ≤ mass := by decide +kernel
  apply all_heights base (c:=20) _ branch h
  intro i hi
  exact earlier_heights base (20-i) (by rw [show i+(20-i)=20 by omega];exact tip_clear)

abbrev anchor : ℕ :=
  622713002514000331452355691134199019127447389766304790789622081856035681086988168761868612599644689296996694145525775189444041
abbrev rate : ℕ := 17410613454770244686721429812812132064

private abbrev wallet := anchor/rate

private def spine : ℕ→ℕ
  | 0 => anchor
  | i+1 => (2*spine i-1)/3

private def side (i : ℕ) : Bool :=
  decide (wallet<spine i) && check wallet (ceilings wallet (263-i)) (2*spine i)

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

private theorem tip : check wallet (ceilings wallet 88) (spine 176)=true := by decide +kernel

private theorem assemble (r i : ℕ) (level : r+i=176) :
    check wallet (ceilings wallet (264-i)) (spine i)=true := by
  induction r generalizing i with
  | zero => simpa only [show i=176 by omega] using tip
  | succ r ih =>
    have left:=checked (by omega : i<176)
    rw [side,Bool.and_eq_true,decide_eq_true_eq] at left
    rw [show 264-i=263-i+1 by omega,ceilings,check,ite_eq_right (by omega : ¬spine i ≤ wallet)]
    split
    · rfl
    · rw [Bool.and_eq_true]
      refine ⟨left.2,?_⟩
      split
      · simpa only [show 264-(i+1)=263-i by omega,spine] using ih (i+1) (by omega)
      · rfl

private theorem audit : check wallet (ceilings wallet 264) anchor=true := assemble 176 0 rfl

theorem missing {z j : ℕ} (cheap : z≤anchor/rate) (time : j≤264) : T^[j] z≠anchor :=
  excludes_sound ((same ..) ▸ audit) cheap time

#print axioms positive
#print axioms missing
end CollatzConjecture.OriginalSharpTowerHigherAudit
