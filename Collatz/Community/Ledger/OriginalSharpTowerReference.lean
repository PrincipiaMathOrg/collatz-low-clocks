import Collatz.Community.Ledger.OriginalDyadicOddTailStability

/-! # A dyadic reference at the least excluded integer fee

The finite certificate plus one repeating branch proves positive word
sources at every height of the odd run. The parent reference lies
strictly between 155669 and 155670. Its propagated upper reference
still leaves sufficient room below 155670 at every height.
-/
namespace CollatzConjecture.OriginalSharpTowerReference

open OriginalDyadicWordClearance (PositiveTail)
open OriginalDyadicOddTailStability (tree)
open private clearTail from Collatz.Community.Ledger.OriginalDyadicWordClearance
open private premature from Collatz.Community.Ledger.OriginalDyadicOddTailStability
open private Balance stable from Collatz.Community.Ledger.OriginalDyadicOddTailStability
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 7500000

def term (q S h : ℕ) := 3^h*S-2^(q+h)

theorem term_plus {q S : ℕ} (base : 2^q≤S) (h : ℕ) : term q S h+2^(q+h)=3^h*S := by
  unfold term
  apply Nat.sub_add_cancel
  rw [pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) h) base

private theorem advance {q S : ℕ} (base : 2^q≤S) (h : ℕ) :
    term q S (h+1)=3*term q S h+2^(q+h) := by
  have hi:=term_plus base (h+1)
  rw [←Nat.add_assoc,pow_succ' 2,pow_succ' 3,Nat.mul_assoc,←term_plus base] at hi
  omega

/-- A single stable reverse branch extends any finite start-up
certificate to all heights, with variable dyadic denominator. -/
theorem all_heights {q S c : ℕ} (base : 2^q≤S)
    (finite : ∀ h≤c,clearTail (q+h) (term q S h)=true)
    (branch : tree (q+c) (term q S (c+1)) 2=true) (h : ℕ) :
    PositiveTail (q+h) (term q S h) := by
  apply OriginalDyadicWordClearance.sound
  induction h with
  | zero => exact finite _ (Nat.zero_le _)
  | succ h ih =>
    by_cases short : h<c
    · exact finite _ (by omega)
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show c≤h by omega)
    have coord : Balance (q+c) t 2 (term q S (c+1)) (term q S (c+t+1)) := by
      unfold Balance
      calc
        _ = 3^(c+t+1)*S := by
          simpa only [show q+(c+t+1)=q+c+t+1 by omega,pow_succ' 2] using term_plus base (c+t+1)
        _ = _ := by
          rw [show c+t+1=t+(c+1) by omega,pow_add,Nat.mul_assoc,←term_plus base,
            show q+(c+1)=q+c+1 by omega,pow_succ' 2]
    have other:=stable branch (by decide) coord
    rw [show q+(c+t+1)=q+(c+t)+1 by omega,clearTail]
    split
    · rfl
    · rw [Bool.and_eq_true]
      refine ⟨by simpa only [Nat.add_assoc] using other,?_⟩
      split
      · rw [Bool.and_eq_true,advance base,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<3)]
        exact ⟨decide_eq_true (by omega),ih⟩
      · rfl

def Pulse (H B : ℕ) : Prop := 2^69*(8192*B+25) ≡ 1048579*3^50 [MOD 3^H]
abbrev initialNum : ℕ := 9*1048579*3^50-8417*2^69
abbrev mass : ℕ := 1048579*3^56+1341647*2^69
abbrev numerator := term 89 mass

theorem positive_initial : PositiveTail 82 initialNum := OriginalDyadicWordClearance.sound (by decide +kernel)

private theorem down {q S h : ℕ} (positiveBase : 2^q≤S)
    (after : clearTail (q+(h+1)) (term q S (h+1))=true) :
    clearTail (q+h) (term q S h)=true := by
  rw [←Nat.add_assoc,clearTail] at after
  split at after
  · rename_i high
    apply premature
    rw [pow_succ' 3,pow_succ' 2,advance positiveBase] at high
    omega
  · rw [Bool.and_eq_true] at after
    have odd : (term q S (h+1))%3=(2^(q+h))%3 := by rw [advance positiveBase];omega
    have child:=after.2
    rw [ite_eq_left odd,Bool.and_eq_true,advance positiveBase,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by decide : 0<3)] at child
    exact child.2

private theorem earlier_heights {q S h : ℕ} (positiveBase : 2^q≤S) (k : ℕ)
    (last : clearTail (q+(h+k)) (term q S (h+k))=true) : clearTail (q+h) (term q S h)=true := by
  induction k with
  | zero => exact last
  | succ k ih => exact ih (down positiveBase last)

private theorem tip : clearTail (89+20) (numerator 20)=true := by decide +kernel

private theorem branch : tree 109 (numerator 21) 2=true := by decide +kernel

theorem positive (h : ℕ) : PositiveTail (89+h) (numerator h) := by
  have base : 2^89 ≤ mass := by decide +kernel
  apply all_heights base (c:=20) _ branch h
  intro i hi
  exact earlier_heights base (20-i) (by rw [show i+(20-i)=20 by omega];exact tip)

theorem plus (h : ℕ) : numerator h+2^(89+h)=3^h*mass := term_plus (by decide +kernel) h

#print axioms all_heights
#print axioms positive_initial
#print axioms positive
end CollatzConjecture.OriginalSharpTowerReference
