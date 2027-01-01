import Collatz.Community.Ledger.PureSignedOffsetShape
import Collatz.Community.Ledger.CommonRankIndependentWall

namespace CollatzConjecture.PureSignedOffsetBudget
open Function ScaledSignedPeriodicPump PureSignedOffsetShape
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private negative_step from Collatz.Community.Ledger.PureSignedOffsetShape

theorem evens_le (n : ℕ) (x : ℤ) : evenClocks n x≤n := by
  induction n generalizing x with
  | zero => simp [evenClocks]
  | succ n ih =>
    have h := ih (step 1 x)
    unfold evenClocks
    split <;> omega

theorem slope_eq (n : ℕ) (x : ℤ) :
    ScaledSignedPeriodicPump.slope 1 n x=(3:ℤ)^(n-evenClocks n x) := by
  induction n generalizing x with
  | zero => simp [ScaledSignedPeriodicPump.slope,evenClocks]
  | succ n ih =>
    have h := evens_le n (step 1 x)
    by_cases parity : x%2=0
    · simp only [ScaledSignedPeriodicPump.slope,evenClocks,parity,ite_true,one_mul,ih]
      rw [show n+1-(1+evenClocks n (step 1 x))=n-evenClocks n (step 1 x) by omega]
    · simp only [ScaledSignedPeriodicPump.slope,evenClocks,parity,ite_false,zero_add,ih]
      rw [show n+1-evenClocks n (step 1 x)=n-evenClocks n (step 1 x)+1 by omega,pow_succ]
      ring

theorem negative_iter (n : ℕ) (x : ℤ) (hx : x<0) : (step 1)^[n] x<0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih (step 1 x) (negative_step x hx)

theorem leadingExponentGap (e f x l r R : ℕ)
    (hl : l≤R) (hr : r≤R) (hx : x+1≤3^f)
    (contact : shortcutStep^[l] (3^e-1)=shortcutStep^[r] x) : e≤f+R := by
  let y := shortcutStep^[r] x
  have base : 1≤(3:ℕ)^e := Nat.succ_le_of_lt (by positivity)
  have powTwo : 1≤(2:ℕ)^R := Nat.succ_le_of_lt (Nat.two_pow_pos _)
  have lower := minimum (3^e-1) l
  rw [contact] at lower
  change 3^e-1≤2^l*y at lower
  have lower' : 3^e-1≤2^R*y :=
    lower.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))
  have lower'' : 3^e≤2^R*(y+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have upper := upper_bound x r
  change 2^r*(y+1)≤3^r*(x+1) at upper
  have expR : R-r+r=R := Nat.sub_add_cancel hr
  have mulR : (2:ℕ)^R=2^(R-r)*2^r := by rw [←pow_add,expR]
  have p : (2:ℕ)^(R-r)≤3^(R-r) :=
    Nat.pow_le_pow_left (by decide) _
  have upper' : 2^R*(y+1)≤3^(f+R) := calc
    _ = 2^(R-r)*(2^r*(y+1)) := by rw [mulR,mul_assoc]
    _ ≤ 2^(R-r)*(3^r*(x+1)) := Nat.mul_le_mul_left _ upper
    _ ≤ 3^(R-r)*(3^r*(x+1)) := Nat.mul_le_mul_right _ p
    _ = 3^R*(x+1) := by rw [←mul_assoc,←pow_add,expR]
    _ ≤ 3^R*3^f := Nat.mul_le_mul_left _ hx
    _ = _ := by rw [←pow_add,add_comm]
  have valid := lower''.trans upper'
  by_contra h
  have tooLarge : (3:ℕ)^(f+R+1)≤3^e :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at tooLarge
  have positive : 0<(3:ℕ)^(f+R) := by positivity
  omega

theorem directBudget (A d δ l r R : ℕ) (hd : 0<d) (fit : d<2^A)
    (Amin : 4≤A+δ) (hl : l≤R) (hr : r≤R)
    (contact : shortcutStep^[l] (3^(A+δ-4)-1)=
       shortcutStep^[r] (shortcutStep^[A] (2^A-d))) :
    δ+evenClocks A (-(d:ℤ))≤R+4 := by
  have cast := signedExit A d 1 (by simpa using fit.le)
  simp only [Nat.mul_one, Nat.cast_one, mul_one, slope_eq] at cast
  have neg := negative_iter A (-(d:ℤ)) (by push_cast; omega)
  have upperZ : (↑(shortcutStep^[A] (2^A-d)):ℤ)+1≤
      (3:ℤ)^(A-evenClocks A (-(d:ℤ))) := by omega
  have upper : shortcutStep^[A] (2^A-d)+1≤
      (3:ℕ)^(A-evenClocks A (-(d:ℤ))) := by exact_mod_cast upperZ
  have gap := leadingExponentGap _ _ _ _ _ _ hl hr upper contact
  have ev := evens_le A (-(d:ℤ))
  omega

theorem crossedBudget (A d δ l r R : ℕ) (fit : d<2^A)
    (Amin : 4≤A+δ) (hl : l≤R) (hr : r≤R)
    (contact : shortcutStep^[l] (3^(A+δ-4)-1)=
       shortcutStep^[r] (shortcutStep^[A] (9*(2^A-d)-1))) :
    δ+evenClocks A (-((9*d+1:ℕ):ℤ))≤R+6 := by
  obtain ⟨_,cast⟩ := fixedOffsetExits A d fit
  rw [slope_eq] at cast
  let j := evenClocks A (-((9*d+1:ℕ):ℤ))
  have neg : (step 1)^[A] (-((9*d+1:ℕ):ℤ))<0 :=
    negative_iter A _ (by push_cast; omega)
  have p : (3:ℤ)^(2+(A-j))=9*3^(A-j) := by rw [pow_add]; norm_num
  have upperZ : (↑(shortcutStep^[A] (9*(2^A-d)-1)):ℤ)+1≤(3:ℤ)^(2+(A-j)) := by
    rw [p]
    change _ = (step 1)^[A] (-((9*d+1:ℕ):ℤ))+9*3^(A-j) at cast
    omega
  have upper : shortcutStep^[A] (9*(2^A-d)-1)+1≤(3:ℕ)^(2+(A-j)) := by exact_mod_cast upperZ
  have gap := leadingExponentGap _ _ _ _ _ _ hl hr upper contact
  have ev : j≤A := evens_le A _
  change δ+j≤R+6
  omega

#print axioms evens_le
#print axioms slope_eq
#print axioms leadingExponentGap
#print axioms directBudget
#print axioms crossedBudget
end CollatzConjecture.PureSignedOffsetBudget
