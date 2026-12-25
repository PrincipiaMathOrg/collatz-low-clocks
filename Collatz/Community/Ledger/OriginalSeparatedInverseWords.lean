import Collatz.Community.Ledger.OriginalExpandingPairDescent
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # Ordinary inverse words at an affine endpoint of a repeated reduction

The stationary signed center decides the ordinary inverse address of each
word within the available ternary precision. Its affine slope decides the
original price as soon as the parent exceeds the explicit offset error.
This applies to the lower, upper and bank targets of the two separated
original-pair reductions.
-/
namespace CollatzConjecture.OriginalSeparatedInverseWords

open OriginalSeparatedCycleBlocks (Parameters Certified Run)
open OriginalExpandingPairDescent (fee)
open TriplingPhysicalBitHorizonWords (odds offset Route route_iff odds_le)
open TriplingInverseWordFirstAddress (Address Good address_iff_source)
open private centered from Collatz.Community.Ledger.OriginalExpandingPairDescent
set_option Elab.async false
set_option maxRecDepth 12000

structure Arm where
  multiplier : ℕ
  shift : ℕ

def Arm.target (a : Arm) (P : ℕ) := a.multiplier*P-a.shift
def Arm.numerator (a : Arm) (f : Parameters) := a.multiplier*f.intercept+f.den*a.shift
def Arm.Address (a : Arm) (f : Parameters) (w : List Bool) : Prop :=
  3^(odds w) ∣ 2^w.length*a.numerator f+f.den*offset w
def Arm.Paid (a : Arm) (P : ℕ) (w : List Bool) : Prop :=
  ∃ y>0, fee*y≤P ∧ Route w y (a.target P)
def Arm.Test (a : Arm) (f : Parameters) (w : List Bool) : Prop :=
  a.Address f w ∧ Good (a.multiplier*fee) w

theorem mass {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up) (way : Run f H k P Z) :
    3^(f.odds*k)*f.mass Z=2^(f.period*k)*f.mass P := by
  induction way with
  | zero => simp
  | @succ k P C Z p edge tail ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_add,pow_add]
    calc
      _ = 3^f.odds*(3^(f.odds*k)*f.mass Z) := by ring
      _ = 2^(f.period*k)*(3^f.odds*f.mass C) := by rw [ih];ring
      _ = _ := by rw [centered cert edge];ring

theorem ternary {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up) (way : Run f H k P Z) :
    3^(f.odds*k) ∣ f.mass P :=
  ((by decide : Nat.Coprime 3 2).pow (f.odds*k) (f.period*k)).dvd_of_dvd_mul_left ⟨_,(mass cert way).symm⟩

theorem arm_ternary {f : Parameters} {lo up H k P Z n : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (a : Arm) (inRange : a.shift≤a.multiplier*P) (factor : 3^n ∣ a.multiplier) :
    3^(f.odds*k+n) ∣ f.den*a.target P+a.numerator f := by
  have eqn : a.target P+a.shift=a.multiplier*P := Nat.sub_add_cancel inRange
  have scaled:=congrArg (f.den*·) eqn
  have total : f.den*a.target P+a.numerator f=a.multiplier*f.mass P := by
    unfold Arm.numerator Parameters.mass
    rw [Nat.mul_add] at scaled
    linear_combination scaled
  rw [total,pow_add,Nat.mul_comm a.multiplier]
  exact Nat.mul_dvd_mul (ternary cert way) factor

private theorem center_iff {x D N : ℕ} (w : List Bool) (cop : Nat.Coprime 3 D)
    (near : 3^(odds w) ∣ D*x+N) :
    (3^(odds w) ∣ 2^w.length*N+D*offset w) ↔ Address w x := by
  let M:=3^(odds w)
  let A:=2^w.length
  have hx : D*(A*x)+A*N ≡ 0 [MOD M] := by
    have mult:=Nat.modEq_zero_iff_dvd.mpr (near.mul_left A)
    convert mult using 1;ring
  have atOffset : 3^(odds w)∣2^w.length*N+D*offset w ↔ D*offset w+A*N ≡ 0 [MOD M] := by
    rw [Nat.modEq_zero_iff_dvd,Nat.add_comm]
  constructor
  · intro given
    exact Nat.ModEq.cancel_left_of_coprime (cop.pow_left _) (Nat.ModEq.add_right_cancel' (A*N)
      (hx.trans (atOffset.mp given).symm))
  · intro addr
    have same : D*(A*x) ≡ D*offset w [MOD M] := addr.mul_left _
    exact atOffset.mpr ((same.add_right (A*N)).symm.trans hx)

theorem source_iff {f : Parameters} {lo up H k P Z n : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (unit : Nat.Coprime 3 f.den) (a : Arm)
    (pos : a.shift<a.multiplier*P) (factor : 3^n∣a.multiplier) (w : List Bool) (room : odds w≤f.odds*k+n) :
    (∃ y>0, Route w y (a.target P)) ↔ a.Address f w :=
  (address_iff_source w (Nat.sub_pos_of_lt pos)).symm.trans
    (center_iff w unit ((pow_dvd_pow 3 room).trans (arm_ternary cert way a pos.le factor))).symm

private theorem price {a : Arm} {P y : ℕ} {w : List Bool} (pos : 0<a.multiplier)
    (rate : Good (a.multiplier*fee) w) (route : Route w y (a.target P)) : fee*y≤P := by
  have hit:=(route_iff ..).mp route
  have bound : 3^(odds w)*y ≤ 2^w.length*a.target P := by omega
  change a.multiplier*fee*2^w.length≤3^(odds w) at rate
  apply Nat.le_of_mul_le_mul_left (c:=a.multiplier*2^w.length) _ (by positivity)
  calc
    _ = (a.multiplier*fee*2^w.length)*y := by ring
    _ ≤ 2^w.length*a.target P := (Nat.mul_le_mul_right y rate).trans bound
    _ ≤ 2^w.length*(a.multiplier*P) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = _ := by ring

private theorem rate_of_paid {a : Arm} {P : ℕ} {w : List Bool} (inRange : a.shift≤a.multiplier*P)
    (large : fee*(2^w.length*a.shift+offset w)<P) (paid : a.Paid P w) : Good (a.multiplier*fee) w := by
  obtain ⟨y,_,pay,route⟩:=paid
  let A:=2^w.length
  let G:=3^(odds w)
  have eqn : a.target P+a.shift=a.multiplier*P := Nat.sub_add_cancel inRange
  have hit : A*a.target P=G*y+offset w := (route_iff ..).mp route
  have bound : (a.multiplier*fee*A)*P ≤ G*P+fee*(A*a.shift+offset w) := calc
    _ = fee*(A*(a.target P+a.shift)) := by rw [eqn];ring
    _ = G*(fee*y)+fee*(A*a.shift+offset w) := by rw [Nat.mul_add,hit];ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ pay) _
  change a.multiplier*fee*A ≤ G
  by_contra! short
  have less:=Nat.mul_le_mul_right P (show G+1≤a.multiplier*fee*A from short)
  rw [Nat.add_mul,Nat.one_mul] at less
  change fee*(A*a.shift+offset w)<P at large
  omega

theorem paid_iff {f : Parameters} {lo up H k P Z n : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (unit : Nat.Coprime 3 f.den) (a : Arm)
    (pos : a.shift<a.multiplier*P) (factor : 3^n∣a.multiplier) (w : List Bool) (room : odds w≤f.odds*k+n)
    (large : fee*(2^w.length*a.shift+offset w)<P) :
    a.Paid P w ↔ a.Test f w := by
  have source:=source_iff cert way unit a pos factor w room
  constructor
  · intro paid
    have growth:=rate_of_paid pos.le large paid
    obtain ⟨y,yp,_,route⟩:=paid
    exact ⟨source.mp ⟨y,yp,route⟩,growth⟩
  · rintro ⟨address,rate⟩
    have mp : 0<a.multiplier := by by_contra! zero;rw [show a.multiplier=0 by omega,Nat.zero_mul] at pos;omega
    obtain ⟨y,yp,route⟩:=source.mpr address
    exact ⟨y,yp,price mp rate route,route⟩

private theorem word_bound (w : List Bool) : 2^w.length+offset w≤3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have used:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (odds_le w)
    cases b <;> simp only [List.length_cons,pow_succ,offset] <;> omega

/-- All eligible words in a growing window are decided simultaneously.
The choice of word may depend on the individual positive parent. -/
theorem window {f : Parameters} {lo up H k P Z r : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (deep : 4≤k) (unit : Nat.Coprime 3 f.den)
    (factor : 3^r≤(2:ℕ)^f.period) (rle : r≤f.odds) (a : Arm)
    (pos : a.shift<a.multiplier*P) (one : a.shift≤1) (w : List Bool) (length : w.length+12≤r*k) :
    a.Paid P w ↔ a.Test f w := by
  have log:=OriginalExpandingPairDescent.inside cert way deep
  have loss:=cert.loss
  have width : 2^(f.period*k)≤P := (Nat.le_log2 (by have :=way.first.large;omega : P≠0)).mp (by omega)
  have powers:=Nat.pow_le_pow_left factor k
  rw [←pow_mul,←pow_mul] at powers
  have limit : fee*(2^w.length*a.shift+offset w)<P := calc
    _ ≤ fee*(2^w.length+offset w) := Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^w.length) one) _)
    _ ≤ fee*3^w.length := Nat.mul_le_mul_left _ (word_bound w)
    _ < 3^12*3^w.length := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 3^(w.length+12) := by rw [pow_add,Nat.mul_comm]
    _ ≤ 3^(r*k) := Nat.pow_le_pow_right (by decide) length
    _ ≤ P := powers.trans width
  have scope:=Nat.mul_le_mul_right k rle
  exact paid_iff cert way unit a pos (n:=0) (one_dvd _) w ((odds_le w).trans (by omega)) limit

#print axioms mass
#print axioms source_iff
#print axioms paid_iff
#print axioms window
end CollatzConjecture.OriginalSeparatedInverseWords
