import Collatz.Community.Ledger.CollatzRay29GradeOneClocks

namespace CollatzConjecture.Row314Ray29FourteenOdds

open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run First)
open CollatzSequentialRay (ray29)
open CollatzRay29GradeOneClocks (port)

/-- Number of odd input values among the first h ordinary shortcut steps. -/
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, x => x % 2 + odds h (shortcut x)

private theorem rightStep (k x : ℕ) : run (k+1) x = run k (shortcut x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg shortcut ih

private theorem atSum (k h x : ℕ) : run (k+h) x = run h (run k x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem oddsSum (k h x : ℕ) :
    odds (k+h) x = odds k x + odds h (run k x) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_add]
    change odds h x = 0 + odds h x
    rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, odds, ih, odds, rightStep, Nat.add_assoc]

private theorem plusPair (x y : ℕ) :
    shortcut (x + 2*y) = shortcut x + (if x%2=0 then 1 else 3)*y := by
  change (if (x+2*y)%2=0 then (x+2*y)/2 else (3*(x+2*y)+1)/2) = _
  have h : (x+2*y)%2=x%2 := by omega
  rw [h]
  change (if x%2=0 then (x+2*y)/2 else (3*(x+2*y)+1)/2) =
    (if x%2=0 then x/2 else (3*x+1)/2) + _
  split <;> simp_all <;> omega

private theorem parityPeriod (k x y : ℕ) :
    odds k (x + 2^k*y) = odds k x := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [show 2^(k+1)*y=2*(2^k*y) by ring, odds, odds, plusPair,
      show (x+2*(2^k*y))%2=x%2 by omega,
      show (if x%2=0 then 1 else 3)*(2^k*y)=
        2^k*((if x%2=0 then 1 else 3)*y) by ring, ih]

/-- Every member of the physical ray has the same fourteen odd steps in its
first twenty-four clocks. -/
theorem prefixOdds (t : ℕ) : odds 24 (ray29 t) = 14 := by
  have start : ray29 t = 5004055690642+(2^24*177147)*t := rfl
  rw [start, Nat.mul_assoc, parityPeriod]
  decide +kernel

private theorem noOdds (h x : ℕ) :
    (odds h x = 0 ∧ run h x = 1) ↔ x = 2^h := by
  induction h generalizing x with
  | zero => simp [odds]; rfl
  | succ h ih =>
    rw [odds, rightStep]
    constructor
    · rintro ⟨o,hit⟩
      have even : x%2=0 := by omega
      have step := (ih (shortcut x)).mp ⟨by omega,hit⟩
      change (if x%2=0 then x/2 else (3*x+1)/2)=2^h at step
      rw [ite_eq_left even] at step
      rw [pow_succ]
      omega
    · rintro rfl
      rw [pow_succ]
      have even : (2^h*2)%2=0 := by omega
      have step : shortcut (2^h*2) = 2^h := by
        change (if (2^h*2)%2=0 then _ else _) = 2^h
        rw [ite_eq_left even]
        omega
      rw [step, even, Nat.zero_add]
      exact (ih _).mpr rfl

private theorem firstPower (h : ℕ) : First (2^h) h := by
  induction h with
  | zero => exact ⟨rfl,by omega⟩
  | succ h ih =>
    have step : shortcut (2^(h+1)) = 2^h := by
      rw [pow_succ]
      change (if (2^h*2)%2=0 then _ else _) = _
      rw [ite_eq_left (by omega)]
      omega
    refine ⟨(rightStep h _).trans (step ▸ ih.1), ?_⟩
    intro j hj
    cases j with
    | zero =>
      change 2^(h+1) ≠ 1
      have pos : 0 < 2^h := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
    | succ j => rw [rightStep,step]; exact ih.2 _ (by omega)

private theorem small (h x : ℕ) (le : x ≤ 2) : run h x ≤ 2 := by
  induction h with
  | zero => exact le
  | succ h ih =>
    change (if run h x % 2 = 0 then run h x / 2 else (3*run h x+1)/2) ≤ 2
    split <;> omega

/-- At a specified clock the original physical first-hit relation with a
fourteen-odd budget is precisely a tower of even steps from the physical port. -/
theorem atClock (t h : ℕ) :
    (First (ray29 t) h ∧ odds h (ray29 t) ≤ 14) ↔
      ∃ j, h=24+j ∧ port t=2^j := by
  have exit := (CollatzRay29GradeOneClocks.physical t).1
  have big : 2 < port t := by change 2 < 1426592066453+3^25*t; omega
  constructor
  · rintro ⟨first,budget⟩
    have late : 24 ≤ h := by
      by_contra! early
      have bound := small (24-h) 1 (by decide)
      rw [← first.1, ← atSum, show h+(24-h)=24 by omega, exit] at bound
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [oddsSum,prefixOdds,exit] at budget
    have reached := first.1
    rw [atSum,exit] at reached
    exact ⟨j,rfl,(noOdds j _).mp ⟨by omega,reached⟩⟩
  · rintro ⟨j,rfl,eq⟩
    have first : First (run 24 (ray29 t)) j := (exit.trans eq) ▸ firstPower j
    refine ⟨CollatzSameClockFirstHit.prepend (exit ▸ big) first,?_⟩
    rw [oddsSum,prefixOdds,exit,((noOdds j _).mpr eq).1]

#print axioms prefixOdds
#print axioms atClock

end CollatzConjecture.Row314Ray29FourteenOdds
