import Collatz.Ledger.TriplingSignedThreeBasin
import Collatz.Community.Ledger.ThreeXMinusOneFiniteCheck
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-! An arbitrary-clock certificate for a signed magnitude reaching one
under an even-step budget. -/
namespace CollatzConjecture.TriplingSignedEvenBudget

open Function
open ThreeXMinusOneFiniteCheck (C)
open TowerJumpIsCollatz (ss_even ss_odd)

/-- Number of halving steps in the signed magnitude walk. -/
def evens : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a => (if a%2=0 then 1 else 0)+evens j (C a)

theorem evens_le (j a : ℕ) : evens j a≤j := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [evens]
    have bound := ih (C a)
    split_ifs <;> omega

private theorem mag_even {a : ℕ} (par : a%2=0) : C a=a/2 := by
  change (if a%2=0 then a/2 else (3*a-1)/2)=_
  rw [if_pos par]

private theorem mag_odd {a : ℕ} (par : a%2≠0) : C a=(3*a-1)/2 := by
  change (if a%2=0 then a/2 else (3*a-1)/2)=_
  rw [if_neg par]

/-- Every even step halves the magnitude and every odd step weakly raises it. -/
theorem dyadic_bound (j a : ℕ) : a≤2^(evens j a)*C^[j] a := by
  induction j generalizing a with
  | zero => simp [evens]
  | succ j ih =>
    rw [evens,iterate_succ_apply]
    by_cases par : a%2=0
    · rw [if_pos par,show 1+evens j (C a)=evens j (C a)+1 by omega,pow_succ]
      have half : a=2*C a := by rw [mag_even par]; omega
      calc a = 2*C a := half
           _ ≤ 2*(2^(evens j (C a))*C^[j] (C a)) := Nat.mul_le_mul_left _ (ih _)
           _ = 2^(evens j (C a))*2*C^[j] (C a) := by ring
    · rw [if_neg par,zero_add]
      have growth : a≤C a := by rw [mag_odd par]; omega
      exact growth.trans (ih _)

/-- The canonical positive replay and the negative magnitude walk have
the same parity word and hence the same number of odds. -/
theorem magnitude_replay {j a u : ℕ} (positive : a < 2^j*u) :
    C^[j] a < 3^(j-evens j a)*u ∧
      shortcutStep^[j] (2^j*u-a)=3^(j-evens j a)*u-C^[j] a ∧
      shortcutSlope j (2^j*u-a)=3^(j-evens j a) := by
  induction j generalizing a u with
  | zero =>
    have bound : a<u := by simpa using positive
    exact ⟨by simpa [evens] using bound,by simp [evens],by simp [evens,shortcutSlope]⟩
  | succ j ih =>
    have power : (2:ℕ)^(j+1)*u=2*(2^j*u) := by rw [pow_succ]; ring
    have parity : (2^(j+1)*u-a)%2=a%2 := by rw [power]; omega
    have evenBound := evens_le j (C a)
    by_cases par : a%2=0
    · have next : C a<2^j*u := by rw [mag_even par]; omega
      have step : shortcutStep (2^(j+1)*u-a)=2^j*u-C a := by
        rw [ss_even _ (parity.trans par),power,mag_even par]
        omega
      have scale : shortcutSlope (j+1) (2^(j+1)*u-a)=shortcutSlope j (2^j*u-C a) := by
        change (if Even (2^(j+1)*u-a) then 1 else 3)*shortcutSlope j (shortcutStep (2^(j+1)*u-a))=_
        rw [if_pos (Nat.even_iff.mpr (parity.trans par)),one_mul,step]
      obtain ⟨endBound,it,slope⟩ := ih next
      have odds : j+1-evens (j+1) a=j-evens j (C a) := by rw [evens,if_pos par]; omega
      rw [odds,iterate_succ_apply,iterate_succ_apply,step,scale]
      exact ⟨endBound,it,slope⟩
    · have next : C a<2^j*(3*u) := by
        rw [mag_odd par,show 2^j*(3*u)=3*(2^j*u) by ring]
        omega
      have posOdd : (2^(j+1)*u-a)%2=1 := by omega
      have step : shortcutStep (2^(j+1)*u-a)=2^j*(3*u)-C a := by
        rw [ss_odd _ posOdd,power,mag_odd par,show 2^j*(3*u)=3*(2^j*u) by ring]
        omega
      have scale : shortcutSlope (j+1) (2^(j+1)*u-a)=3*shortcutSlope j (2^j*(3*u)-C a) := by
        have ne : ¬Even (2^(j+1)*u-a) := by rw [Nat.even_iff]; omega
        change (if Even (2^(j+1)*u-a) then 1 else 3)*shortcutSlope j (shortcutStep (2^(j+1)*u-a))=_
        rw [if_neg ne,step]
      obtain ⟨endBound,it,slope⟩ := ih next
      have odds : j+1-evens (j+1) a=(j-evens j (C a))+1 := by rw [evens,if_neg par,zero_add]; omega
      rw [odds,iterate_succ_apply,iterate_succ_apply,step,scale,pow_succ]
      rw [show 3^(j-evens j (C a))*3*u=3^(j-evens j (C a))*(3*u) by ring]
      exact ⟨endBound,it,by rw [slope]; ring⟩

/-- Extract the real magnitude endpoint and exact parity count from the
canonical signed-clock certificate. -/
theorem of_signed_clock {a z j odds : ℕ} (cert : TriplingSignedClock a z j odds) :
    C^[j] a=z ∧ j-evens j a=odds := by
  let base := a/2^j+1
  have basePos : a<2^j*base := by
    have hp : 0<(2:ℕ)^j := by positivity
    exact (Nat.div_lt_iff_lt_mul hp).mp (by dsimp [base]; omega) |>.trans_eq (Nat.mul_comm _ _)
  obtain ⟨endBound,trace,slope⟩ := magnitude_replay basePos
  obtain ⟨certBound,certTrace,certSlope⟩ := cert
  change z≤3^odds*base at certBound
  change shortcutStep^[j] (2^j*base-a)=3^odds*base-z at certTrace
  change shortcutSlope j (2^j*base-a)=3^odds at certSlope
  have oddEq : j-evens j a=odds := Nat.pow_right_injective (by decide : 2≤3) (slope.symm.trans certSlope)
  rw [oddEq] at trace endBound
  exact ⟨by have := trace.symm.trans certTrace; omega,oddEq⟩

/-- A signed reference that lands at minus one starts within its dyadic budget. -/
theorem offset_le {a j odds : ℕ} (cert : TriplingSignedClock a 1 j odds) : a≤2^(j-odds) := by
  obtain ⟨endHit,oddEq⟩ := of_signed_clock cert
  have e : evens j a=j-odds := by have := evens_le j a; omega
  have bound := dyadic_bound j a
  simpa only [endHit,mul_one,e] using bound

private theorem even_at_one (j : ℕ) : evens j 1=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : C 1=1 := by decide
    simp [evens,h,ih]

/-- A finite exact search whose clock is governed by its remaining even budget. -/
def landing : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, a => if a=1 then some 0 else none
  | fuel+1, E, a =>
    if a=1 then some 0 else
      if a%2=0 then
        if E=0 then none else (landing fuel (E-1) (C a)).map Nat.succ
      else landing fuel E (C a)

/-- The fuel cutoff is complete for arbitrary successful clocks, including
any number of extra odd fixed-point steps at magnitude one. -/
theorem landing_complete {j a E fuel : ℕ} (apos : 0<a) (hit : C^[j] a=1)
    (cap : evens j a≤E) (fuelBound : 2^E-a+E≤fuel) :
    landing fuel E a=some (evens j a) := by
  induction j generalizing a E fuel with
  | zero =>
    change a=1 at hit
    subst a
    cases fuel <;> simp [landing,evens]
  | succ j ih =>
    by_cases one : a=1
    · subst a
      cases fuel <;> simp [landing,even_at_one]
    have enough : a≤2^E := by
      have cut := dyadic_bound (j+1) a
      rw [hit,mul_one] at cut
      exact cut.trans (Nat.pow_le_pow_right (by decide) cap)
    have Epos : 0<E := by
      by_contra! small
      have zero : E=0 := by omega
      rw [zero,pow_zero] at enough
      omega
    obtain ⟨f,rfl⟩ : ∃ f, fuel=f+1 := ⟨fuel-1,by omega⟩
    change C^[j+1] a=1 at hit
    rw [iterate_succ_apply] at hit
    by_cases par : a%2=0
    · have half : a=2*C a := by rw [mag_even par]; omega
      have stepPos : 0<C a := by omega
      have cap' : evens j (C a)≤E-1 := by rw [evens,if_pos par] at cap; omega
      have powE : (2:ℕ)^E=2^(E-1)*2 := by conv_lhs => rw [show E=(E-1)+1 by omega,pow_succ]
      have nextFuel : 2^(E-1)-C a+(E-1)≤f := by rw [powE] at fuelBound enough; omega
      rw [landing,if_neg one,if_pos par,if_neg (by omega : E≠0),ih stepPos hit cap' nextFuel,
        evens,if_pos par]
      simp [Nat.add_comm]
    · have grow : a<C a := by rw [mag_odd par]; omega
      have stepPos : 0<C a := apos.trans grow
      have cap' : evens j (C a)≤E := by rw [evens,if_neg par,zero_add] at cap; exact cap
      have small : C a≤2^E := by
        have cut := dyadic_bound j (C a)
        rw [hit,mul_one] at cut
        exact cut.trans (Nat.pow_le_pow_right (by decide) cap')
      have nextFuel : 2^E-C a+E≤f := by omega
      rw [landing,if_neg one,if_neg par,ih stepPos hit cap' nextFuel,evens,if_neg par,zero_add]

#print axioms magnitude_replay
#print axioms of_signed_clock
#print axioms offset_le
#print axioms landing_complete

end CollatzConjecture.TriplingSignedEvenBudget
