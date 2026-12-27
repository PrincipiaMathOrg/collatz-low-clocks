import Collatz.Community.Ledger.OriginalMeetingClockDichotomy
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings

/-! # Normalized slopes at late visits to a positive target

A positive target either has no nonempty return or lies on a positive
cycle. In the second case the slope of a complete lap is strictly below
its power-of-two denominator. This gives a uniform bound for late visits
from a fixed finite set of starts, without any convergence assumption.
-/
namespace CollatzConjecture.OriginalPositiveCycleSlopes

open Function
open private slopes from Collatz.Community.Ledger.OriginalMeetingClockDichotomy
local notation "T" => shortcutStep

private theorem bernoulli {u v : ℕ} (step : u<v) (s : ℕ) :
    (u+s)*u^s≤u*v^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have elementary : (u+s+1)*u≤v*(u+s) := calc
      _ ≤ (u+1)*(u+s) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ step
    calc
      _ = ((u+s+1)*u)*u^s := by rw [pow_succ];ring
      _ ≤ (v*(u+s))*u^s := Nat.mul_le_mul_right _ elementary
      _ = v*((u+s)*u^s) := by ring
      _ ≤ v*(u*v^s) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ];ring

private theorem grows {u v s F : ℕ} (up : 0<u) (step : u<v) (long : u*F ≤ s) :
    F*u^s<v^s := by
  apply Nat.lt_of_mul_lt_mul_left (a:=u)
  calc
    _ = (u*F)*u^s := by ring
    _ < (u+s)*u^s := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ _ := bernoulli step s

/-- The numerator is odd. Equality with a positive lap's even denominator
is impossible once ordinary nonnegative intercepts give the weak inequality. -/
theorem cycle_rate {a h : ℕ} (ap : 0<a) (hp : 0<h) (hit : T^[h] a=a) :
    shortcutSlope h a<2^h := by
  have scaled := shortcutSlope_mul_le_shortcutIterate h a
  rw [hit] at scaled
  have le := Nat.le_of_mul_le_mul_right scaled ap
  have odd := Nat.odd_iff.mp (slopes h a).1
  have even := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 hp.ne')
  omega

private theorem laps {a h : ℕ} (hit : T^[h] a=a) (s : ℕ) :
    T^[h*s] a=a ∧ shortcutSlope (h*s) a=shortcutSlope h a^s := by
  induction s with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih =>
    rw [Nat.mul_succ,iterate_add_apply,hit,shortcutSlope_add,ih.1,ih.2,pow_succ]
    exact ⟨rfl,rfl⟩

private theorem periodic {a x t h : ℕ} (ap : 0<a) (hp : 0<h)
    (start : T^[t] x=a) (hit : T^[h] a=a) (K : ℕ) :
    ∃ J, ∀ j≥J, K*shortcutSlope j x<2^j := by
  let u := shortcutSlope h a
  let F := K*shortcutSlope t x*3^h
  have up : 0<u := by dsimp only [u];rw [shortcutSlope_eq_three_pow];positivity
  refine ⟨t+h*(u*F),?_⟩
  intro j big
  let s := (j-t)/h
  let e := (j-t)%h
  have ht : t≤j := by omega
  have decomp : j=t+(h*s+e) := by
    have formula:=Nat.div_add_mod (j-t) h
    dsimp only [s,e]
    omega
  have many : u*F ≤ s := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];omega)
  have tail : shortcutSlope e a≤3^h := (shortcutSlope_le_three_pow e a).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mod_lt (j-t) hp).le)
  have rate := cycle_rate ap hp hit
  have limit := grows up rate many
  calc
    _ = (K*shortcutSlope t x*shortcutSlope e a)*u^s := by
      rw [decomp,shortcutSlope_add,start,shortcutSlope_add,(laps hit s).1,(laps hit s).2]
      dsimp only [u];ring
    _ ≤ F*u^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tail)
    _ < (2^h)^s := limit
    _ = 2^(h*s) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem visits (a x K : ℕ) (ap : 0<a) :
    ∃ J, ∀ j≥J, T^[j] x=a → K*shortcutSlope j x<2^j := by
  by_cases seen : ∃ t, T^[t] x=a
  · obtain ⟨t,hit⟩ := seen
    by_cases repeats : ∃ h>0, T^[h] a=a
    · obtain ⟨h,hp,lap⟩ := repeats
      obtain ⟨J,yes⟩ := periodic ap hp hit lap K
      exact ⟨J,fun j large _ => yes j large⟩
    · refine ⟨t+1,?_⟩
      intro j large later
      exact (repeats ⟨j-t,by omega,by rw [←hit,←iterate_add_apply,
        show j-t+t=j by omega,later,hit]⟩).elim
  · exact ⟨0,fun j _ hit => (seen ⟨j,hit⟩).elim⟩

theorem finite_gain (a L K : ℕ) (ap : 0<a) :
    ∃ J, ∀ x≤L, ∀ j≥J, T^[j] x=a → K*shortcutSlope j x<2^j := by
  induction L with
  | zero =>
    obtain ⟨J,yes⟩ := visits a 0 K ap
    exact ⟨J,fun x cap => (show x=0 by omega) ▸ yes⟩
  | succ L ih =>
    obtain ⟨J,old⟩ := ih
    obtain ⟨U,next⟩ := visits a (L+1) K ap
    refine ⟨max J U,?_⟩
    intro x cap j big
    rcases Nat.lt_or_eq_of_le cap with lt|rfl
    · exact old x (by omega) j ((le_max_left ..).trans big)
    · exact next j ((le_max_right ..).trans big)

#print axioms cycle_rate
#print axioms finite_gain
end CollatzConjecture.OriginalPositiveCycleSlopes
