import Collatz.Community.Ledger.PreparedDebtConstructiveNow
import Collatz.Community.Ledger.CofactorIntegerRelayNow

namespace CollatzConjecture.DirectCentreCarryNow
open Function
open PreparedDebtConstructiveNow (S actualWord actualWord_identity)
set_option maxHeartbeats 4000000

/-- Numerator of the affine centre in the x+1 coordinate, over
denominator 2^length. The initial value is zero; an even step adds
1/2 and an odd step adds zero. Recursion strips the FIRST letter. -/
def centreNum : List Bool → ℕ
  | [] => 0
  | false::w => 3^w.count true+2*centreNum w
  | true::w => 2*centreNum w

theorem shift_identity (w : List Bool) :
    3^w.count true+centreNum w=2^w.length+S w := by
  induction w with
  | nil => simp [centreNum,S,triplingShortcutWordConstant]
  | cons b w ih =>
    cases b
    · change 3^w.count true+(3^w.count true+2*centreNum w)=2^(w.length+1)+2*S w
      rw [pow_succ]
      omega
    · rw [show (true::w).count true=w.count true+1 by simp]
      change 3^(w.count true+1)+2*centreNum w=2^(w.length+1)+(3^w.count true+2*S w)
      rw [pow_succ,pow_succ]
      omega

theorem actual_shift (I x : ℕ) :
    3^shortcutOddCount I x*(x+1)+centreNum (actualWord I x)=
      2^I*(shortcutStep^[I] x+1) := by
  obtain ⟨hl,ho,hbal⟩ := actualWord_identity I x
  have hs := shift_identity (actualWord I x)
  rw [hl,ho] at hs
  rw [ho] at hbal
  nlinarith only [hs,hbal]

/-- Prefix components disappear from a centre modulo powers supplied
by the odd count in the suffix. -/
theorem append_num (u v : List Bool) :
    centreNum (u++v)=3^v.count true*centreNum u+2^u.length*centreNum v := by
  induction u with
  | nil => simp [centreNum]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append,centreNum,List.count_append,List.length_cons]
      rw [ih,pow_add,pow_succ]
      ring
    · simp only [List.cons_append,centreNum,List.length_cons]
      rw [ih,pow_succ]
      ring

/-- No cancellation of an odd numerator occurs at the oldest even
letter. Leading odds, on the other hand, multiply numerator and
denominator by two. -/
theorem oldest_even_odd (w : List Bool) : Odd (centreNum (false::w)) := by
  change Odd ((3:ℕ)^w.count true+2*centreNum w)
  have h : Odd ((3:ℕ)^w.count true) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨a,ha⟩ := h
  refine ⟨a+centreNum w,?_⟩
  rw [ha]
  ring

def centre (w : List Bool) : ℚ := (centreNum w:ℚ)/2^w.length

theorem centre_odd (w : List Bool) : centre (true::w)=centre w := by
  unfold centre
  simp only [centreNum,List.length_cons,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp
  <;> ring

theorem centre_even (w : List Bool) :
    centre (false::w)=centre w+3^w.count true/2^(w.length+1) := by
  unfold centre
  simp only [centreNum,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ]
  field_simp
  <;> ring

/-- Given the corresponding exact balance for a suffix, its rational
centre numerator determines the actual target modulo 3^odd_count. -/
theorem phase_shift (w : List Bool) (x y : ℕ)
    (h : 3^w.count true*x+S w=2^w.length*y) :
    2^w.length*(y+1) ≡ centreNum w [MOD 3^w.count true] := by
  have hs := shift_identity w
  have eq : 2^w.length*(y+1)=3^w.count true*(x+1)+centreNum w := by
    nlinarith only [h,hs]
  rw [eq]
  change (3^w.count true*(x+1)+centreNum w)%3^w.count true=
    centreNum w%3^w.count true
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show 3^w.count true∣3^w.count true*(x+1) from ⟨_,rfl⟩),
    Nat.zero_add,Nat.mod_mod]

/-- Port the actual contact for an arbitrary prescribed suffix.
This is the generalization of the two fixed length-eight balances,
with a single natural F denominator cleared beforehand. -/
theorem stretch_suffix (w : List Bool) (n D y : ℕ) (hD : 0<D)
    (bal : 3^w.count true*(3^n*D-1)+S w=2^w.length*y) :
    shortcutStep^[n+w.length] (2^n*D-1)=y := by
  have hrun := CofactorIntegerRelayNow.tower D n hD
  change shortcutStep^[n] (D*2^n-1)=D*3^n-1 at hrun
  have hrun' : shortcutStep^[n] (2^n*D-1)=3^n*D-1 := by
    simpa only [Nat.mul_comm] using hrun
  rw [Nat.add_comm,iterate_add_apply,hrun']
  exact shortcutIterate_of_prescribedWord bal

#print axioms shift_identity
#print axioms actual_shift
#print axioms append_num
#print axioms oldest_even_odd
#print axioms centre_odd
#print axioms centre_even
#print axioms phase_shift
#print axioms stretch_suffix
end CollatzConjecture.DirectCentreCarryNow
