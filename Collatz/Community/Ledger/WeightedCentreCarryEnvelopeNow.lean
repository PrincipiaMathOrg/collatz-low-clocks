import Collatz.Community.Ledger.DirectCentreCarryNow

namespace CollatzConjecture.WeightedCentreCarryEnvelopeNow
open DirectCentreCarryNow (centreNum)
set_option maxHeartbeats 4000000

/-- Add one to the shifted carry in its natural ternary scale.
This form avoids cancellation or truncated subtraction. -/
theorem envelope (w : List Bool) :
    centreNum w + 3^w.count true ≤
      3^w.count true*2^(w.length-w.count true) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hc : w.count true≤w.length := List.count_le_length
    cases b
    · have hcnt : (false::w).count true=w.count true := by simp
      rw [hcnt,List.length_cons]
      change 3^w.count true+2*centreNum w+3^w.count true≤_
      have he : w.length+1-w.count true=w.length-w.count true+1 := by omega
      rw [he,pow_succ]
      nlinarith only [ih]
    · have hcnt : (true::w).count true=w.count true+1 := by simp
      rw [hcnt,List.length_cons]
      change 2*centreNum w+3^(w.count true+1)≤_
      have he : w.length+1-(w.count true+1)=w.length-w.count true := by omega
      rw [he,pow_succ]
      nlinarith only [ih,Nat.zero_le (centreNum w)]

private theorem two_three (e : ℕ) :
    (2:ℕ)^(e+1)≤3^e+1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    change (2:ℕ)^((e+1)+1)≤3^(e+1)+1
    rw [pow_succ,pow_succ 3 e]
    have hp : 0<(3:ℕ)^e := by positivity
    omega

/-- The maximum is obtained at one or two final even ticks after the
odd ticks. This bound includes every Boolean word, no enumeration. -/
theorem clock_envelope (w : List Bool) (h : 0<w.length) :
    centreNum w≤3^(w.length-1) := by
  have hc : w.count true≤w.length := List.count_le_length
  have he := envelope w
  let e := w.length-w.count true
  change centreNum w+3^w.count true≤3^w.count true*2^e at he
  by_cases hz : e=0
  · rw [hz,pow_zero,mul_one] at he
    have hzero : centreNum w=0 := by omega
    rw [hzero]
    exact Nat.zero_le _
  · have hp : 2^e≤3^(e-1)+1 := by
      have hE : e-1+1=e := by omega
      simpa only [hE] using two_three (e-1)
    have he' := Nat.mul_le_mul_left (3^w.count true) hp
    have hexp : w.count true+(e-1)=w.length-1 := by dsimp [e];omega
    rw [Nat.mul_add,mul_one,←pow_add,hexp] at he'
    omega

/-- A common-length balanced exact residual completion described by
its two added words has the universal sharp clock floor. -/
theorem terminal_clock (L U : List Bool) (H : ℕ) (D : ℤ)
    (hH : 0<H) (hL : L.length=H) (hU : U.length=H)
    (h : (2:ℤ)^H*D=(centreNum L:ℤ)-(centreNum U:ℤ)) :
    (2:ℕ)^H*D.natAbs≤3^(H-1) := by
  have hl := clock_envelope L (by omega)
  have hu := clock_envelope U (by omega)
  rw [hL] at hl
  rw [hU] at hu
  have hl' : (centreNum L:ℤ)≤(3:ℤ)^(H-1) := by exact_mod_cast hl
  have hu' : (centreNum U:ℤ)≤(3:ℤ)^(H-1) := by exact_mod_cast hu
  have hln : 0≤(centreNum L:ℤ) := by positivity
  have hun : 0≤(centreNum U:ℤ) := by positivity
  have hp : 0<(2:ℤ)^H := by positivity
  by_cases hd : 0≤D
  · have ha : (D.natAbs:ℤ)=D := by omega
    have ht : (2:ℤ)^H*(D.natAbs:ℤ)≤3^(H-1) := by rw [ha,h];omega
    exact_mod_cast ht
  · have ha : (D.natAbs:ℤ)= -D := by omega
    have ht : (2:ℤ)^H*(D.natAbs:ℤ)≤3^(H-1) := by
      rw [ha,mul_neg,h]
      omega
    exact_mod_cast ht

#print axioms envelope
#print axioms clock_envelope
#print axioms terminal_clock
end CollatzConjecture.WeightedCentreCarryEnvelopeNow
