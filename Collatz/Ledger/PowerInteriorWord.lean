import Collatz.Ledger.PowerShiftFamily
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# Changing the odd count with internal halvings

A shortcut word with k initial odd steps, e halvings and l final
odd steps. The residue condition is imposed on the common endpoint.
The test uses only natural numbers, with positive intermediate starts.
-/
namespace CollatzConjecture.PowerInterior
open private shortcutIterate_shortExit_halve from Collatz.Ledger.GapTwoRationalRestart
set_option maxHeartbeats 3600000
set_option maxRecDepth 65000

variable {k l e q y v w b D h r : ℕ}

def Offset (l e q : ℕ) :=
  2^(e+l)+q+3^l=2^e*3^l

theorem coprime (d i : ℕ) : Nat.Coprime (2^d) (3^i) :=
  ((show Nat.Coprime 2 3 by decide).pow_left d).pow_right i

/-- Cancel the common scale to put the endpoint in the required class. -/
theorem residue (a : 3^b ∣ 2^(e+l)+q*2^D) (u : b ≤ h+1)
    (g : 3^(h+1)*r=1+2^D*y) : 2^(e+l)*y ≡ q [MOD 3^b] := by
  have p : 3^b ∣ 1+2^D*y := by
    rw [← g]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 u) r
  have c : 3^b ∣ 2^(e+l)+2^D*(2^(e+l)*y) := by
    rw [show 2^(e+l)+2^D*(2^(e+l)*y)=2^(e+l)*(1+2^D*y) by ring]
    exact dvd_mul_of_dvd_right p _
  rw [mul_comm q] at a
  have s := (Nat.modEq_zero_iff_dvd.mpr c).trans (Nat.modEq_zero_iff_dvd.mpr a).symm
  exact Nat.ModEq.cancel_left_of_coprime (coprime D b).symm.gcd_eq_one
    (Nat.ModEq.add_left_cancel' _ s)

/-- Even if q exceeds 2^(e+l), divisibility prevents a negative
or zero numerator. Both parameters in the shortened path are positive. -/
theorem factors (f : Offset l e q) (s : 2^(e+l)*y ≡ q [MOD 3^(k+l)]) :
    ∃ w v, 0<w ∧ 0<v ∧ y+1=3^l*w ∧ 2^(e+l)*y=3^(k+l)*v+q := by
  have f₀ : 3^l ∣ 2^(e+l)+q := by
    refine ⟨2^e-1,?_⟩
    rw [Nat.mul_sub,mul_one,mul_comm (3^l),← show 2^(e+l)+q+3^l=2^e*3^l from f,
      Nat.add_sub_cancel]
  have r : 3^l ∣ 2^(e+l)*(y+1) := by
    rw [Nat.modEq_zero_iff_dvd.symm,mul_add,mul_one,add_comm]
    exact (((s.of_dvd (pow_dvd_pow 3 (show l ≤ k+l by omega))).add_left _).trans
      (Nat.modEq_zero_iff_dvd.mpr f₀))
  have p := (coprime (e+l) l).symm.dvd_of_dvd_mul_left r
  have g : q < 2^(e+l)*y := by
    have m : 2^e*3^l ≤ 2^(e+l)*(y+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_of_dvd (by omega) p)
    unfold Offset at f
    rw [mul_add,mul_one] at m
    have z : 0 < 3^l := by positivity
    omega
  obtain ⟨w,hw⟩:=p
  obtain ⟨v,hv⟩:=(Nat.modEq_iff_dvd' g.le).mp s.symm
  refine ⟨w,v,?_,?_,hw,?_⟩
  · by_contra! u
    rw [show w=0 by omega,mul_zero] at hw
    omega
  · by_contra! u
    rw [show v=0 by omega,mul_zero] at hv
    omega
  omega

theorem middle (f : Offset l e q) (hw : y+1=3^l*w)
    (hv : 2^(e+l)*y=3^(k+l)*v+q) :
    3^k*v-1=2^e*(2^l*w-1) := by
  have c : 3^k*v+2^e=2^e*(2^l*w)+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<3^l by positivity)
    calc
      _ = 3^(k+l)*v+(2^(e+l)+q+3^l) := by
        rw [show 2^(e+l)+q+3^l=2^e*3^l from f, pow_add]
        ring
      _ = 2^(e+l)*(y+1)+3^l := by rw [mul_add,mul_one,hv]; ring
      _ = _ := by rw [hw,pow_add]; ring
  rw [Nat.mul_sub,mul_one]
  omega

/-- A word with a block of internal halvings buys the endpoint. -/
theorem word (hk : 0<k) (hq : 0<q) (f : Offset l e q)
    (s : 2^(e+l)*y ≡ q [MOD 3^(k+l)]) :
    ∃ u, 0<u ∧ 3^(k+l)*(u+1)<2^(k+l+e)*y ∧ shortcutStep^[k+l+e] u=y := by
  obtain ⟨w,v,p,g,hw,hv⟩:=factors f s
  have c : 1 < 2^k*v := by
    exact lt_of_lt_of_le (one_lt_pow₀ (by decide : (1:ℕ)<2) hk.ne')
      (Nat.le_mul_of_pos_right _ g)
  refine ⟨2^k*v-1,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    calc
      _ = 2^k*(3^(k+l)*v) := by ring
      _ < 2^k*(2^(e+l)*y) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by rw [show k+l+e=k+(e+l) by omega,pow_add 2 k (e+l),mul_assoc]
  rw [show k+l+e=l+(e+k) by omega,Function.iterate_add_apply,Function.iterate_add_apply,
    adaptive_odd_shift k v g,middle f hw hv,shortcutIterate_shortExit_halve,
    adaptive_odd_shift l w p,← hw,Nat.add_sub_cancel]

#print axioms coprime
#print axioms residue
#print axioms factors
#print axioms middle
#print axioms word
end CollatzConjecture.PowerInterior
