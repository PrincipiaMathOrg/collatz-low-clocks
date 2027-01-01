import Collatz.Ledger.PowerPositivePair

/-!
# Longer common returns can pay for shorter signed prefixes

Two ordinary returns pay for each unit of the basic ternary
depth. Three more returns buy a factor of two in the available
budget. Thus one can use fewer initial factors of two on exit.
-/
namespace CollatzConjecture.PowerPositiveRange
open PowerSignedClock (limit)
open PowerPositivePair (Saving Fits paid)
open PowerUnitFee (fee)
open PowerLeftFocus (cost toll)
set_option maxHeartbeats 6000000
set_option maxRecDepth 53000

variable {k r u t w a c x s : ℕ}

theorem drift (h : 2*r+3*c≤t) : 2^c*3^r*3^t ≤ 2^r*4^t := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  calc
    _ = 27^r*54^c*3^d := by
      rw [show (27:ℕ)=3^3 by decide,show (54:ℕ)=2*3^3 by decide,mul_pow,←pow_mul,←pow_mul]
      ring
    _ ≤ 32^r*64^c*4^d := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      rw [show (32:ℕ)=2*4^2 by decide,show (64:ℕ)=4^3 by decide,mul_pow,←pow_mul,←pow_mul]
      ring

theorem budget (p : 0<w) (q : 0<t) (h : 2*r+3*c≤t)
    (e : 3^r*u=21+16*(4^t*w)) (d : 2+3^t*w=2^(r+a)*x) :
    9*(2^(a+c)*x)<u := by
  have m : 3 ≤ 3^t*w :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1≤t by omega))
      (Nat.le_mul_of_pos_right _ p)
  have g : 9*(2+3^t*w) ≤ 15*(3^t*w) := by omega
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^r*3^r)).mp
  calc
    _ = (2^c*3^r)*(9*(2+3^t*w)) := by rw [d];ring
    _ ≤ (2^c*3^r)*(15*(3^t*w)) := Nat.mul_le_mul_left _ g
    _ = 15*((2^c*3^r*3^t)*w) := by ring
    _ ≤ 15*((2^r*4^t)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (drift h))
    _ = 2^r*(15*(4^t*w)) := by ring
    _ < 2^r*(21+16*(4^t*w)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2^r*3^r*u := by rw [mul_assoc (2^r) (3^r),e]

def Room (s t a : ℕ) := ∃ c, 2*(s+2)+3*c≤t ∧ 2*limit s≤a+c

theorem long (s a t : ℕ) (h : 2*(s+2)+6*limit s ≤ t) : Room s t a :=
  ⟨2*limit s,by omega,by omega⟩

theorem wide (s a t : ℕ) (h : 2*(s+2) ≤ t) (g : 2*limit s ≤ a) : Room s t a :=
  ⟨0,by omega,by omega⟩

theorem automatic (p : 0<w) (h : Room (40+k) t a)
    (e : 3^(40+k+2)*u=21+16*(4^t*w)) (d : 2+3^t*w=2^(40+k+2+a)*x) :
    Saving k u := by
  obtain ⟨c,g,b⟩:=h
  have z:=budget p (by omega) g e d
  have l : 9*(2^a*x)<u :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a c)))) z
  refine ⟨t,w,a,x,⟨e,by omega,d,l⟩,.inl ?_⟩
  have f : 4^(limit (40+k)) ≤ 2^(a+c) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) b
  rw [fee,mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right x f)) z

theorem strict (p : 0<w) (h : Room (40+k) t a)
    (e : 3^(40+k+2)*u=21+16*(4^t*w)) (d : 2+3^t*w=2^(40+k+2+a)*x) :
    cost k u < toll k u := by
  have z : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at e
    omega
  exact paid z (automatic p h e d)

#print axioms drift
#print axioms budget
#print axioms automatic
#print axioms strict
end CollatzConjecture.PowerPositiveRange
