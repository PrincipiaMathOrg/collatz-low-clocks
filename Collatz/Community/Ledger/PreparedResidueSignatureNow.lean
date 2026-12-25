import Collatz.Community.Ledger.PreparedDebtConstructiveNow
import Collatz.Community.Ledger.PreparedLowerDyadicOrderNow

namespace CollatzConjecture.PreparedResidueSignatureNow
open Function
open PreparedDebtConstructiveNow (actualWord actualWord_identity S)
open PreparedMersenneClockSync (signedCarry)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-- Exact finite parity word on a dyadic cylinder. -/
theorem word_shift (k x v : ℕ) :
    actualWord k (x+2^k*v)=actualWord k x := by
  induction k generalizing x v with
  | zero => rfl
  | succ k ih =>
    have hs : (x+2^(k+1)*v)%2=x%2 := by
      rw [pow_succ,show (2:ℕ)^k*2*v=2*(2^k*v) by ring]
      omega
    by_cases he : x%2=0
    · have hy := two_mul_shortcutStep_of_mod_two_eq_zero (hs.trans he)
      have hx := two_mul_shortcutStep_of_mod_two_eq_zero he
      have hstep : shortcutStep (x+2^(k+1)*v)=shortcutStep x+2^k*v := by
        have hscale : 2*shortcutStep (x+2^(k+1)*v)=x+2*(2^k*v) := calc
          _=x+2^(k+1)*v := hy
          _=_ := by rw [pow_succ];ring
        omega
      simp only [actualWord,hs,hstep,ih]
    · have ho : x%2=1 := by omega
      have hy := two_mul_shortcutStep_of_mod_two_eq_one (hs.trans ho)
      have hx := two_mul_shortcutStep_of_mod_two_eq_one ho
      have hstep : shortcutStep (x+2^(k+1)*v)=shortcutStep x+2^k*(3*v) := by
        have hscale : 2*shortcutStep (x+2^(k+1)*v)=3*x+1+2*(2^k*(3*v)) := calc
          _=3*(x+2^(k+1)*v)+1 := hy
          _=_ := by rw [pow_succ];ring
        omega
      simp only [actualWord,hs,hstep,ih]

theorem word_residue (k x : ℕ) :
    actualWord k x=actualWord k (x%2^k) := by
  have h := Nat.mod_add_div x (2^k)
  have hh := word_shift k (x%2^k) (x/2^k)
  rw [h] at hh
  exact hh

/-- The count and signed debt depend only on the low k input bits. -/
def sig (k d x : ℕ) : ℕ × ℤ :=
  let w := actualWord k x
  (w.count true, (3:ℤ)^w.count true*d-(S w:ℤ))

theorem sig_exact (p d k : ℕ) (hd : d≤3^p) :
    sig k d ((3^p-d)%2^k)=
      (shortcutOddCount k (3^p-d),signedCarry p d k) := by
  dsimp only [sig]
  rw [←word_residue]
  obtain ⟨_,hc,hs⟩ := actualWord_identity k ((3:ℕ)^p-d)
  rw [hc]
  congr 1
  have hz : (3:ℤ)^(shortcutOddCount k (3^p-d))*((3^p-d:ℕ):ℤ)+
      (S (actualWord k (3^p-d)):ℤ)=
      (2:ℤ)^k*(shortcutStep^[k] (3^p-d):ℤ) := by
    rw [hc] at hs
    exact_mod_cast hs
  rw [Nat.cast_sub hd] at hz
  push_cast at hz
  unfold signedCarry
  rw [pow_add]
  linear_combination -hz

/-- The dyadic order of nine transports an exact low-bit power residue
along a progression without evaluating the enormous ternary power. -/
theorem phase_power (p c m v : ℕ) :
    (3:ℕ)^(p+2*(2^m*c*v))%2^(m+3)=3^p%2^(m+3) := by
  let n := 2^m*c*v
  have hn : n%2^m=0 := by
    dsimp [n]
    simp [Nat.mul_mod]
  obtain ⟨z,hz⟩ := (PreparedLowerDyadicOrderNow.nine_order n m).mpr hn
  have hz0 : 0≤z := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (show (0:ℤ)<2^(m+3) by positivity) h
    have hp : (0:ℤ)<9^n := by positivity
    omega
  have hnz : (9:ℕ)^n=1+2^(m+3)*z.toNat := by
    have hc := Int.toNat_of_nonneg hz0
    exact_mod_cast (show (9:ℤ)^n=1+2^(m+3)*(z.toNat:ℤ) by rw [hc];exact hz)
  change (3:ℕ)^(p+2*n)%2^(m+3)=3^p%2^(m+3)
  rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide,hnz]
  rw [show (3:ℕ)^p*(1+2^(m+3)*z.toNat)=3^p+2^(m+3)*(3^p*z.toNat) by ring]
  simp [Nat.add_mod,Nat.mul_mod]

/-- Subtraction by a fixed defect preserves congruence when neither side clips. -/
theorem residue_sub (x y d M : ℕ) (hx : d≤x) (hy : d≤y)
    (hm : x%M=y%M) : (x-d)%M=(y-d)%M := by
  by_cases h : x≤y
  · have hdiv : y=x+M*(y/M-x/M) := by
      have h1 := Nat.mod_add_div x M
      have h2 := Nat.mod_add_div y M
      have hq : x/M≤y/M := Nat.div_le_div_right h
      have hmul := Nat.mul_le_mul_left M hq
      have hp : M*(y/M-x/M)=M*(y/M)-M*(x/M) := Nat.mul_sub_left_distrib _ _ _
      omega
    rw [hdiv,show x+M*(y/M-x/M)-d=x-d+M*(y/M-x/M) by omega]
    simp [Nat.add_mod,Nat.mul_mod]
  · have h' : y≤x := by omega
    have hdiv : x=y+M*(x/M-y/M) := by
      have h1 := Nat.mod_add_div x M
      have h2 := Nat.mod_add_div y M
      have hq : y/M≤x/M := Nat.div_le_div_right h'
      have hmul := Nat.mul_le_mul_left M hq
      have hp : M*(x/M-y/M)=M*(x/M)-M*(y/M) := Nat.mul_sub_left_distrib _ _ _
      omega
    rw [hdiv,show y+M*(x/M-y/M)-d=y-d+M*(x/M-y/M) by omega]
    simp [Nat.add_mod,Nat.mul_mod]

theorem phase_sig (p c m v d : ℕ) (hd : d≤3^p) :
    (shortcutOddCount (m+3) (3^(p+2*(2^m*c*v))-d),
      signedCarry (p+2*(2^m*c*v)) d (m+3))=
    (shortcutOddCount (m+3) (3^p-d),signedCarry p d (m+3)) := by
  have hbig : d≤(3:ℕ)^(p+2*(2^m*c*v)) :=
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [←sig_exact _ _ _ hbig,←sig_exact _ _ _ hd]
  rw [residue_sub _ _ _ _ hbig hd (phase_power p c m v)]

/-- Binary modular exponentiation; recursive depth logarithmic in n. -/
def modPow (a m : ℕ) (n : ℕ) : ℕ :=
  if h : n=0 then 1%m else
    let z := modPow a m (n/2)
    if n%2=0 then (z*z)%m else (a*z*z)%m
termination_by n
decreasing_by omega

theorem modPow_eq (a m n : ℕ) : modPow a m n=a^n%m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      rw [modPow]
      simp
    · rw [modPow]
      simp only [if_neg hn,dif_neg hn]
      rw [ih (n/2) (by omega)]
      by_cases he : n%2=0
      · rw [if_pos he,←Nat.mul_mod]
        rw [←pow_add,show n/2+n/2=n by omega]
      · rw [if_neg he]
        have hm : (a*(a^(n/2)%m)*(a^(n/2)%m))%m=
            (a*a^(n/2)*a^(n/2))%m := by
          calc
            _ = ((a*(a^(n/2)%m))%m*(a^(n/2)%m))%m := by
              rw [Nat.mul_mod (a*(a^(n/2)%m)) (a^(n/2)%m),Nat.mod_mod]
            _ = ((a*a^(n/2))%m*(a^(n/2)%m))%m := by
              have hs : (a*(a^(n/2)%m))%m=(a*a^(n/2))%m := calc
                _=(a%m*(a^(n/2)%m))%m := by
                  rw [Nat.mul_mod a (a^(n/2)%m),Nat.mod_mod]
                _=_ := (Nat.mul_mod a (a^(n/2)) m).symm
              rw [hs]
            _ = (a*a^(n/2)*a^(n/2))%m := (Nat.mul_mod _ _ _).symm
        rw [hm,←pow_succ',←pow_add,show n/2+1+n/2=n by omega]

#print axioms word_shift
#print axioms word_residue
#print axioms sig_exact
#print axioms phase_power
#print axioms residue_sub
#print axioms phase_sig
#print axioms modPow_eq
end CollatzConjecture.PreparedResidueSignatureNow
