import Collatz.Community.Ledger.OriginalSignedWallIteration
import Collatz.Community.Ledger.OriginalReturnClockBarrier

/-! # Ordinary positions above a rational signed shortcut word

The numerator of the negative center uses its fixed odd denominator.
An available dyadic digit forces the next positive integer step to have
the same parity as this numerator.
-/
namespace CollatzConjecture.OriginalSignedWallShadowArithmetic

open Function
open OriginalSignedWallIteration (A Q centered)
open private val from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep

private theorem next {D n x m : ℕ} (oddD : D%2=1) (safe : D≤3*n) (shape : D*x+n=2*m) :
    D*T x+(if n%2=0 then n/2 else (3*n-D)/2)=3^(n%2)*m := by
  have parity : x%2=n%2 := by
    have den : D ≡ 1 [MOD 2] := oddD
    have same : D*x+n ≡ x+n [MOD 2] := by simpa only [Nat.one_mul] using (den.mul_right x).add_right n
    have zero := same.symm.trans (Nat.modEq_zero_iff_dvd.mpr (show 2∣D*x+n from ⟨m,shape⟩))
    change (x+n)%2=0 at zero
    omega
  by_cases even : n%2=0
  · rw [ite_eq_left even,even,pow_zero,Nat.one_mul]
    have xe : x%2=0 := parity.trans even
    have twice : 2*T x=x := by simp only [shortcutStep,ite_eq_left (Nat.even_iff.mpr xe)];omega
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc 2*(D*T x+n/2) = D*(2*T x)+2*(n/2) := by ring
         _ = D*x+n := by rw [twice,show 2*(n/2)=n by omega]
         _ = 2*m := shape
  · have odd : n%2=1 := by omega
    rw [ite_eq_right even,odd,pow_one]
    have xo : x%2≠0 := by omega
    have twice : 2*T x=3*x+1 := by simp only [shortcutStep,ite_eq_right (fun h=>xo (Nat.even_iff.mp h))];omega
    have signed : 2*((3*n-D)/2)+D=3*n := by omega
    have eqn : 2*(D*T x+(3*n-D)/2)+D=2*(3*m)+D := calc
      _ = D*(2*T x)+(2*((3*n-D)/2)+D) := by ring
      _ = D*(3*x+1)+3*n := by rw [twice,signed]
      _ = 3*(D*x+n)+D := by ring
      _ = _ := by rw [shape];ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Nat.add_right_cancel eqn)

/-- A rational signed word and its cumulative odd count determine the
ordinary integer position at every clock covered by the dyadic input. -/
theorem word {D x d w i : ℕ} (num odds : ℕ→ℕ) (oddD : D%2=1)
    (safe : ∀ k, D≤3*num k) (initial : odds 0=0)
    (signedStep : ∀ k, num (k+1)=if num k%2=0 then num k/2 else (3*num k-D)/2)
    (oddStep : ∀ k, odds (k+1)=odds k+num k%2)
    (mass : D*x+num 0=2^d*w) (room : i≤d) :
    D*T^[i] x+num i=2^(d-i)*(3^(odds i)*w) := by
  induction i with
  | zero => simpa only [iterate_zero_apply,Nat.sub_zero,initial,pow_zero,Nat.one_mul] using mass
  | succ i ih =>
    have prev:=ih (by omega)
    have split : d-i=(d-(i+1))+1 := by omega
    have shape : D*T^[i] x+num i=2*(2^(d-(i+1))*(3^(odds i)*w)) :=
      prev.trans (by rw [split,pow_succ];ring)
    have move:=next oddD (safe i) shape
    rw [iterate_succ_apply',signedStep,oddStep,move,pow_add]
    ring

/-- Matching ordinary positions at one signed numerator matches the exact
dyadic valuations and then the remaining odd cofactors. -/
theorem strip {u v p q w z : ℕ} (ow : Odd w) (oz : Odd z)
    (mass : 2^u*(3^p*w)=2^v*(3^q*z)) : u=v ∧ 3^p*w=3^q*z := by
  have left:=val (((by decide : Odd (3:ℕ)).pow (n:=p)).mul ow) (d:=u) rfl
  have right:=val (((by decide : Odd (3:ℕ)).pow (n:=q)).mul oz) (d:=v) mass
  have depths:=left.symm.trans right
  rw [←depths] at mass
  exact ⟨depths,Nat.eq_of_mul_eq_mul_left (by positivity) mass⟩

/-- Positive clock displacement on the common signed cycle yields the
exact cleared equation for the run of stationary crossed children. -/
theorem forward {X Y d e i j p q w z h : ℕ}
    (mx : centered X=2^d*w) (my : centered Y=2^e*z)
    (iroom : i≤d) (jroom : j≤e) (clocks : j=i+38*h) (depths : d-i=e-j)
    (gains : q=p+24*h) (oddMass : 3^p*w=3^q*z) :
    e=d+38*h ∧ Q^h*centered Y=A^h*centered X := by
  have elev : e=d+38*h := by omega
  have raw : 3^p*w=3^p*(Q^h*z) := by
    rw [oddMass,gains,pow_add (3:ℕ) p _,pow_mul (3:ℕ) 24 h,Nat.mul_assoc]
  have cofactor:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^p) raw
  refine ⟨elev,?_⟩
  rw [mx,my,elev,pow_add (2:ℕ) d _,pow_mul (2:ℕ) 38 h,cofactor]
  ring

#print axioms word
#print axioms strip
#print axioms forward
end CollatzConjecture.OriginalSignedWallShadowArithmetic
