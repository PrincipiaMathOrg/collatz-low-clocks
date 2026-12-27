import Collatz.Community.Ledger.PureExitHalving
import Collatz.Ledger.ShortcutOddCountMoment
import Mathlib.Algebra.Polynomial.Coeff
namespace CollatzConjecture.PureExitPrefixCensus
open Function Finset PureExitHalving PureExitSandwich
set_option maxHeartbeats 2000000
open private two from Collatz.Community.Ledger.PureExitHalving

def Z (t : ℕ) := shortcutStep^[3] (U (PureExitHalving.grade t))

theorem shape (t : ℕ) : 8*Z t+49=power t := by
  let u:=U (PureExitHalving.grade t)
  let v:=shortcutStep^[2] u
  have e : 4*v+49=power t:=two t
  have md : power t%8=1 := by
    have ex : 518+42*t=2*(259+21*t) := by omega
    have h:=((by decide : (3:ℕ)^2 ≡ 1 [MOD 8]).pow (259+21*t))
    change 3^(518+42*t)%8=1;rw [ex,pow_mul];simpa [Nat.ModEq] using h
  have even : Even v:=Nat.even_iff.mpr (by omega)
  change 8*shortcutStep v+49=power t
  rw [shortcutStep,ite_eq_left even];omega

def index (n start : ℕ) (i : Fin (2^n)) : Fin (2^n) :=
  ⟨Z (start+i.val)%2^n,Nat.mod_lt _ (Nat.two_pow_pos n)⟩

private theorem separation {s t H : ℕ} (lt : s<t) (eq : Z s ≡ Z t [MOD 2^H]) :
    2^H≤t-s := by
  have comp:=(Nat.ModEq.mul_left' 8 eq).add_right 49
  rw [shape,shape] at comp
  have M : 8*2^H=2^(H+3) := by rw [pow_add];exact Nat.mul_comm .. 
  rw [M] at comp
  let d:=t-s
  have fac : power t=power s*(3^42)^d := by
    unfold power;rw [←pow_mul,←pow_add];congr 1;unfold d;omega
  have dv:=Nat.ModEq.dvd' comp
  rw [fac,show power s*(3^42)^d-power s=power s*((3^42)^d-1) by rw [Nat.mul_sub,Nat.mul_one]] at dv
  have cp : Nat.Coprime (2^(H+3)) (power s) := by
    unfold power;exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact Nat.le_of_dvd (by omega) (PureExitOrder.order H d (cp.dvd_of_dvd_mul_left dv))

theorem bijective (n start : ℕ) : Function.Bijective (index n start) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j e
  have eq : Z (start+i.val) ≡ Z (start+j.val) [MOD 2^n] := congrArg Fin.val e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|same|gt
  · have b:=separation (by omega : start+i.val<start+j.val) eq;have lim:=j.isLt;omega
  · exact same
  have b:=separation (by omega : start+j.val<start+i.val) eq.symm;have lim:=i.isLt;omega

theorem moment {R : Type*} [CommSemiring R] (v : R) (n start : ℕ) :
    (∑ i ∈ range (2^n),v^shortcutOddCount n (Z (start+i)))=(1+v)^n := by
  let E:=Equiv.ofBijective (index n start) (bijective n start)
  have eq:=E.sum_comp (fun i : Fin (2^n)=>v^shortcutOddCount n i.val)
  have main : (∑ x ∈ range (2^n),v^shortcutOddCount n x)=(1+v)^n := by simpa using sum_shortcutOddCount_pow_dyadic v n 1
  rw [←main,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin (2^n), v^shortcutOddCount n (E i).val := by
      apply sum_congr rfl;intro i _
      exact congrArg (fun j=>v^j) (shortcutOddCount_mod_pow n (Z (start+i.val))).symm
    _ = _ := eq

theorem histogram (n start j : ℕ) :
    ((range (2^n)).filter (fun i=>shortcutOddCount n (Z (start+i))=j)).card=n.choose j := by
  have h:=congrArg (fun f : Polynomial ℕ=>f.coeff j) (moment (Polynomial.X : Polynomial ℕ) n start)
  simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Finset.sum_boole,
    add_comm (1:Polynomial ℕ) Polynomial.X,Polynomial.coeff_X_add_one_pow,eq_comm] using h

#print axioms bijective
#print axioms histogram
end CollatzConjecture.PureExitPrefixCensus
