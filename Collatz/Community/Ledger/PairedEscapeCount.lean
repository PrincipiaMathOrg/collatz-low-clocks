import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.PairedArmMath
local notation "T" => shortcutStep

theorem odd_factor {r : ℕ} (odd : Odd r) :
    ∃ k z : ℕ, 0< k ∧ Odd z ∧ 3*r+1=2^k*z := by
  obtain ⟨k,z,hz,eqn⟩ := Nat.exists_eq_two_pow_mul_odd (n:=3*r+1) (by omega)
  refine ⟨k,z,?_,hz,eqn⟩
  by_contra! low
  rw [show k=0 by omega,pow_zero,one_mul] at eqn
  rw [Nat.odd_iff] at odd hz
  omega

/-- At N≡3 mod 4 both adjacent tower endpoints reach 3*(N/4)+2
    in exactly two shortcut steps. -/
private theorem adjacent {R : ℕ → Prop} (st : ∀ n, R n ↔ R (T n))
    {N : ℕ} (atThree : N%4=3) : R (N-1) ↔ R (3*N-1) := by
  let t := N/4
  have form : N=4*t+3 := by dsimp [t]; omega
  rw [show N-1=2*(2*t+1) by omega,show 3*N-1=4*(3*t+2) by omega,
    shortcutLabel_two_mul st,shortcutLabel_two_mul_add_one st]
  simpa using (shortcutLabel_two_pow_mul st 2 (3*t+2)).symm

private theorem residues (k : ℕ) :
    (2:ℕ)^k%3=(if k%2=0 then 1 else 2) ∧
    (3:ℕ)^k%4=(if k%2=0 then 1 else 3) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    have x : (2:ℕ)^(n+2)%3=2^n%3 := by
      rw [pow_add,Nat.mul_mod]
      norm_num
    have y : (3:ℕ)^(n+2)%4=3^n%4 := by
      rw [pow_add,Nat.mul_mod]
      norm_num
    simpa only [x,y,show (n+2)%2=n%2 by omega] using ih

/-- An invariant disagreement on 3r and 6r+1 selects the odd factor
    modulo twelve and forces ordinary meetings on both neighboring arms. -/
theorem split_arithmetic {P : ℕ → Prop} (st : ∀ n, P n ↔ P (T n))
    {r k z : ℕ} (hr : Odd r) (hk : 0< k) (hz : Odd z) (eqn : 3*r+1=2^k*z)
    (yes : P (3*r)) (no : ¬P (6*r+1)) :
    (Even k → z%12=1) ∧ (Odd k → z%12=11) ∧
    ∀ R : ℕ → Prop, (∀ n, R n ↔ R (T n)) →
      (R r ↔ R z) ∧ (R (3*r) ↔ R ((3*r-1)/2)) ∧
      (R (6*r+1) ↔ R (4*(3*r+1)-1)) := by
  let N := 3^k*z
  have low : 2^k*z-1=3*r := by omega
  have next : 2^(k+1)*z-1=6*r+1 := by rw [pow_succ',Nat.mul_assoc,←eqn]; omega
  have up : 3^(k+1)*z=3*N := by rw [pow_succ',Nat.mul_assoc]
  have base : P (N-1) := (shortcutLabel_two_pow_mul_sub_one st k z).mp (low ▸ yes)
  have failed : ¬P (3*N-1) := by
    rw [←up,←shortcutLabel_two_pow_mul_sub_one st,next]
    exact no
  have oddN : Odd N := (show Odd (3:ℕ) by decide).pow.mul hz
  have mod4 : N%4=1 := by
    by_contra bad
    rw [Nat.odd_iff] at oddN
    exact failed ((adjacent st (show N%4=3 by omega)).mp base)
  have m4 : ((3:ℕ)^k%4)*(z%4)%4=1 := by rwa [←Nat.mul_mod]
  have m3 : ((2:ℕ)^k%3)*(z%3)%3=1 := by rw [←Nat.mul_mod,←eqn]; omega
  have cv : (z%12)%3=z%3 := Nat.mod_mod_of_dvd z (by decide)
  have cw : (z%12)%4=z%4 := Nat.mod_mod_of_dvd z (by decide)
  obtain ⟨two,three⟩ := residues k
  constructor
  · intro even
    rw [Nat.even_iff] at even
    rw [two,ite_eq_left even,one_mul,Nat.mod_mod,←cv] at m3
    rw [three,ite_eq_left even,one_mul,Nat.mod_mod,←cw] at m4
    have bound : z%12 < 12 := Nat.mod_lt _ (by decide)
    omega
  constructor
  · intro odd
    rw [Nat.odd_iff] at odd
    rw [two,ite_eq_right (by omega),←cv] at m3
    rw [three,ite_eq_right (by omega),←cw] at m4
    have bound : z%12 < 12 := Nat.mod_lt _ (by decide)
    omega
  intro R hR
  refine ⟨(shortcutLabel_three_mul_add_one hR (Nat.odd_iff.mp hr)).trans (eqn ▸ shortcutLabel_two_pow_mul hR k z),?_,?_⟩
  · have prev : 3*(3^(k-1)*z)=N := by
      dsimp [N]
      conv => rhs; rw [show k=k-1+1 by omega,pow_succ']
      ring
    have prevMod : (3^(k-1)*z)%4=3 := by rw [←prev] at mod4; omega
    have prevStart : 2^(k-1)*z-1=(3*r-1)/2 := by
      have e : 2*(2^(k-1)*z)=3*r+1 := by
        conv => rhs; rw [eqn,show k=k-1+1 by omega,pow_succ']
        ring
      omega
    rw [←prevStart,←low,shortcutLabel_two_pow_mul_sub_one hR k,
      shortcutLabel_two_pow_mul_sub_one hR (k-1)]
    change R (N-1) ↔ _
    rw [←prev]
    exact (adjacent hR prevMod).symm
  · have m : (3*N)%4=3 := by omega
    have last : 2^(k+2)*z-1=4*(3*r+1)-1 := by
      rw [pow_add,eqn]; ring_nf
    have lastOut : 3^(k+2)*z=3*(3*N) := by rw [pow_add]; dsimp [N]; ring
    rw [←next,←last,shortcutLabel_two_pow_mul_sub_one hR (k+1),
      shortcutLabel_two_pow_mul_sub_one hR (k+2),lastOut,up]
    exact adjacent hR m

#print axioms odd_factor
#print axioms split_arithmetic
end CollatzConjecture.PairedArmMath

/-!
# A finite bound on starts staying above a given height at a dyadic clock

A parity-word weight gives the exponent 19/20 without logarithms or
asymptotics. The denominator 680 makes both power comparisons exact.
-/
namespace CollatzConjecture.PairedClock
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
local notation "a₀" => ((12:ℚ)/7)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 3000

private theorem upper (k x : ℕ) :
    2^k*T^[k] x ≤ 3^O k x*(x+2^k) := by
  induction k generalizing x with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutOddCount,pow_add]
    apply (Nat.mul_le_mul_left _ (ih _)).trans
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.two_pow_pos k
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one] <;> omega

private theorem needed {j m x : ℕ} (lo : 2^j≤ m) (hx : x<32*m) (h : m≤ T^[j] x) :
    429*j ≤ 2165+680*O j x := by
  have pm : 0< m := lt_of_lt_of_le (by positivity) lo
  have b : 2^j≤33*3^O j x := by
    apply Nat.le_of_mul_le_mul_right _ pm
    calc
      2^j*m ≤ 2^j*T^[j] x := Nat.mul_le_mul_left _ h
      _ ≤ 3^O j x*(x+2^j) := upper _ _
      _ ≤ 3^O j x*(33*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  calc
    (2:ℕ)^(429*j) = (2^j)^429 := by rw [mul_comm 429,pow_mul]
    _ ≤ (33*3^O j x)^429 := Nat.pow_le_pow_left b _
    _ = 33^429*(3^429)^O j x := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm (O j x)]
    _ ≤ 2^2165*(2^680)^O j x := Nat.mul_le_mul (by decide +kernel)
      (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = _ := by rw [pow_add,pow_mul]

private theorem weight {j s : ℕ} (h : 429*j ≤ 2165+680*s) :
    (1+a₀)^j ≤ (6*2^((19*j+19)/20))*a₀^s := by
  have mass : (1+a₀)^680 ≤ 2^646*a₀^429 := by decide +kernel
  have scale : a₀^2165 ≤ 6^680 := by decide +kernel
  have odd : (a₀^429)^j ≤ 6^680*(a₀^s)^680 := by
    rw [←pow_mul]
    have b := pow_le_pow_right₀ (by norm_num : 1≤ a₀) h
    rw [pow_add,mul_comm 680,pow_mul a₀ s 680] at b
    exact b.trans (mul_le_mul_of_nonneg_right scale (by positivity))
  have even : ((2:ℚ)^646)^j ≤ (2^((19*j+19)/20))^680 := by
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  apply le_of_pow_le_pow_left₀ (n:=680) (by decide) (by positivity)
  calc
    ((1+a₀)^j)^680 = ((1+a₀)^680)^j := by rw [←pow_mul,←pow_mul,mul_comm j]
    _ ≤ (2^646*a₀^429)^j := pow_le_pow_left₀ (by positivity) mass _
    _ ≤ (2^((19*j+19)/20))^680*(6^680*(a₀^s)^680) := by
      rw [mul_pow]
      exact mul_le_mul even odd (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,←mul_assoc,mul_comm _ (6^680)]

theorem survivor {j m : ℕ} (lo : 2^j≤ m) (hi : m<2^(j+1)) :
    ((range (32*m)).filter (fun r => m≤ T^[j] r)).card ≤ 384*2^((19*j+19)/20) := by
  let E := (range (32*m)).filter (fun r => m≤ T^[j] r)
  have sub : E ⊆ range (2^j*64) := by
    intro r hr
    have h := mem_range.mp (mem_filter.mp hr).1
    rw [pow_succ] at hi
    exact mem_range.mpr (by omega)
  suffices (E.card:ℚ) ≤ 384*2^((19*j+19)/20) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<(1+a₀)^j by positivity)
  calc
    (E.card:ℚ)*(1+a₀)^j = ∑ _x ∈ E, (1+a₀)^j := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ E, (6*2^((19*j+19)/20))*a₀^(O j x) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact weight (needed lo (mem_range.mp h) e)
    _ ≤ ∑ x ∈ range (2^j*64), (6*2^((19*j+19)/20))*a₀^(O j x) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by
      rw [←mul_sum,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
      norm_num
      ring

#print axioms survivor
end CollatzConjecture.PairedClock
