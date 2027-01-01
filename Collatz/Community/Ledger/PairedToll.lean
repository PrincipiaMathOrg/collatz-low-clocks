import Collatz.Community.Ledger.PairedStrip

/-!
# Explicit visitor height at any primary clock

The odd-input charge works on a single terminal segment. It does not
use an asymptotic estimate, a bound on either clock, a lower floor on
the component, or a restriction to simple prefixes.
-/
namespace CollatzConjecture.PairedToll
open Function PairedStrip PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
local notation "O" => shortcutOddCount
set_option maxHeartbeats 4500000
variable {n x y k l i j M D : ℕ}

/-- Only odd inputs on the segment are tested. -/
theorem charge (h : ∀ r, r<l → T^[r] y%2=1 → 3*T^[r] y≤M) :
    S l y*y*(M+O l y) ≤ 2^l*T^[l] y*M := by
  induction l generalizing y with
  | zero => simp [shortcutSlope,shortcutOddCount]
  | succ l ih =>
    have next := ih (y:=T y) (fun r u => by
      rw [←iterate_succ_apply]
      exact h (r+1) (by omega))
    have first : (if Even y then 1 else 3)*y*(M+O (l+1) y) ≤
        2*T y*(M+O l (T y)) := by
      rw [shortcutOddCount_succ_mod]
      split
      · rename_i e
        have a := Nat.even_iff.mp e
        rw [a,Nat.add_zero,one_mul,shortcutStep_of_mod_two_eq_zero a,
          show 2*(y/2)=y by omega]
      rename_i e
      have a : y%2=1 := Nat.not_even_iff.mp e
      have b : 3*y≤M := h 0 (Nat.zero_lt_succ _) a
      have c := two_mul_shortcutStep_of_mod_two_eq_one a
      rw [c,a,Nat.add_mul,Nat.one_mul,←Nat.add_assoc M,Nat.mul_add _ _ 1,Nat.mul_one]
      omega
    rw [shortcutSlope,iterate_succ_apply,pow_succ']
    calc
      _ = S l (T y)*((if Even y then 1 else 3)*y*(M+O (l+1) y)) := by ring
      _ ≤ S l (T y)*(2*T y*(M+O l (T y))) := Nat.mul_le_mul_left _ first
      _ = 2*(S l (T y)*T y*(M+O l (T y))) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 next

private theorem peak (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  obtain ⟨m,e⟩ := h
  have p : 0 < m := Nat.pos_of_mul_pos_left (show 0<2^i*m by omega)
  have f := shortcutIterate_two_pow_mul_sub_one_add_one i p
  rw [←e,Nat.add_sub_cancel] at f
  rw [f,e,Nat.mul_left_comm]

/-- The normalized affine error of the segment is strictly below 1/n. -/
theorem discount (h : 2^i ∣ n+1) (d : 3^D ∣ n) (p : 0<n)
    (e : T^[l] y=T^[i] n) (o : O l y=i+D) :
    2^l*T^[l] y*n < S l y*y*(n+1) := by
  have a := shortcutOddCount_le l y
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show i≤l by omega)
  obtain ⟨u,b,z,_,g⟩ := PairedStrip.split h d e o
  have f : 2^q*(3^i*n) ≤ S (i+q) y*y := by
    rw [shortcutSlope_eq_three_pow,o,pow_add,z,g]
    calc
      _ = 3^i*3^D*(2^q*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ f)
  rw [pow_add,e]
  calc
    _ = 2^q*(2^i*T^[i] n)*n := by ring
    _ < 2^q*(2^i*(T^[i] n+1))*n := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega)
        (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) p
    _ = _ := by rw [peak h]; ring

/-- No clock bounds. A visitor in any of the three classes must
have a large odd input strictly before the meeting. -/
theorem linear (p : 0<n) (h : 2^(i+67) ∣ n+1) (w : 24≤D) (d : 3^D ∣ n)
    (bad : Target x n) (e : T^[j] x=T^[i] n) :
    ∃ k, 0<k ∧ k<j ∧ T^[k] x%2=1 ∧ (i+D)*n<3*T^[k] x := by
  have b := excess p h w d e bad
  obtain ⟨k,l,c,v,u,_,o⟩ := cut (m:=i+D-1) (x:=x) (j:=j) (by omega)
  rw [show i+D-1+1=i+D by omega] at o
  have m : T^[l] (T^[k] x)=T^[i] n := by rw [←iterate_add_apply,Nat.add_comm,c,e]
  have f := discount ((Nat.pow_dvd_pow 2 (show i ≤ i+67 by omega)).trans h) d p m o
  by_contra! no
  have r := charge (M:=(i+D)*n) (l:=l) (y:=T^[k] x) (by
    intro a t odd
    rw [←iterate_add_apply] at odd ⊢
    exact no (a+k) (by omega) (by omega) odd)
  rw [o] at r
  apply (Nat.mul_lt_mul_of_pos_right f (show 0 < i+D by omega)).not_ge
  convert r using 1 <;> ring

#print axioms charge
#print axioms discount
#print axioms linear
end CollatzConjecture.PairedToll

namespace CollatzConjecture.PairedToll
open Function PairedStrip PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
local notation "O" => shortcutOddCount
set_option maxHeartbeats 4500000
variable {n x y k l i j M D : ℕ}

/-- Odd inputs at most M in the half-open prefix. -/
def visits (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, y => visits M l (T y) + if y%2=1 ∧ y≤M then 1 else 0

theorem counted (M l y : ℕ) :
    S l y*y*(3*M+visits M l y) ≤ 2^l*T^[l] y*(3*M) := by
  induction l generalizing y with
  | zero => simp [shortcutSlope,visits]
  | succ l ih =>
    have first : (if Even y then 1 else 3)*y*(3*M+visits M (l+1) y) ≤
        2*T y*(3*M+visits M l (T y)) := by
      rw [visits]
      split
      · rename_i e
        have a := Nat.even_iff.mp e
        rw [ite_eq_right (by omega),Nat.add_zero,one_mul,shortcutStep_of_mod_two_eq_zero a,
          show 2*(y/2)=y by omega]
      rename_i e
      have a : y%2=1 := Nat.not_even_iff.mp e
      rw [two_mul_shortcutStep_of_mod_two_eq_one a,Nat.add_mul,Nat.one_mul]
      split
      · rw [←Nat.add_assoc,Nat.mul_add _ _ 1,Nat.mul_one]; omega
      rw [Nat.add_zero]; omega
    rw [shortcutSlope,iterate_succ_apply,pow_succ']
    calc
      _ = S l (T y)*((if Even y then 1 else 3)*y*(3*M+visits M (l+1) y)) := by ring
      _ ≤ S l (T y)*(2*T y*(3*M+visits M l (T y))) := Nat.mul_le_mul_left _ first
      _ = 2*(S l (T y)*T y*(3*M+visits M l (T y))) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (ih (T y))

/-- All positive cutoffs work simultaneously on one terminal segment. -/
theorem distribution (p : 0<n) (h : 2^(i+67) ∣ n+1) (w : 24≤D) (d : 3^D ∣ n)
    (bad : Target x n) (e : T^[j] x=T^[i] n) :
    ∃ k l, k+l=j ∧ 0<k ∧ 0<l ∧ (T^[k] x)%2=1 ∧ O l (T^[k] x)=i+D ∧
      ∀ M : ℕ, 0<M → n * visits M l (T^[k] x) < 3*M := by
  have b := excess p h w d e bad
  obtain ⟨k,l,c,v,u,odd,o⟩ := cut (m:=i+D-1) (x:=x) (j:=j) (by omega)
  rw [show i+D-1+1=i+D by omega] at o
  have m : T^[l] (T^[k] x)=T^[i] n := by rw [←iterate_add_apply,Nat.add_comm,c,e]
  have f := discount ((Nat.pow_dvd_pow 2 (show i ≤ i+67 by omega)).trans h) d p m o
  refine ⟨k,l,c,v,u,odd,o,?_⟩
  intro M pos
  by_contra! ne
  apply (Nat.mul_lt_mul_of_pos_right f (show 0<3*M by omega)).not_ge
  have r := counted M l (T^[k] x)
  calc
    _ = S l (T^[k] x)*T^[k] x*(n*(3*M)+3*M) := by ring
    _ ≤ S l (T^[k] x)*T^[k] x*(n*(3*M)+n*visits M l (T^[k] x)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = S l (T^[k] x)*T^[k] x*(3*M+visits M l (T^[k] x))*n := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_right n r using 1; ring

#print axioms counted
#print axioms distribution
end CollatzConjecture.PairedToll

namespace CollatzConjecture.PairedToll
open Function PairedOrbitCover PairedGapTransfer PairedChains PairedStrip
local notation "T" => shortcutStep
/-- Prescribed delays and a prescribed trit depth, with no dependence of
that depth on either the primary horizon or a limiting argument. -/
theorem realizations (I D N b : ℕ) (depths : List ℕ) (w : 24≤D) :
    ∃ n v p r, N<n ∧ 1<n ∧ 3^D ∣ n ∧ 2^(I+67) ∣ n+1 ∧
      2^40*threshold v<n ∧ n<C v ∧ I<r ∧ r≤2*I+151 ∧
      T^[r] n=C v ∧ Trace b p depths v ∧
      T^[clock b depths+r] n=B p ∧ 0<p ∧ 2^40*p≤n ∧
      Hit n (n/2^40+1) ∧ Hit (C v) (threshold v) ∧
      ∀ i j x, i≤I → Target x n → T^[j] x=T^[i] n →
        ∃ k, 0<k ∧ k<j ∧ T^[k] x%2=1 ∧ (i+D)*n<3*T^[k] x := by
  obtain ⟨c,h,r,g⟩ := hc I D
  obtain ⟨v,p,m,t,e⟩ := realize b depths h c N
  have u := e.entry
  obtain ⟨n,lo,hi,a,o,rr,kk,k,_⟩ := g v u.pos u.fee t
  have q := u.price
  have first : N<n ∧ 1<n ∧ 2^40*p≤n := by
    have r := lo
    rw [threshold,u.fee] at r
    omega
  have z : T^[clock b depths+r] n=B p := by rw [iterate_add_apply,k,e.run]
  refine ⟨n,v,p,r,first.1,first.2.1,a,o,lo,hi,rr,kk,k,e,z,q.1,first.2.2,
    .inr ⟨p,q.1,by omega,⟨_,0,z⟩⟩,u.paid,?_⟩
  intro i j x f
  exact linear (by omega) ((Nat.pow_dvd_pow 2 (show i+67≤I+67 by omega)).trans o) w a

#print axioms realizations
end CollatzConjecture.PairedToll
