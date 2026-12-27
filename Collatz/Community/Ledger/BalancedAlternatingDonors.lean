import Collatz.Community.Ledger.ProtectedRunReturnAlgebra

/-! Uniform smaller visitors from a balanced alternating inverse word.
No finite residue checker, supplied trajectory, convergence premise, or
computational base is used. Standard inverse-word mathematics and the
original project authors retain credit. GPT-6.1-Sol, C8 assisting C9. -/
namespace CollatzConjecture.BalancedAlternatingDonors
open Function ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem all_odd_prefix (a v : ℕ) (hv : 0<v) :
    shortcutStep^[a] (2^a*v-1)=3^a*v-1 := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    let w := 2^a*v
    have hw : 0<w := by dsimp [w]; positivity
    have hs : 2^(a+1)*v-1=2*w-1 := by
      rw [pow_succ]
      dsimp [w]
      congr 1
      ring
    have ho : ¬Even (2*w-1) := by rw [Nat.even_iff]; omega
    have ht : shortcutStep (2*w-1)=3*w-1 := by
      have he := two_mul_step (2*w-1)
      rw [ite_eq_right ho] at he
      omega
    rw [hs,iterate_succ_apply,ht]
    have he : 3*w-1=2^a*(3*v)-1 := by dsimp [w]; congr 1; ring
    rw [he,ih (3*v) (by positivity),pow_succ]
    congr 1
    ring

/-- The inverse OE chain is transported by induction in its entire length. -/
theorem alternating_transport (s u : ℕ) :
    shortcutStep^[2*s] (1+3*4^s*u)=1+3^(s+1)*u := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    let w := 4^s*u
    have hs : 1+3*4^(s+1)*u=1+12*w := by
      rw [pow_succ]
      dsimp [w]
      ring
    have ho : ¬Even (1+12*w) := by rw [Nat.even_iff]; omega
    have he : Even (2+18*w) := by rw [Nat.even_iff]; omega
    have ht₁ : shortcutStep (1+12*w)=2+18*w := by
      have ht := two_mul_step (1+12*w)
      rw [ite_eq_right ho] at ht
      omega
    have ht₂ : shortcutStep (2+18*w)=1+9*w := by
      have ht := two_mul_step (2+18*w)
      rw [ite_eq_left he] at ht
      omega
    have hpair : shortcutStep^[2] (1+3*4^(s+1)*u)=1+3*4^s*(3*u) := by
      rw [hs]
      change shortcutStep (shortcutStep (1+12*w))=1+3*4^s*(3*u)
      rw [ht₁,ht₂]
      dsimp [w]
      ring
    rw [show 2*(s+1)=2*s+2 by omega,iterate_add_apply,hpair,ih]
    rw [pow_succ]
    ring

theorem eight_nine_gap (s : ℕ) : (8:ℕ)^(s+1)<9^(s+1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ (8:ℕ) (s+1),pow_succ (9:ℕ) (s+1)]
    have hp : 0<(9:ℕ)^(s+1) := by positivity
    nlinarith

theorem two_three_gap (s : ℕ) : (2:ℕ)^(s+1)<3^(s+1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ (2:ℕ) (s+1),pow_succ (3:ℕ) (s+1)]
    have hp : 0<(3:ℕ)^(s+1) := by positivity
    nlinarith

/-- Balance for an arbitrary number of alternating inverse blocks. -/
theorem visitor_transport (s u v : ℕ) (hv : 0<v)
    (hb : 3^(s+1)*v=2*4^s*u+1) :
    shortcutStep^[3*s+3] (2^(s+2)*v-1)=1+3^(s+1)*u := by
  let z := 1+3*4^s*u
  have hbal : 3^(s+2)*v-1=2*z := by
    have hp : (3:ℕ)^(s+2)=3*3^(s+1) := by rw [show s+2=(s+1)+1 by omega,pow_succ]; ring
    rw [hp]
    have he : 3*3^(s+1)*v=2*z+1 := by
      dsimp [z]
      nlinarith only [hb]
    omega
  have hodd := all_odd_prefix (s+2) v hv
  have hhalf : shortcutStep (2*z)=z := by
    have ht := two_mul_step (2*z)
    have he : Even (2*z) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left he] at ht
    omega
  have ht : shortcutStep^[s+3] (2^(s+2)*v-1)=z := by
    rw [show s+3=(s+2)+1 by omega,iterate_succ_apply',hodd,hbal,hhalf]
  rw [show 3*s+3=2*s+(s+3) by omega,iterate_add_apply,ht]
  exact alternating_transport s u

/-- The comparison is with the original source 1+3^(s+1)u. -/
theorem visitor_smaller (s u v : ℕ) (hu : 0<u) (hv : 0<v)
    (hb : 3^(s+1)*v=2*4^s*u+1) :
    0<2^(s+2)*v-1 ∧ 2^(s+2)*v-1<1+3^(s+1)*u := by
  have h24 : (2:ℕ)^s*4^s=8^s := by rw [←mul_pow]; norm_num
  have hp2 : (2:ℕ)^(s+2)=4*2^s := by rw [pow_add]; norm_num; ring
  have hp8 : (8:ℕ)^(s+1)=8*8^s := by rw [pow_succ]; ring
  have hfac : (2:ℕ)^(s+2)*(2*4^s)=8^(s+1) := by
    rw [hp2,hp8]
    nlinarith only [h24]
  have hprod : 3^(s+1)*(2^(s+2)*v)=8^(s+1)*u+2^(s+2) := by
    calc
      _ = 2^(s+2)*(3^(s+1)*v) := by ring
      _ = 2^(s+2)*(2*4^s*u+1) := by rw [hb]
      _ = (2^(s+2)*(2*4^s))*u+2^(s+2) := by ring
      _ = _ := by rw [hfac]
  have h33 : (3:ℕ)^(s+1)*3^(s+1)=9^(s+1) := by rw [←mul_pow]; norm_num
  have hmu := Nat.mul_lt_mul_of_pos_right (eight_nine_gap s) hu
  have h23 := two_three_gap s
  have hpow : (2:ℕ)^(s+2)=2*2^(s+1) := by rw [show s+2=(s+1)+1 by omega,pow_succ]; ring
  have hboundprod : 3^(s+1)*(2^(s+2)*v) <
      3^(s+1)*((1+3^(s+1)*u)+1) := by
    nlinarith [hprod,h33,hpow]
  have hsmall : 2^(s+2)*v < (1+3^(s+1)*u)+1 :=
    Nat.lt_of_mul_lt_mul_left hboundprod
  have hpowpos : 0<(2:ℕ)^s*v := by positivity
  have hm : 2≤2^(s+2)*v := by rw [hp2]; nlinarith
  constructor <;> omega

/-- A uniform positive smaller-start merger, with no convergence hypothesis. -/
theorem family (s u v : ℕ) (hu : 0<u) (hv : 0<v)
    (hb : 3^(s+1)*v=2*4^s*u+1) :
    ∃ m : ℕ, 0 < m ∧ m < 1+3^(s+1)*u ∧
      shortcutStep^[3*s+3] m=1+3^(s+1)*u := by
  obtain ⟨hm,hs⟩ := visitor_smaller s u v hu hv hb
  exact ⟨2^(s+2)*v-1,hm,hs,visitor_transport s u v hv hb⟩

#print axioms all_odd_prefix
#print axioms alternating_transport
#print axioms visitor_transport
#print axioms visitor_smaller
#print axioms family
end CollatzConjecture.BalancedAlternatingDonors
