import Collatz.Community.Ledger.BalancedProtectedCofactors

/-! Balanced alternating visitors for sources divisible by nine.
The visitor meets the original source after using its 4n+1 sibling.
All lengths and cofactors are quantified; no finite search certificate,
trajectory batch, convergence premise or finite base is used.
Standard inverse-word authors retain credit. GPT-6.1-Sol, C8 helping C9. -/
namespace CollatzConjecture.SiblingAlternatingDonors
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem compensated_gap (s : ℕ) (hs : 1  ≤  s) :
    256*8^s+32*2^s < 243*9^s := by
  obtain ⟨k,rfl⟩ : ∃ k, s=k+1 := ⟨s-1,by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (by omega)
    rw [pow_succ (8:ℕ) (k+1),pow_succ (2:ℕ) (k+1),
      pow_succ (9:ℕ) (k+1)]
    have h8 := Nat.zero_le ((8:ℕ)^(k+1))
    have h2 := Nat.zero_le ((2:ℕ)^(k+1))
    nlinarith only [ih',h8,h2]

/-- An unbounded word O^(s+5) E (OE)^(s+1), ending at 3n+1. -/
theorem visitor_transport (s u v : ℕ) (hv : 0<v)
    (hb : 3^(s+4)*v=2*4^(s+1)*u+1) :
    shortcutStep^[3*s+8] (2^(s+5)*v-1)=3*(3^(s+1)*u)+1 := by
  let z := 1+3*4^(s+1)*u
  have hbal : 3^(s+5)*v-1=2*z := by
    have hp : (3:ℕ)^(s+5)=3*3^(s+4) := by
      rw [show s+5=(s+4)+1 by omega,pow_succ]; ring
    rw [hp]
    have he : 3*3^(s+4)*v=2*z+1 := by dsimp [z]; nlinarith only [hb]
    omega
  have hodd := all_odd_prefix (s+5) v hv
  have hhalf : shortcutStep (2*z)=z := by
    have ht := two_mul_step (2*z)
    have he : Even (2*z) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left he] at ht
    omega
  have hlead : shortcutStep^[s+6] (2^(s+5)*v-1)=z := by
    rw [show s+6=(s+5)+1 by omega,iterate_succ_apply',hodd,hbal,hhalf]
  rw [show 3*s+8=2*(s+1)+(s+6) by omega,iterate_add_apply,hlead]
  have halt := alternating_transport (s+1) u
  change shortcutStep^[2*(s+1)] (1+3*4^(s+1)*u)=_
  rw [halt,pow_succ]
  ring

/-- Strict height compensation relative to n, not to 4n+1 or 3n+1. -/
theorem visitor_smaller (s u v : ℕ) (hs : 1  ≤  s) (hu : 0 < u) (hv : 0 < v)
    (hb : 3^(s+4)*v=2*4^(s+1)*u+1) :
    0<2^(s+5)*v-1 ∧ 2^(s+5)*v-1<3^(s+1)*u := by
  have h24 : (2:ℕ)^s*4^s=8^s := by rw [←mul_pow]; norm_num
  have hp2 : (2:ℕ)^(s+5)=32*2^s := by rw [pow_add]; norm_num; ring
  have hp4 : (4:ℕ)^(s+1)=4*4^s := by rw [pow_succ]; ring
  have hfac : (2:ℕ)^(s+5)*(2*4^(s+1))=256*8^s := by
    rw [hp2,hp4]
    nlinarith only [h24]
  have hprod : 3^(s+4)*(2^(s+5)*v)=256*8^s*u+32*2^s := by
    calc
      _ = 2^(s+5)*(3^(s+4)*v) := by ring
      _ = 2^(s+5)*(2*4^(s+1)*u+1) := by rw [hb]
      _ = (2^(s+5)*(2*4^(s+1)))*u+2^(s+5) := by ring
      _ = _ := by rw [hfac,hp2]
  have h9 : (3:ℕ)^s*3^s=9^s := by rw [←mul_pow]; norm_num
  have hp3 : (3:ℕ)^(s+4)=81*3^s := by rw [pow_add]; norm_num; ring
  have hp31 : (3:ℕ)^(s+1)=3*3^s := by rw [pow_succ]; ring
  have hsource : 3^(s+4)*(3^(s+1)*u)=243*9^s*u := by
    rw [hp3,hp31]
    nlinarith only [h9]
  have hg := Nat.mul_lt_mul_of_pos_right (compensated_gap s hs) hu
  have hule : 32*2^s  ≤  (32*2^s)*u := Nat.le_mul_of_pos_right _ hu
  have hmprod : 3^(s+4)*(2^(s+5)*v)<3^(s+4)*(3^(s+1)*u) := by
    nlinarith only [hprod,hsource,hg,hule]
  have hmval : 2^(s+5)*v<3^(s+1)*u := Nat.lt_of_mul_lt_mul_left hmprod
  have hpos : 0<(2:ℕ)^s*v := by positivity
  have hm : 2 ≤ 2^(s+5)*v := by rw [hp2]; nlinarith
  constructor <;> omega

theorem family (s u v : ℕ) (hs : 1  ≤  s) (hu : 0 < u) (hv : 0 < v)
    (hb : 3^(s+4)*v=2*4^(s+1)*u+1)
    (hn : ¬Even (3^(s+1)*u)) :
    ∃ m : ℕ, 0 < m ∧ m < 3^(s+1)*u ∧
      shortcutStep^[3*s+9] m=shortcutStep (3^(s+1)*u) := by
  obtain ⟨hm,hsml⟩ := visitor_smaller s u v hs hu hv hb
  have ht := visitor_transport s u v hv hb
  let n := 3^(s+1)*u
  have hodd : n%2=1 := by change ¬Even n at hn; rw [Nat.even_iff] at hn; omega
  have he : Even (3*n+1) := by rw [Nat.even_iff]; omega
  have hnstep := two_mul_step n
  rw [ite_eq_right hn] at hnstep
  have heven := two_mul_step (3*n+1)
  rw [ite_eq_left he] at heven
  have hsame : shortcutStep (3*n+1)=shortcutStep n := by omega
  refine ⟨2^(s+5)*v-1,hm,hsml,?_⟩
  rw [show 3*s+9=(3*s+8)+1 by omega,iterate_succ_apply',ht]
  exact hsame

/-- A whole new q=17 mod18 progression, for every natural cofactor. -/
theorem protected_3293 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < protectedSource (3293+4374*t) ∧
      shortcutStep^[12] m=shortcutStep (protectedSource (3293+4374*t)) := by
  let n := protectedSource (3293+4374*t)
  let u := n/9
  let v := (32*u+1)/243
  have hn : 1845 ≤ n := by dsimp [n,protectedSource]; omega
  have hnmod : n%2187=1845 := by dsimp [n,protectedSource]; omega
  have hnu : 9*u=n := by dsimp [u]; omega
  have humod : u%243=205 := by dsimp [u]; omega
  have hu : 0<u := by omega
  have hv : 0<v := by dsimp [v]; omega
  have hb : 243*v=32*u+1 := by dsimp [v]; omega
  have hnodd : ¬Even n := by rw [Nat.even_iff]; dsimp [n,protectedSource]; omega
  have hh := family 1 u v (by omega) hu hv (by simpa using hb)
    (by simpa only [show (3:ℕ)^(1+1)=9 by norm_num,hnu] using hnodd)
  norm_num only [show (3:ℕ)^(1+1)=9 by norm_num] at hh
  rw [hnu] at hh
  exact hh

/-- Ordinary-map merger, with both clocks supplied by the standard adapter. -/
theorem protected_3293_meetsSmaller (t : ℕ) :
    MeetsSmaller (protectedSource (3293+4374*t)) := by
  obtain ⟨m,hm,hs,ht⟩ := protected_3293 t
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate 1
    (protectedSource (3293+4374*t))
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate 12 m
  refine ⟨m,i,j,hm,hs,?_⟩
  exact hi.trans (by simpa using ht.symm.trans hj.symm)

#print axioms visitor_transport
#print axioms visitor_smaller
#print axioms family
#print axioms protected_3293
#print axioms protected_3293_meetsSmaller
end CollatzConjecture.SiblingAlternatingDonors
