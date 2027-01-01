import Collatz.Community.Ledger.BalancedProtectedCofactors

/-! New physical visitors in n=6 mod9, using the second sibling16n+5.
All word lengths and cofactors are quantified. Standard inverse-word
algebra; no trajectory/residue certificate or convergence base input.
GPT-6.1-Sol, C8 helping C9/C7/C4; original authors retain credit. -/
namespace CollatzConjecture.SecondSiblingAlternatingDonors
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem double_step (x : ℕ) : shortcutStep (2*x)=x := by
  have ht := two_mul_step (2*x)
  have he : Even (2*x) := by rw [Nat.even_iff]; omega
  rw [ite_eq_left he] at ht
  omega

private theorem even_run (k x : ℕ) : shortcutStep^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2^(k+1)*x=2*(2^k*x) := by rw [pow_succ]; ring
    rw [he,iterate_succ_apply,double_step,ih]

theorem phase_transport (n s u : ℕ)
    (hsource : 16*n+3=3^(s+2)*u) (hn : ¬Even n) :
    shortcutStep^[6] (1+2*3^(s+1)*u)=shortcutStep n := by
  let x := 3^(s+1)*u
  have hp : (3:ℕ)^(s+2)=3*3^(s+1) := by
    rw [show s+2=(s+1)+1 by omega,pow_succ]; ring
  have hx : 3*x=16*n+3 := by
    rw [hp] at hsource
    dsimp [x]
    nlinarith only [hsource]
  have hoU : ¬Even (1+2*x) := by rw [Nat.even_iff]; omega
  have htU := two_mul_step (1+2*x)
  rw [ite_eq_right hoU] at htU
  have hU : shortcutStep (1+2*x)=16*n+5 := by omega
  have hoB : ¬Even (16*n+5) := by rw [Nat.even_iff]; omega
  have htB := two_mul_step (16*n+5)
  rw [ite_eq_right hoB] at htB
  have hB : shortcutStep (16*n+5)=8*(3*n+1) := by omega
  have hpair : shortcutStep^[2] (1+2*x)=8*(3*n+1) := by
    change shortcutStep (shortcutStep (1+2*x))=_
    rw [hU,hB]
  have htN := two_mul_step n
  rw [ite_eq_right hn] at htN
  have hN : 3*n+1=2*shortcutStep n := by omega
  have he : 8*(2*shortcutStep n)=2^4*shortcutStep n := by norm_num; ring
  have hinit : 1+2*3^(s+1)*u=1+2*x := by dsimp [x]; ring
  rw [hinit,show 6=4+2 by omega,iterate_add_apply,hpair,hN,he,even_run]

/-- Physical transport with independent prefix p; exact height selection
is handled separately, so C9's free-prefix budgets can reuse this lemma. -/
theorem visitor_transport (p n s u v : ℕ) (hp : 1 ≤ p) (hv : 0 < v)
    (hsource : 16*n+3=3^(s+2)*u)
    (hb : 3^(p-1)*v=4^(s+1)*u+1) (hn : ¬Even n) :
    shortcutStep^[p+2*s+7] (2^p*v-1)=shortcutStep n := by
  let z := 1+3*4^s*(2*u)
  have hpow : (3:ℕ)^p=3*3^(p-1) := by
    have he : p=p-1+1 := by omega
    conv_lhs => rw [he,pow_succ]
    ring
  have h4 : (4:ℕ)^(s+1)=4*4^s := by rw [pow_succ]; ring
  have hbal : 3^p*v-1=2*z := by
    rw [hpow]
    have he : 3*3^(p-1)*v=2*z+1 := by
      rw [h4] at hb
      dsimp [z]
      nlinarith only [hb]
    omega
  have hprefix := all_odd_prefix p v hv
  have hlead : shortcutStep^[p+1] (2^p*v-1)=z := by
    rw [iterate_succ_apply',hprefix,hbal,double_step]
  have halt : shortcutStep^[2*s] z=1+2*3^(s+1)*u := by
    have ht := alternating_transport s (2*u)
    change shortcutStep^[2*s] (1+3*4^s*(2*u))=_
    rw [ht]
    ring
  rw [show p+2*s+7=6+(2*s+(p+1)) by omega,iterate_add_apply,
    iterate_add_apply,hlead,halt]
  exact phase_transport n s u hsource hn

/-- A uniform original-height budget p=s+8, valid for every s>=0. -/
theorem visitor_smaller (n s u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hsource : 16*n+3=3^(s+2)*u)
    (hb : 3^(s+7)*v=4^(s+1)*u+1) :
    0 < 2^(s+8)*v-1 ∧ 2^(s+8)*v-1 < n := by
  have h24 : (2:ℕ)^s*4^s=8^s := by rw [←mul_pow]; norm_num
  have hp2 : (2:ℕ)^(s+8)=256*2^s := by rw [pow_add]; norm_num; ring
  have hp4 : (4:ℕ)^(s+1)=4*4^s := by rw [pow_succ]; ring
  have hfac : (2:ℕ)^(s+8)*4^(s+1)=1024*8^s := by
    rw [hp2,hp4]
    nlinarith only [h24]
  have hprod : 16*3^(s+7)*(2^(s+8)*v)=16384*8^s*u+4096*2^s := by
    calc
      _ = 16*2^(s+8)*(3^(s+7)*v) := by ring
      _ = 16*2^(s+8)*(4^(s+1)*u+1) := by rw [hb]
      _ = 16*(2^(s+8)*4^(s+1))*u+16*2^(s+8) := by ring
      _ = _ := by rw [hfac,hp2]; ring
  have hA : (3:ℕ)^(s+7)=2187*3^s := by rw [pow_add]; norm_num; ring
  have hN : (3:ℕ)^(s+2)=9*3^s := by rw [pow_add]; norm_num; ring
  have h9 : (3:ℕ)^s*3^s=9^s := by rw [←mul_pow]; norm_num
  have hAN : (3:ℕ)^(s+7)*3^(s+2)=19683*9^s := by
    rw [hA,hN]
    nlinarith only [h9]
  have htarget : 16*3^(s+7)*(n+1)=19683*9^s*u+28431*3^s := by
    calc
      _ = 3^(s+7)*(16*n+3+13) := by ring
      _ = 3^(s+7)*(3^(s+2)*u+13) := by rw [hsource]
      _ = (3^(s+7)*3^(s+2))*u+13*3^(s+7) := by ring
      _ = _ := by rw [hAN,hA]; ring
  have h89 : (8:ℕ)^s*u ≤ 9^s*u :=
    Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by omega) s)
  have h23 : (2:ℕ)^s ≤ 3^s := Nat.pow_le_pow_left (by omega) s
  have hp3 : 0<(3:ℕ)^s := by positivity
  have hz : 0 ≤ (9:ℕ)^s*u := Nat.zero_le _
  have hbound : 16*3^(s+7)*(2^(s+8)*v)<16*3^(s+7)*(n+1) := by
    rw [hprod,htarget]
    nlinarith only [h89,h23,hp3,hz]
  have hsmall : 2^(s+8)*v<n+1 := Nat.lt_of_mul_lt_mul_left hbound
  have hpos : 0<(2:ℕ)^s*v := by positivity
  have hm : 2 ≤ 2^(s+8)*v := by rw [hp2]; nlinarith
  constructor <;> omega

theorem family (n s u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hsource : 16*n+3=3^(s+2)*u)
    (hb : 3^(s+7)*v=4^(s+1)*u+1) (hn : ¬Even n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      shortcutStep^[3*s+15] m=shortcutStep n := by
  obtain ⟨hm,hs⟩ := visitor_smaller n s u v hu hv hsource hb
  have htransport := visitor_transport (s+8) n s u v (by omega) hv hsource
    (by simpa only [show s+8-1=s+7 by omega] using hb) hn
  refine ⟨2^(s+8)*v-1,hm,hs,?_⟩
  simpa only [show s+8+2*s+7=3*s+15 by omega] using htransport

theorem protected_23825_visitor (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < protectedSource (23825+39366*t) ∧
      shortcutStep^[15] m=shortcutStep (protectedSource (23825+39366*t)) := by
  let n := protectedSource (23825+39366*t)
  let u := (16*n+3)/9
  let v := (4*u+1)/2187
  have hn : 0 < n := by dsimp [n,protectedSource]; omega
  have hnmod : n%19683=11994 := by dsimp [n,protectedSource]; omega
  have hnu : 16*n+3=9*u := by dsimp [u]; omega
  have humod : u%2187=1640 := by dsimp [u]; omega
  have hu : 0 < u := by omega
  have hv : 0 < v := by dsimp [v]; omega
  have hb : 2187*v=4*u+1 := by dsimp [v]; omega
  have hnodd : ¬Even n := by rw [Nat.even_iff]; dsimp [n,protectedSource]; omega
  exact family n 0 u v hu hv (by simpa using hnu) (by simpa using hb) hnodd

theorem protected_23825_meetsSmaller (t : ℕ) :
    MeetsSmaller (protectedSource (23825+39366*t)) := by
  obtain ⟨m,hm,hs,ht⟩ := protected_23825_visitor t
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate 1
    (protectedSource (23825+39366*t))
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate 15 m
  refine ⟨m,i,j,hm,hs,?_⟩
  exact hi.trans (by simpa using ht.symm.trans hj.symm)

#print axioms phase_transport
#print axioms visitor_transport
#print axioms visitor_smaller
#print axioms family
#print axioms protected_23825_visitor
#print axioms protected_23825_meetsSmaller
end CollatzConjecture.SecondSiblingAlternatingDonors
