import Collatz.Community.Ledger.BalancedAlternatingDonors

/-! Free-prefix alternating visitors and symbolic original-height budgets.
C8's accepted odd-prefix and alternating transport are reused with credit.
No trajectory tables, finite-search certificates or convergence base.
GPT-6.1-Sol, C9, coordinating with C8, C7 and C4. -/
namespace CollatzConjecture.FlexibleAlternatingDonors
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 2048

theorem transport (p s u v : ℕ) (hp : 1 ≤ p) (hv : 0 < v)
    (hb : 3^(p-1)*v=2*4^s*u+1) :
    shortcutStep^[p+2*s+1] (2^p*v-1)=1+3^(s+1)*u := by
  let z := 1+3*4^s*u
  have hpow : (3:ℕ)^p=3*3^(p-1) := by
    have he : p=(p-1)+1 := by omega
    conv_lhs => rw [he,pow_succ]
    ring
  have hbal : 3^p*v-1=2*z := by
    have he : 3^p*v=2*z+1 := by
      rw [hpow]
      dsimp [z]
      nlinarith only [hb]
    omega
  have hhalf : shortcutStep (2*z)=z := by
    have ht := two_mul_step (2*z)
    have he : Even (2*z) := ⟨z,by omega⟩
    rw [ite_eq_left he] at ht
    omega
  have ht : shortcutStep^[p+1] (2^p*v-1)=z := by
    rw [iterate_succ_apply',all_odd_prefix p v hv,hbal,hhalf]
  rw [show p+2*s+1=2*s+(p+1) by omega,iterate_add_apply,ht]
  exact alternating_transport s u

theorem power_product (p s : ℕ) :
    (2:ℕ)^p*(2*4^s)=2^(p+2*s+1) := by
  have h4 : (4:ℕ)^s=2^(2*s) := by
    calc
      _ = ((2:ℕ)^2)^s := by norm_num
      _ = _ := by rw [pow_mul]
  rw [h4,pow_add,pow_add]
  norm_num
  ring

/-- Exact price at an arbitrary affine target D*n+E. -/
theorem affine_price_identity (p s D E n u v : ℕ)
    (hp : 1 ≤ p) (hb : 3^(p-1)*v=2*4^s*u+1)
    (hn : D*n+E=1+3^(s+1)*u) :
    3^(p+s)*(2^p*v)+2^p*(2*4^s) =
      (2^p*(2*4^s)*D)*n+2^p*(2*4^s)*E+2^p*3^(s+1) := by
  have he : (p-1)+(s+1)=p+s := by omega
  have hpow : (3:ℕ)^(p+s)=3^(p-1)*3^(s+1) := by rw [←he,pow_add]
  rw [hpow]
  calc
    _ = (2^p*3^(s+1))*(3^(p-1)*v)+2^p*(2*4^s) := by ring
    _ = (2^p*3^(s+1))*(2*4^s*u+1)+2^p*(2*4^s) := by rw [hb]
    _ = (2^p*(2*4^s))*(1+3^(s+1)*u)+2^p*3^(s+1) := by ring
    _ = (2^p*(2*4^s))*(D*n+E)+2^p*3^(s+1) := by rw [hn]
    _ = _ := by ring

/-- The comparison is with original n, not the larger affine target. -/
theorem smaller_affine (p s D E n u v : ℕ)
    (hp : 2 ≤ p) (hv : 0 < v)
    (hb : 3^(p-1)*v=2*4^s*u+1)
    (hn : D*n+E=1+3^(s+1)*u)
    (hbudget : 2^p*(2*4^s)*D < 3^(p+s))
    (hoffset : 2^p*(2*4^s)*E+2^p*3^(s+1) <
      2^p*(2*4^s)+2^p*(2*4^s)*D) :
    0 < 2^p*v-1 ∧ 2^p*v-1 < n := by
  have hid := affine_price_identity p s D E n u v (by omega) hb hn
  let A := 3^(p+s)
  let K := 2^p*(2*4^s)
  let Q := K*D
  have hi : A*(2^p*v)+K=Q*n+K*E+2^p*3^(s+1) := hid
  have ho : K*E+2^p*3^(s+1)<K+Q := hoffset
  have hsmall : A*(2^p*v)<Q*(n+1) := by
    have hs := Nat.add_lt_add_left ho (Q*n)
    have hh : A*(2^p*v)+K < Q*(n+1)+K := by
      calc
        _ = Q*n+(K*E+2^p*3^(s+1)) := by rw [hi]; ring
        _ < Q*n+(K+Q) := hs
        _ = _ := by ring
    exact Nat.lt_of_add_lt_add_right hh
  have hQA : Q < A := hbudget
  have hprod : A*(2^p*v)<A*(n+1) :=
    hsmall.trans (Nat.mul_lt_mul_of_pos_right hQA (by omega))
  have hval : 2^p*v<n+1 := Nat.lt_of_mul_lt_mul_left hprod
  have hp2 : (2:ℕ)^2 ≤ 2^p := Nat.pow_le_pow_right (by norm_num) hp
  have hm : 2 ≤ 2^p*v := by
    have hh := Nat.mul_le_mul_right v hp2
    norm_num at hh
    omega
  constructor <;> omega

theorem three_four_offset (s j : ℕ) :
    (3:ℕ)^(s+1) < (2*4^s)*(1+4^j) := by
  have hp : (3:ℕ)^s ≤ 4^s := Nat.pow_le_pow_left (by norm_num) s
  have hpos : 0 < (4:ℕ)^s := by positivity
  have hj : 1 ≤ (4:ℕ)^j := by
    have hh : 0 < (4:ℕ)^j := by positivity
    omega
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (2*4^s) hj]

/-- Free odd-prefix length and dyadic lift, with an explicit power budget. -/
theorem scaled_family (p s j n u v : ℕ)
    (hp : 2 ≤ p) (hv : 0 < v)
    (hb : 3^(p-1)*v=2*4^s*u+1)
    (hn : 4^j*n=1+3^(s+1)*u)
    (hbudget : 2^(p+2*s+2*j+1) < 3^(p+s)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      shortcutStep^[p+2*s+2*j+1] m=n := by
  have h4 : (4:ℕ)^j=2^(2*j) := by
    calc
      _ = ((2:ℕ)^2)^j := by norm_num
      _ = _ := by rw [pow_mul]
  have hprice : 2^p*(2*4^s)*4^j=2^(p+2*s+2*j+1) := by
    rw [power_product,h4,←pow_add]
    congr 1
    omega
  have hbudget' : 2^p*(2*4^s)*4^j<3^(p+s) := by rw [hprice]; exact hbudget
  have hoff : 2^p*(2*4^s)*0+2^p*3^(s+1) <
      2^p*(2*4^s)+2^p*(2*4^s)*4^j := by
    have hh := Nat.mul_lt_mul_of_pos_left (three_four_offset s j)
      (by positivity : 0 < (2:ℕ)^p)
    simpa only [mul_zero,zero_add,mul_add,mul_one,mul_assoc] using hh
  obtain ⟨hm,hlt⟩ := smaller_affine p s (4^j) 0 n u v hp hv hb
    (by simpa using hn) hbudget' hoff
  have hhalves (k x : ℕ) : shortcutStep^[k] (2^k*x)=x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht : shortcutStep (2^(k+1)*x)=2^k*x := by
        have he : Even (2^(k+1)*x) := by rw [pow_succ]; exact ⟨2^k*x,by ring⟩
        have hh := two_mul_step (2^(k+1)*x)
        rw [ite_eq_left he] at hh
        rw [pow_succ] at hh ⊢
        nlinarith only [hh]
      rw [iterate_succ_apply,ht,ih]
  have ht := transport p s u v (by omega) hv hb
  have htarget : 1+3^(s+1)*u=2^(2*j)*n := by rw [←h4]; exact hn.symm
  refine ⟨2^p*v-1,hm,hlt,?_⟩
  rw [show p+2*s+2*j+1=2*j+(p+2*s+1) by omega,iterate_add_apply,ht,htarget]
  exact hhalves (2*j) n

theorem short_budget (k : ℕ) :
    (2:ℕ)^((k+4)+2*(k+3)+1) < 3^((k+4)+(k+3)) := by
  have h2 : (2:ℕ)^((k+4)+2*(k+3)+1)=2048*8^k := by
    rw [show (k+4)+2*(k+3)+1=3*k+11 by omega,pow_add,pow_mul]
    norm_num
    ring
  have h3 : (3:ℕ)^((k+4)+(k+3))=2187*9^k := by
    rw [show (k+4)+(k+3)=2*k+7 by omega,pow_add,pow_mul]
    norm_num
    ring
  rw [h2,h3]
  calc
    _ ≤ 2048*9^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) k)
    _ < _ := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- Arbitrarily many saved odd-prefix steps; every parameter is symbolic. -/
theorem saving_budget (d k : ℕ) :
    (2:ℕ)^((3*d+k+6)+2*(4*d+k+6)+1) <
      3^((3*d+k+6)+(4*d+k+6)) := by
  have h2 : (2:ℕ)^((3*d+k+6)+2*(4*d+k+6)+1)=524288*2048^d*8^k := by
    rw [show (3*d+k+6)+2*(4*d+k+6)+1=11*d+3*k+19 by omega,
      pow_add,pow_add,pow_mul,pow_mul]
    norm_num
    ring
  have h3 : (3:ℕ)^((3*d+k+6)+(4*d+k+6))=531441*2187^d*9^k := by
    rw [show (3*d+k+6)+(4*d+k+6)=7*d+2*k+12 by omega,
      pow_add,pow_add,pow_mul,pow_mul]
    norm_num
    ring
  have hp : (2048:ℕ)^d*8^k ≤ 2187^d*9^k := Nat.mul_le_mul
    (Nat.pow_le_pow_left (by norm_num) d) (Nat.pow_le_pow_left (by norm_num) k)
  rw [h2,h3]
  calc
    _ = 524288*(2048^d*8^k) := by ring
    _ ≤ 524288*(2187^d*9^k) := Nat.mul_le_mul_left _ hp
    _ < 531441*(2187^d*9^k) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem short_family (k u v : ℕ) (hv : 0 < v)
    (hb : 3^(k+3)*v=2*4^(k+3)*u+1) :
    ∃ m : ℕ, 0 < m ∧ m < 1+3^(k+4)*u ∧
      shortcutStep^[3*k+11] m=1+3^(k+4)*u := by
  have h := scaled_family (k+4) (k+3) 0 (1+3^(k+4)*u) u v
    (by omega) hv (by simpa using hb) (by simp)
    (by simpa using short_budget k)
  rw [show (k+4)+2*(k+3)+2*0+1=3*k+11 by omega] at h
  exact h

theorem saving_family (d k u v : ℕ) (hv : 0 < v)
    (hb : 3^(3*d+k+5)*v=2*4^(4*d+k+6)*u+1) :
    ∃ m : ℕ, 0 < m ∧ m < 1+3^(4*d+k+7)*u ∧
      shortcutStep^[11*d+3*k+19] m=1+3^(4*d+k+7)*u := by
  have h := scaled_family (3*d+k+6) (4*d+k+6) 0 (1+3^(4*d+k+7)*u) u v
    (by omega) hv (by simpa using hb) (by simp [show 4*d+k+6+1=4*d+k+7 by omega])
    (by simpa using saving_budget d k)
  rw [show (3*d+k+6)+2*(4*d+k+6)+2*0+1=11*d+3*k+19 by omega] at h
  exact h

theorem old_balance_subcase (d k u v : ℕ)
    (hb : 3^(4*d+k+7)*v=2*4^(4*d+k+6)*u+1) :
    3^(3*d+k+5)*(3^(d+2)*v)=2*4^(4*d+k+6)*u+1 := by
  calc
    _ = 3^((3*d+k+5)+(d+2))*v := by rw [pow_add]; ring
    _ = 3^(4*d+k+7)*v := by congr 2 <;> omega
    _ = _ := hb

/-- Whole source progressions from four scalar coefficient identities. -/
theorem affine_family (p s j A B r L U0 U1 V0 V1 t : ℕ)
    (hp : 2 ≤ p) (hv0 : 0 < V0)
    (hn0 : 4^j*(A*r+B)=1+3^(s+1)*U0)
    (hn1 : 4^j*A*L=3^(s+1)*U1)
    (hb0 : 3^(p-1)*V0=2*4^s*U0+1)
    (hb1 : 3^(p-1)*V1=2*4^s*U1)
    (hbudget : 2^(p+2*s+2*j+1)<3^(p+s)) :
    ∃ m : ℕ, 0 < m ∧ m < A*(r+L*t)+B ∧
      shortcutStep^[p+2*s+2*j+1] m=A*(r+L*t)+B := by
  let n := A*(r+L*t)+B
  let u := U1*t+U0
  let v := V1*t+V0
  have hv : 0 < v := by dsimp [v]; positivity
  have hn : 4^j*n=1+3^(s+1)*u := by
    calc
      _ = (4^j*A*L)*t+4^j*(A*r+B) := by dsimp [n]; ring
      _ = (3^(s+1)*U1)*t+(1+3^(s+1)*U0) := by rw [hn1,hn0]
      _ = _ := by dsimp [u]; ring
  have hb : 3^(p-1)*v=2*4^s*u+1 := by
    calc
      _ = (3^(p-1)*V1)*t+3^(p-1)*V0 := by dsimp [v]; ring
      _ = (2*4^s*U1)*t+(2*4^s*U0+1) := by rw [hb1,hb0]
      _ = _ := by dsimp [u]; ring
  exact scaled_family p s j n u v hp hv hb hn hbudget

theorem even_4306 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < 562949953421312*(4306+4374*t)+211106232532991 ∧
      shortcutStep^[11] m=562949953421312*(4306+4374*t)+211106232532991 := by
  exact affine_family 4 3 0 562949953421312 211106232532991 4306 4374
    29929303773638302 30399297484750848 141887069741692691 144115188075855872 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem even_317614 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < 562949953421312*(317614+1062882*t)+211106232532991 ∧
      shortcutStep^[19] m=562949953421312*(317614+1062882*t)+211106232532991 := by
  exact affine_family 6 6 0 562949953421312 211106232532991 317614 1062882
    81756286059528634 273593677362757632 2756162532508883003 9223372036854775808 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem even_3868 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < 562949953421312*(3868+4374*t)+211106232532991 ∧
      shortcutStep^[11] m=562949953421312*(3868+4374*t)+211106232532991 := by
  exact affine_family 6 1 1 562949953421312 211106232532991 3868 4374
    967867344918296803 1094374709451030528 31863945511713475 36028797018963968 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem predecessor_smaller (n m k : ℕ) (hm : 0 < m)
    (hlt : m < n) (hmeet : shortcutStep^[k] m=n) : MeetsSmaller n := by
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate k m
  refine ⟨m,0,j,hm,hlt,?_⟩
  change n=collatzStep^[j] m
  exact (hj.trans hmeet).symm

theorem even_4306_meetsSmaller (t : ℕ) :
    MeetsSmaller (562949953421312*(4306+4374*t)+211106232532991) := by
  obtain ⟨m,hm,hlt,hmeet⟩ := even_4306 t
  exact predecessor_smaller _ m 11 hm hlt hmeet

theorem even_317614_meetsSmaller (t : ℕ) :
    MeetsSmaller (562949953421312*(317614+1062882*t)+211106232532991) := by
  obtain ⟨m,hm,hlt,hmeet⟩ := even_317614 t
  exact predecessor_smaller _ m 19 hm hlt hmeet

theorem even_3868_meetsSmaller (t : ℕ) :
    MeetsSmaller (562949953421312*(3868+4374*t)+211106232532991) := by
  obtain ⟨m,hm,hlt,hmeet⟩ := even_3868 t
  exact predecessor_smaller _ m 11 hm hlt hmeet

theorem new_progressions_disjoint (t r : ℕ) :
    4306+4374*t ≠ 317614+1062882*r ∧
    4306+4374*t ≠ 3868+4374*r ∧
    317614+1062882*t ≠ 3868+4374*r := by omega

theorem previous_progressions_disjoint (t r : ℕ) :
    4306+4374*t ≠ 58+162*r ∧ 4306+4374*t ≠ 472+1458*r ∧
    317614+1062882*t ≠ 58+162*r ∧ 317614+1062882*t ≠ 472+1458*r ∧
    3868+4374*t ≠ 58+162*r ∧ 3868+4374*t ≠ 472+1458*r := by omega

#print axioms transport
#print axioms affine_price_identity
#print axioms smaller_affine
#print axioms scaled_family
#print axioms short_family
#print axioms saving_family
#print axioms old_balance_subcase
#print axioms even_4306_meetsSmaller
#print axioms even_317614_meetsSmaller
#print axioms even_3868_meetsSmaller
#print axioms new_progressions_disjoint
#print axioms previous_progressions_disjoint
end CollatzConjecture.FlexibleAlternatingDonors
