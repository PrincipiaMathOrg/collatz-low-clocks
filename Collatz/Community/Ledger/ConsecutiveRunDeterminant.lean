import Mathlib

/-! Bilinear adjacent-master constraints. Generic integer arithmetic, with
no analytic, finite-convergence, matrix, or cycle-count premise.
The identities use the existing two-master setup; no novelty claim is made
for elementary determinant arithmetic. GPT-6.1-Sol. -/

namespace CollatzConjecture.ConsecutiveRunDeterminant

private theorem odd_difference_ne_zero_of_lt {A B : ℤ} (hA : Odd A)
    {p q : ℕ} (hpq : p < q) : A*2^p-B*2^q ≠ 0 := by
  intro hz
  have hpw : (2:ℤ)^q=2^p*2^(q-p) := by
    rw [←pow_add]
    congr 1
    omega
  have hf : (A-B*2^(q-p))*2^p=0 := by
    calc
      _ = A*2^p-B*2^q := by rw [hpw]; ring
      _ = 0 := hz
  have heq : A=B*2^(q-p) := by
    rcases mul_eq_zero.mp hf with h|h
    · exact sub_eq_zero.mp h
    · exact False.elim ((pow_ne_zero p (by decide : (2:ℤ)≠0)) h)
  have he : Even (B*2^(q-p)) :=
    ((even_two : Even (2:ℤ)).pow_of_ne_zero (by omega)).mul_left B
  rw [← heq] at he
  rcases hA with ⟨k,hk⟩
  rcases he with ⟨j,hj⟩
  omega

theorem odd_pow_two_difference_ne_zero {A B : ℤ} (hA : Odd A) (hB : Odd B)
    {p q : ℕ} (hpq : p≠q) : A*2^p-B*2^q≠0 := by
  rcases lt_or_gt_of_ne hpq with h|h
  · exact odd_difference_ne_zero_of_lt hA h
  · intro hz
    exact odd_difference_ne_zero_of_lt hB h
      (sub_eq_zero.mpr (sub_eq_zero.mp hz).symm)

theorem positive_divisor_le_abs {d z : ℤ} (hd : 0<d) (hz : z≠0)
    (hdiv : d∣z) : d≤|z| := by
  have hn := Int.natAbs_le_of_dvd_ne_zero hdiv hz
  have hc : (d.natAbs:ℤ)≤(z.natAbs:ℤ) := by exact_mod_cast hn
  simpa only [Int.natCast_natAbs,abs_of_pos hd] using hc

theorem odd_pow_two_difference_lower {A B : ℤ} (hA : Odd A) (hB : Odd B)
    {p q : ℕ} (hpq : p≠q) : 2^min p q≤|A*2^p-B*2^q| := by
  apply positive_divisor_le_abs (by positivity)
    (odd_pow_two_difference_ne_zero hA hB hpq)
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (Nat.min_le_left p q)) A
  · exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (Nat.min_le_right p q)) B

private theorem power_balance (b : ℤ) (p q : ℕ) :
    b^p*b^(q-p)=b^q*b^(p-q) := by
  rw [←pow_add,←pow_add]
  congr 1
  omega

theorem two_adic_identity {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1) :
    a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1) =
      (a1*a1*3^(M1-M0))*2^L0-(a0*a2*3^(M0-M1))*2^L1 := by
  have hb := power_balance 3 M0 M1
  linear_combination -a1*3^(M1-M0)*h0+a0*3^(M0-M1)*h1-a0*a1*hb

theorem two_adic_lower {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha0 : Odd a0) (ha1 : Odd a1) (ha2 : Odd a2) (hL : L0≠L1) :
    2^min L0 L1≤|a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1)| := by
  rw [two_adic_identity h0 h1]
  exact odd_pow_two_difference_lower
    ((ha1.mul ha1).mul ((by decide : Odd (3:ℤ)).pow))
    ((ha0.mul ha2).mul ((by decide : Odd (3:ℤ)).pow)) hL

theorem three_adic_identity {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1) :
    a1*c1*2^(L0-L1)-a2*c0*2^(L1-L0) =
      (a0*a2*2^(L1-L0))*3^M0-(a1*a1*2^(L0-L1))*3^M1 := by
  have hb := power_balance 2 L0 L1
  linear_combination a2*2^(L1-L0)*h0-a1*2^(L0-L1)*h1-a1*a2*hb

theorem three_adic_lower {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha1 : Odd a1) (ha2 : Odd a2) (hc0 : Odd c0) (hc1 : Odd c1)
    (hL : L0≠L1) :
    3^min M0 M1≤|a1*c1*2^(L0-L1)-a2*c0*2^(L1-L0)| := by
  have hn : a1*c1*2^(L0-L1)-a2*c0*2^(L1-L0)≠0 :=
    odd_pow_two_difference_ne_zero (ha1.mul hc1) (ha2.mul hc0) (by omega)
  apply positive_divisor_le_abs (by positivity) hn
  rw [three_adic_identity h0 h1]
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (pow_dvd_pow (3:ℤ) (Nat.min_le_left M0 M1)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow (3:ℤ) (Nat.min_le_right M0 M1)) _

theorem abs_sub_lt_max {X Y : ℤ} (hX : 0<X) (hY : 0<Y) :
    |X-Y| < max X Y := by
  rcases le_total X Y with h|h
  · rw [max_eq_right h,abs_of_nonpos (by omega)]
    omega
  · rw [max_eq_left h,abs_of_nonneg (by omega)]
    omega

theorem two_adic_size {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha0 : Odd a0) (ha1 : Odd a1) (ha2 : Odd a2) (hL : L0≠L1)
    (pa0 : 0<a0) (pa1 : 0<a1) (pc0 : 0<c0) (pc1 : 0<c1) :
    2^min L0 L1 < max (a1*c0*3^(M1-M0)) (a0*c1*3^(M0-M1)) := by
  exact lt_of_le_of_lt (two_adic_lower h0 h1 ha0 ha1 ha2 hL)
    (abs_sub_lt_max (by positivity) (by positivity))

theorem three_adic_size {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha1 : Odd a1) (ha2 : Odd a2) (hc0 : Odd c0) (hc1 : Odd c1)
    (hL : L0≠L1) (pa1 : 0<a1) (pa2 : 0<a2) (pc0 : 0<c0) (pc1 : 0<c1) :
    3^min M0 M1 < max (a1*c1*2^(L0-L1)) (a2*c0*2^(L1-L0)) := by
  exact lt_of_le_of_lt (three_adic_lower h0 h1 ha1 ha2 hc0 hc1 hL)
    (abs_sub_lt_max (by positivity) (by positivity))

/-- The equal-binary-exponent exception is realized by an actual integer
path195→55→47; it cannot be deleted as a harmless boundary. -/
theorem zero_branch_control :
    (7:ℤ)*2^6=49*3^2+7 ∧ (3:ℤ)*2^6=7*3^3+3 ∧
      (7:ℤ)*7*3^(3-2)-49*3*3^(2-3)=0 := by norm_num

private theorem power_vs_product_log {b a : ℤ} (hb : 0<b) (ha : 0<a)
    {p q r : ℕ} (h : b^p<a*2^q*3^r) :
    (p:ℝ)*Real.logb 2 (b:ℝ) <
      Real.logb 2 (a:ℝ)+(q:ℝ)+(r:ℝ)*Real.logb 2 3 := by
  have hap : 0<(a:ℝ) := by exact_mod_cast ha
  have hbp : 0<(b:ℝ) := by exact_mod_cast hb
  have hx : (b:ℝ)^p<(a:ℝ)*2^q*3^r := by exact_mod_cast h
  have hl := Real.logb_lt_logb (by norm_num : 1<(2:ℝ)) (by positivity) hx
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (ne_of_gt hap) (by positivity)] at hl
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : 1<(2:ℝ)),mul_one]
    using hl

theorem two_adic_log {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 S0 S1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha0 : Odd a0) (ha1 : Odd a1) (ha2 : Odd a2) (hL : L0≠L1)
    (pa0 : 0<a0) (pa1 : 0<a1) (pc0 : 0<c0) (pc1 : 0<c1)
    (hc0 : c0≤2^S0) (hc1 : c1≤2^S1) :
    (min L0 L1:ℝ) < max
      (Real.logb 2 (a1:ℝ)+(S0:ℝ)+(M1-M0:ℕ)*Real.logb 2 3)
      (Real.logb 2 (a0:ℝ)+(S1:ℝ)+(M0-M1:ℕ)*Real.logb 2 3) := by
  have hz := two_adic_size h0 h1 ha0 ha1 ha2 hL pa0 pa1 pc0 pc1
  rcases lt_max_iff.mp hz with h|h
  · have hle : a1*c0*3^(M1-M0)≤a1*2^S0*3^(M1-M0) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 (le_of_lt pa1))
        (by positivity)
    have hl := power_vs_product_log (by norm_num : (0:ℤ)<2) pa1 (lt_of_lt_of_le h hle)
    apply lt_max_iff.mpr
    exact Or.inl (by simpa using hl)
  · have hle : a0*c1*3^(M0-M1)≤a0*2^S1*3^(M0-M1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (le_of_lt pa0))
        (by positivity)
    have hl := power_vs_product_log (by norm_num : (0:ℤ)<2) pa0 (lt_of_lt_of_le h hle)
    apply lt_max_iff.mpr
    exact Or.inr (by simpa using hl)

theorem three_adic_log {a0 a1 a2 c0 c1 : ℤ} {M0 M1 L0 L1 S0 S1 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0)
    (h1 : a2*2^L1=a1*3^M1+c1)
    (ha1 : Odd a1) (ha2 : Odd a2) (hc0 : Odd c0) (hc1 : Odd c1)
    (hL : L0≠L1) (pa1 : 0<a1) (pa2 : 0<a2) (pc0 : 0<c0) (pc1 : 0<c1)
    (bc0 : c0≤2^S0) (bc1 : c1≤2^S1) :
    (min M0 M1:ℝ)*Real.logb 2 3 < max
      (Real.logb 2 (a1:ℝ)+(S1:ℝ)+(L0-L1:ℕ))
      (Real.logb 2 (a2:ℝ)+(S0:ℝ)+(L1-L0:ℕ)) := by
  have hz := three_adic_size h0 h1 ha1 ha2 hc0 hc1 hL pa1 pa2 pc0 pc1
  rcases lt_max_iff.mp hz with h|h
  · have hle : a1*c1*2^(L0-L1)≤a1*2^(S1+(L0-L1))*3^0 := by
      calc
        _ ≤ a1*2^S1*2^(L0-L1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bc1 (le_of_lt pa1))
            (by positivity)
        _ = _ := by rw [pow_add]; ring
    have hl := power_vs_product_log (by norm_num : (0:ℤ)<3) pa1 (lt_of_lt_of_le h hle)
    apply lt_max_iff.mpr
    exact Or.inl (by simpa [Nat.cast_add,add_assoc] using hl)
  · have hle : a2*c0*2^(L1-L0)≤a2*2^(S0+(L1-L0))*3^0 := by
      calc
        _ ≤ a2*2^S0*2^(L1-L0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bc0 (le_of_lt pa2))
            (by positivity)
        _ = _ := by rw [pow_add]; ring
    have hl := power_vs_product_log (by norm_num : (0:ℤ)<3) pa2 (lt_of_lt_of_le h hle)
    apply lt_max_iff.mpr
    exact Or.inr (by simpa [Nat.cast_add,add_assoc] using hl)

theorem theta_bounds :
    (3:ℝ)/2≤Real.logb 2 3 ∧ Real.logb 2 3≤317/200 := by
  have h0 : (2:ℝ)^3≤(3:ℝ)^2 := by norm_num
  have hn : (3:ℕ)^200≤2^317 := by decide +kernel
  have h1 : (3:ℝ)^200≤(2:ℝ)^317 := by exact_mod_cast hn
  have h2 := Real.logb_le_logb_of_le (by norm_num : 1<(2:ℝ)) (by positivity) h0
  have h3 := Real.logb_le_logb_of_le (by norm_num : 1<(2:ℝ)) (by positivity) h1
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : 1<(2:ℝ)),mul_one] at h2 h3
  norm_num at h2 h3
  constructor <;> linarith

/-- A quantitative consequence in one critical cofactor region. The `size`
premise is the real-log form of `two_adic_size`, not a Growth hypothesis.
All remaining premises are elementary actual-run normalization facts. This
is an abstract resource client; a canonical actual-run import is separate. -/
theorem critical_height
    (th t h1 h2 a0 a1 a2 u0 u1 u2 v0 v1 s0 s1 e0 e1 : ℝ)
    (thlo : 3/2 ≤ th) (thhi : th ≤ 317/200)
    (ht : 0≤t) (ht1 : t≤1/100000000)
    (h1p : 0<h1) (hu0p : 0≤u0) (hu1p : 0≤u1)
    (a0lo : 11/100≤a0) (a0hi : a0≤23/200)
    (a1lo : 11/25≤a1) (a1hi : a1≤89/200) (a2hi : a2≤23/200)
    (hu0 : u0=1-a0-t) (hu1 : u1=(1-a1)*h1-t)
    (hu2 : u2=(1-a2)*h2-t)
    (v0lo : 0≤v0) (v0hi : v0≤1/1000000)
    (v1lo : 0≤v1) (v1hi : v1≤1/1000000)
    (e0lo : 0≤e0) (e0hi : e0≤1/100000000)
    (e1lo : 0≤e1) (e1hi : e1≤1/100000000)
    (hs0 : s0=1+(th-1)*u0-h1+th*v0+e0)
    (hs1 : s1=h1+(th-1)*u1-h2+th*v1+e1)
    (peak0 : h1≤1+(th-1)*u0) (peak1 : h2≤h1+(th-1)*u1)
    (size : ∀ (_ : u1+v1≤u0+v0) (_ : u1+s0≠u2+s1),
      min (u1+s0) (u2+s1) <
        max (a1*h1+s0) (a0+s1+th*((u0+v0)-(u1+v1)))) :
    h2<677/500 := by
  by_contra hf
  have h2lo : 677/500≤h2 := le_of_not_gt hf
  have h2p : 0<h2 := by linarith
  have hthp : 0≤th := by linarith
  have hu0hi : u0≤89/100 := by linarith
  have hu0lo : 177/200-t≤u0 := by linarith
  have hdu0 : (th-1)*u0≤(117/200)*(89/100) := by
    calc
      _ ≤ (117/200)*u0 := mul_le_mul_of_nonneg_right (by linarith) hu0p
      _ ≤ _ := mul_le_mul_of_nonneg_left hu0hi (by norm_num)
  have hh1 : h1≤30413/20000 := by linarith
  have hu1hi : u1≤(14/25)*h1 := by
    have hm := mul_nonneg (sub_nonneg.mpr a1lo) (le_of_lt h1p)
    nlinarith [hu1]
  have hdu1 : (th-1)*u1≤(117/200)*u1 :=
    mul_le_mul_of_nonneg_right (by linarith) hu1p
  have hh2 : h2≤(3319/2500)*h1 := by linarith
  have hh1lo : 1≤h1 := by linarith
  have hu1c : u1≤(14/25)*(30413/20000) := by linarith
  have hm : u1+v1≤u0+v0 := by linarith
  have ha2h2 : a2*h2≤(23/200)*(3319/2500)*h1 := by
    calc
      _ ≤ (23/200)*h2 := mul_le_mul_of_nonneg_right a2hi (le_of_lt h2p)
      _ ≤ _ := by linarith
  have hthm : -(1/2)*(14/25)*h1≤(th-2)*u1 := by
    calc
      _ ≤ -(1/2)*u1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu1p
  have htv0 : th*v0≤(317/200)*(1/1000000) := by
    calc
      _ ≤ (317/200)*v0 := mul_le_mul_of_nonneg_right thhi v0lo
      _ ≤ _ := by linarith
  have htv1 : 0≤th*v1 := mul_nonneg hthp v1lo
  have hdL : u2+s1-(u1+s0)=
      -a2*h2+2*h1+(th-2)*u1-1-(th-1)*u0-t+th*v1-th*v0+e1-e0 := by
    rw [hs0,hs1,hu2]
    ring
  have hl : u1+s0<u2+s1 := by linarith
  have ha1h : a1*h1≤(89/200)*h1 :=
    mul_le_mul_of_nonneg_right a1hi (le_of_lt h1p)
  have hr0 : a1*h1+s0<u1+s0 := by nlinarith [hu1]
  have ha1c : 2*a1*h1≤(89/100)*(30413/20000) := by linarith
  have hdR : u1+s0-(a0+s1+th*((u0+v0)-(u1+v1)))=
      h2-2*a1*h1-t+e0-e1 := by
    rw [hs0,hs1,hu0,hu1]
    ring
  have hr1 : a0+s1+th*((u0+v0)-(u1+v1))<u1+s0 := by linarith
  have hmz := size hm (ne_of_lt hl)
  rw [min_eq_left (le_of_lt hl)] at hmz
  have hmz' := max_lt hr0 hr1
  linarith

#print axioms two_adic_size
#print axioms three_adic_size
#print axioms two_adic_log
#print axioms three_adic_log
#print axioms theta_bounds
#print axioms zero_branch_control
#print axioms critical_height
end CollatzConjecture.ConsecutiveRunDeterminant
