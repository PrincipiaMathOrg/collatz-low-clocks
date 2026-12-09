import Mathlib

/-!
Prime-cell divisibility for the explicit Padé coefficient products in
rStation Collatz 277.  This supplies the algebraic common-prime step;
it asserts no prime-distribution, entropy, cover, or Collatz growth bound.
-/

namespace CollatzConjecture.PadePrimeCells

open Finset

/-- A carry in the lowest base-prime digit forces binomial divisibility. -/
theorem dvd_choose_of_mod_lt {ell n k : ℕ} (hp : ell.Prime)
    (h : n % ell < k % ell) : ell ∣ n.choose k := by
  let : Fact ell.Prime := ⟨hp⟩
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := ell) (n := n) (k := k)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hm
  exact Nat.modEq_zero_iff_dvd.mp hm

/-- A binomial prime unit has no carry at the first digit, in quotient form.
Only this necessary condition is used; it is not a converse. -/
theorem div_eq_of_not_dvd_choose {ell n k : ℕ} (hp : ell.Prime)
    (hk : k ≤ n) (hunit : ¬ ell ∣ n.choose k) :
    n / ell = k / ell + (n-k) / ell := by
  have hr : k % ell ≤ n % ell := by
    by_contra h
    exact hunit (dvd_choose_of_mod_lt hp (by omega))
  have he : k / ell + (n-k) / ell ≤ (k+(n-k)) / ell :=
    Nat.div_add_div_le_add_div
  have hs : k + (n-k) = n := by omega
  rw [hs] at he
  by_contra hne
  have hh : k / ell + (n-k) / ell + 1 ≤ n / ell := by omega
  have hm := Nat.mul_le_mul_left ell hh
  have hn := Nat.div_add_mod n ell
  have hk' := Nat.div_add_mod k ell
  have hc := Nat.div_add_mod (n-k) ell
  have hsmall := Nat.mod_lt (n-k) hp.pos
  nlinarith

/-- The +1 is important: the two remainders plus one are still below 2ell. -/
theorem add_one_div_le (a b : ℕ) {ell : ℕ} (hell : 0 < ell) :
    (a+b+1) / ell ≤ a / ell + b / ell + 1 := by
  have ha := Nat.mod_lt a hell
  have hb := Nat.mod_lt b hell
  have ea := Nat.div_add_mod a ell
  have eb := Nat.div_add_mod b ell
  have ec := Nat.div_add_mod (a+b+1) ell
  by_contra h
  have hh : a / ell + b / ell + 2 ≤ (a+b+1) / ell := by omega
  have hm := Nat.mul_le_mul_left ell hh
  have hsum : a % ell + b % ell + 1 < 2*ell := by omega
  have hrem := Nat.zero_le ((a+b+1) % ell)
  nlinarith only [hm, ea, eb, ec, hsum, hrem]

/-- The numerator coefficient product, written without natural subtraction
in the ambient Padé parameter N=p+c+1. -/
theorem numerator_coefficient_dvd {ell p q c j : ℕ} (hp : ell.Prime)
    (hj : j ≤ p)
    (hcell : p/ell + q/ell + c/ell + 2 ≤ (p+q+c+1)/ell) :
    ell ∣ (p+q-j).choose q * (p+q+c+1).choose j := by
  by_contra h
  have hu : ¬ ell ∣ (p+q+c+1).choose j := fun hh =>
    h (dvd_mul_of_dvd_right hh _)
  have hv : ¬ ell ∣ (p+q-j).choose q := fun hh =>
    h (dvd_mul_of_dvd_left hh _)
  have d₁ := div_eq_of_not_dvd_choose hp (show j ≤ p+q+c+1 by omega) hu
  have d₂ := div_eq_of_not_dvd_choose hp (show q ≤ p+q-j by omega) hv
  have e₁ : p+q+c+1-j = (p+q-j)+c+1 := by omega
  have e₂ : p+q-j-q = p-j := by omega
  rw [e₂] at d₂
  have upper := add_one_div_le (p+q-j) c hp.pos
  rw [← e₁] at upper
  have lower : j / ell + (p-j) / ell ≤ (j+(p-j)) / ell :=
    Nat.div_add_div_le_add_div
  have es : j+(p-j) = p := by omega
  rw [es] at lower
  omega

/-- The denominator coefficient product under the same cell guard. -/
theorem denominator_coefficient_dvd {ell p q c j : ℕ} (hp : ell.Prime)
    (hj : j ≤ q)
    (hcell : p/ell + q/ell + c/ell + 2 ≤ (p+q+c+1)/ell) :
    ell ∣ (p+q-j).choose p * (c+j).choose j := by
  by_contra h
  have hu : ¬ ell ∣ (p+q-j).choose p := fun hh =>
    h (dvd_mul_of_dvd_left hh _)
  have hv : ¬ ell ∣ (c+j).choose j := fun hh =>
    h (dvd_mul_of_dvd_right hh _)
  have d₁ := div_eq_of_not_dvd_choose hp (show p ≤ p+q-j by omega) hu
  have d₂ := div_eq_of_not_dvd_choose hp (show j ≤ c+j by omega) hv
  have e₁ : p+q-j-p = q-j := by omega
  have e₂ : c+j-j = c := by omega
  rw [e₁] at d₁
  rw [e₂] at d₂
  have upper := add_one_div_le (p+q-j) (c+j) hp.pos
  have es : (p+q-j)+(c+j)+1 = p+q+c+1 := by omega
  rw [es] at upper
  have lower : j / ell + (q-j) / ell ≤ (j+(q-j)) / ell :=
    Nat.div_add_div_le_add_div
  have et : j+(q-j) = q := by omega
  rw [et] at lower
  omega

/-- Primality cannot be discarded: the floor guard holds at modulus four,
but the constant numerator coefficient equals six. -/
example : 2/4 + 2/4 + 3/4 + 2 ≤ (2+2+3+1)/4 ∧
    ¬ 4 ∣ (2+2-0).choose 2 * (2+2+3+1).choose 0 := by decide

/-- One unit of floor defect is insufficient, even for the prime two. -/
example : 0/2 + 1/2 + 1/2 + 1 ≤ (0+1+1+1)/2 ∧
    ¬ 2 ∣ (0+1-0).choose 1 * (0+1+1+1).choose 0 := by decide

#print axioms dvd_choose_of_mod_lt
#print axioms div_eq_of_not_dvd_choose
#print axioms add_one_div_le
#print axioms numerator_coefficient_dvd
#print axioms denominator_coefficient_dvd

end CollatzConjecture.PadePrimeCells



/-!
Homogeneous binomial entropy and tangent bounds for the explicit Padé
coefficient templates in Collatz paper277.  The binomial-term proof method
is also present in HighOddOccupation.binomial_le_exp_entropy; this file
supplies the unrestricted two-variable tangent interface, zero faces and
the actual coefficient templates needed by the growth-certificate proof.
No Collatz, prime-distribution or certificate hypothesis is used.
-/

namespace CollatzConjecture.PadeEntropy

open Finset

noncomputable def entropy (a b : ℝ) : ℝ :=
  (a+b)*Real.log (a+b) - a*Real.log a - b*Real.log b

noncomputable def tilt (a b x y : ℝ) : ℝ :=
  (a+b)*Real.log (x+y) - a*Real.log x - b*Real.log y

@[simp] theorem entropy_zero_left (b : ℝ) : entropy 0 b = 0 := by
  simp [entropy]

@[simp] theorem entropy_zero_right (a : ℝ) : entropy a 0 = 0 := by
  simp [entropy]

theorem tilt_nonneg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 < y) : 0 ≤ tilt a b x y := by
  have h₁ := Real.log_le_log hx (show x ≤ x+y by linarith)
  have h₂ := Real.log_le_log hy (show y ≤ x+y by linarith)
  have h₃ := mul_nonneg ha (sub_nonneg.mpr h₁)
  have h₄ := mul_nonneg hb (sub_nonneg.mpr h₂)
  unfold tilt
  nlinarith only [h₃, h₄]

/-- Every positive tilt gives a global entropy upper plane, including both
zero-count faces.  The proof is the elementary weighted log inequality. -/
theorem entropy_le_tilt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 < y) : entropy a b ≤ tilt a b x y := by
  by_cases ha0 : a = 0
  · simpa [ha0] using tilt_nonneg ha hb hx hy
  by_cases hb0 : b = 0
  · simpa [hb0] using tilt_nonneg ha hb hx hy
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let u := (a+b)*x/(a*(x+y))
  let v := (a+b)*y/(b*(x+y))
  have hup : 0 < u := by dsimp [u]; positivity
  have hvp : 0 < v := by dsimp [v]; positivity
  have hu := Real.log_le_sub_one_of_pos hup
  have hv := Real.log_le_sub_one_of_pos hvp
  have hcancel : a*(u-1)+b*(v-1) = 0 := by
    dsimp [u, v]
    field_simp
    ring
  have lu : Real.log u = Real.log (a+b)+Real.log x -
      (Real.log a+Real.log (x+y)) := by
    dsimp [u]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have lv : Real.log v = Real.log (a+b)+Real.log y -
      (Real.log b+Real.log (x+y)) := by
    dsimp [v]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hid : entropy a b - tilt a b x y = a*Real.log u+b*Real.log v := by
    rw [lu, lv]
    unfold entropy tilt
    ring
  have h₁ := mul_le_mul_of_nonneg_left hu ha
  have h₂ := mul_le_mul_of_nonneg_left hv hb
  linarith

theorem tilt_mono {a b A B x y : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (hx : 0 < x) (hy : 0 < y) : tilt a b x y ≤ tilt A B x y := by
  have h₁ := Real.log_le_log hx (show x ≤ x+y by linarith)
  have h₂ := Real.log_le_log hy (show y ≤ x+y by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h₁)
  have h₄ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₂)
  unfold tilt
  nlinarith only [h₃, h₄]

/-- Nonnegative count bounds may be substituted in either coordinate. -/
theorem entropy_mono {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) : entropy a b ≤ entropy A B := by
  by_cases hAz : A = 0
  · have haz : a = 0 := by linarith
    simp [hAz, haz]
  by_cases hBz : B = 0
  · have hbz : b = 0 := by linarith
    simp [hBz, hbz]
  have hAp : 0 < A := lt_of_le_of_ne (ha.trans hA) (Ne.symm hAz)
  have hBp : 0 < B := lt_of_le_of_ne (hb.trans hB) (Ne.symm hBz)
  exact (entropy_le_tilt ha hb hAp hBp).trans
    ((tilt_mono hA hB hAp hBp).trans_eq (by rfl))

/-- Exact degree-one homogeneity, including all zero faces. -/
theorem entropy_mul {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    entropy (s*a) (s*b) = s*entropy a b := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  by_cases hs0 : s = 0
  · simp [hs0]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  unfold entropy
  rw [← mul_add, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

/-- The unrestricted exponential tilt bound from one binomial term. -/
theorem binomial_log_le_tilt (a b : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log ((a+b).choose a : ℝ) ≤ tilt a b x y := by
  have hc : 0 < ((a+b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ a+b by omega)
  have ht : ((a+b).choose a : ℝ)*x^a*y^b ≤ (x+y)^(a+b) := by
    rw [add_pow]
    have h := single_le_sum (s := range (a+b+1))
      (f := fun j => x^j*y^(a+b-j)*((a+b).choose j : ℝ))
      (fun j hj => by positivity) (mem_range.mpr (show a < a+b+1 by omega))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hl := Real.log_le_log (show 0 < ((a+b).choose a : ℝ)*x^a*y^b by positivity) ht
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  unfold tilt
  linarith

/-- Sharp homogeneous entropy majorant at every finite count, zero included. -/
theorem binomial_le_exp_entropy (a b : ℕ) :
    ((a+b).choose a : ℝ) ≤ Real.exp (entropy a b) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have hap : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbp : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hc : 0 < ((a+b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ a+b by omega)
  exact (Real.log_le_iff_le_exp hc).mp (binomial_log_le_tilt a b hap hbp)

/-- Direct normalized-coefficient client; all scaling and floor errors can
be discharged as inequalities on the two actual integer counts. -/
theorem binomial_le_exp_of_bounds (a b : ℕ) {s x y : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : (a : ℝ) ≤ s*x) (hb : (b : ℝ) ≤ s*y) :
    ((a+b).choose a : ℝ) ≤ Real.exp (s*entropy x y) := by
  apply (binomial_le_exp_entropy a b).trans
  apply Real.exp_le_exp.mpr
  exact (entropy_mono (Nat.cast_nonneg a) (Nat.cast_nonneg b) ha hb).trans_eq
    (entropy_mul hx hy hs)

/-- Pair of actual binomial factors, including the argument power used in
the Padé numerator and denominator coefficient bounds. -/
theorem binomial_pair_mul_pow_le (a b c d j : ℕ) {r : ℝ} (hr : 0 < r) :
    ((a+b).choose a : ℝ)*((c+d).choose c : ℝ)*r^j ≤
      Real.exp (entropy a b + entropy c d + (j : ℝ)*Real.log r) := by
  have h := mul_le_mul (binomial_le_exp_entropy a b) (binomial_le_exp_entropy c d)
    (Nat.cast_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (entropy a b)*Real.exp (entropy c d)*r^j :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hr.le j)
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr]

/-- Original numerator: the exact two count pairs from source277 §1. -/
theorem numerator_term_le_exp {N p q j : ℕ} (hp : p < N) (hj : j ≤ p)
    {r : ℝ} (hr : 0 < r) :
    ((p+q-j).choose q : ℝ)*((N+q).choose j : ℝ)*r^j ≤
      Real.exp (entropy q (p-j : ℕ) + entropy j (N+q-j : ℕ) +
        (j : ℝ)*Real.log r) := by
  have e₁ : q+(p-j) = p+q-j := by omega
  have e₂ : j+(N+q-j) = N+q := by omega
  simpa only [e₁, e₂] using binomial_pair_mul_pow_le q (p-j) j (N+q-j) j hr

/-- Shifted numerator: the exact two count pairs, including zero faces. -/
theorem shifted_numerator_term_le_exp {N p q j : ℕ} (hp : p < N) (hj : j ≤ p)
    {r : ℝ} (hr : 0 < r) :
    ((N+q).choose j : ℝ)*((N-1-j).choose (p-j) : ℝ)*r^j ≤
      Real.exp (entropy (p-j : ℕ) (N-p-1 : ℕ) + entropy j (N+q-j : ℕ) +
        (j : ℝ)*Real.log r) := by
  have e₁ : (p-j)+(N-p-1) = N-1-j := by omega
  have e₂ : j+(N+q-j) = N+q := by omega
  simpa [e₁, e₂, mul_comm, mul_left_comm, mul_assoc] using
    binomial_pair_mul_pow_le (p-j) (N-p-1) j (N+q-j) j hr

/-- Denominator: the exact two count pairs. -/
theorem denominator_term_le_exp {N p q j : ℕ} (hj : j ≤ q)
    {r : ℝ} (hr : 0 < r) :
    ((p+q-j).choose p : ℝ)*((N-p-1+j).choose j : ℝ)*r^j ≤
      Real.exp (entropy p (q-j : ℕ) + entropy j (N-p-1 : ℕ) +
        (j : ℝ)*Real.log r) := by
  have e₁ : p+(q-j) = p+q-j := by omega
  have e₂ : j+(N-p-1) = N-p-1+j := by omega
  simpa only [e₁, e₂] using binomial_pair_mul_pow_le p (q-j) j (N-p-1) j hr

/-- A line on a closed interval is bounded by the larger endpoint value. -/
theorem linear_le_max_endpoints {s x lo hi : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    s*x ≤ max (s*lo) (s*hi) := by
  by_cases hs : 0 ≤ s
  · exact (mul_le_mul_of_nonneg_left hxhi hs).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hxlo (le_of_lt (lt_of_not_ge hs))).trans
      (le_max_left _ _)

/-- A complete one-variable tangent certificate for two affine entropy
pairs plus a linear argument term.  All three source277 objective families
are instances, and endpoints with zero counts are included. -/
theorem two_entropy_tangent_bound
    {a b c d u v w z slope x t lo hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : 0 ≤ a+u*(x-t)) (hb' : 0 ≤ b+v*(x-t))
    (hc' : 0 ≤ c+w*(x-t)) (hd' : 0 ≤ d+z*(x-t))
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    let S := (u+v)*Real.log (a+b)-u*Real.log a-v*Real.log b +
      (w+z)*Real.log (c+d)-w*Real.log c-z*Real.log d+slope
    entropy (a+u*(x-t)) (b+v*(x-t)) +
        entropy (c+w*(x-t)) (d+z*(x-t)) + slope*x ≤
      entropy a b + entropy c d + slope*t +
        max (S*(lo-t)) (S*(hi-t)) := by
  dsimp only
  have h₁ := entropy_le_tilt ha' hb' ha hb
  have h₂ := entropy_le_tilt hc' hd' hc hd
  have hline := linear_le_max_endpoints
    (s := (u+v)*Real.log (a+b)-u*Real.log a-v*Real.log b +
      (w+z)*Real.log (c+d)-w*Real.log c-z*Real.log d+slope)
    (show lo-t ≤ x-t by linarith) (show x-t ≤ hi-t by linarith)
  unfold tilt at h₁ h₂
  unfold entropy at h₁ h₂ ⊢
  nlinarith only [h₁, h₂, hline]

/-- The polynomial logarithmic overhead decreases beyond its certified
minimum scale.  These hypotheses cover both source277 overhead families.
The proof uses log r <= r-1, not a derivative or an asymptotic estimate. -/
theorem log_polynomial_overhead_antitone {c s n₀ N : ℝ}
    (hc : 2 ≤ c) (hs : 0 ≤ s) (hn₀ : 4 ≤ n₀) (hN : n₀ ≤ N) :
    Real.log (c*N*(s*N+1)) / N ≤ Real.log (c*n₀*(s*n₀+1)) / n₀ := by
  have hn₀p : 0 < n₀ := by linarith
  have hNp : 0 < N := lt_of_lt_of_le hn₀p hN
  have hcp : 0 < c := by linarith
  let R := N/n₀
  have hR : 1 ≤ R := by dsimp [R]; exact (le_div_iff₀ hn₀p).mpr (by simpa using hN)
  have hRp : 0 < R := by linarith
  have heq : N = R*n₀ := by dsimp [R]; field_simp
  have hbase : 8 ≤ c*n₀*(s*n₀+1) := by
    calc
      8 = (2 : ℝ)*4 := by norm_num
      _ ≤ c*n₀ := mul_le_mul hc hn₀ (by norm_num) (by linarith)
      _ ≤ c*n₀*(s*n₀+1) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hlog8 : (2 : ℝ) ≤ Real.log 8 := by
    have hp := Real.log_pow (2 : ℝ) 3
    norm_num at hp
    linarith [Real.log_two_gt_d9]
  have hlogbase : 2 ≤ Real.log (c*n₀*(s*n₀+1)) :=
    hlog8.trans (Real.log_le_log (by norm_num) hbase)
  have hprod : c*N*(s*N+1) ≤ R^2*(c*n₀*(s*n₀+1)) := by
    have hnn : 0 ≤ c*n₀*R*(R-1) := by positivity
    have hid : R^2*(c*n₀*(s*n₀+1))-c*N*(s*N+1) = c*n₀*R*(R-1) := by
      rw [heq]
      ring
    linarith
  have hlog := Real.log_le_log (show 0 < c*N*(s*N+1) by positivity) hprod
  have hrw : Real.log (R^2*(c*n₀*(s*n₀+1))) =
      2*Real.log R+Real.log (c*n₀*(s*n₀+1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [hrw] at hlog
  have hrlog := Real.log_le_sub_one_of_pos hRp
  have hmul := mul_le_mul_of_nonneg_left hlogbase (show 0 ≤ R-1 by linarith)
  have hupper : Real.log (c*N*(s*N+1)) ≤ R*Real.log (c*n₀*(s*n₀+1)) := by
    nlinarith only [hlog, hrlog, hmul]
  apply (div_le_div_iff₀ hNp hn₀p).mpr
  calc
    _ ≤ (R*Real.log (c*n₀*(s*n₀+1)))*n₀ :=
      mul_le_mul_of_nonneg_right hupper hn₀p.le
    _ = _ := by rw [heq]; ring

/-- Simultaneously normalize both binomial factors and their argument power.
This is the interface used by the three explicit floor-parameter templates. -/
theorem pair_mul_pow_le_of_bounds (A B C D j : ℕ) {scale a b c d x r : ℝ}
    (hs : 0 ≤ scale) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : (A : ℝ) ≤ scale*a) (hB : (B : ℝ) ≤ scale*b)
    (hC : (C : ℝ) ≤ scale*c) (hD : (D : ℝ) ≤ scale*d)
    (hj : (j : ℝ) = scale*x) (hr : 0 < r) :
    ((A+B).choose A : ℝ)*((C+D).choose C : ℝ)*r^j ≤
      Real.exp (scale*(entropy a b+entropy c d+x*Real.log r)) := by
  apply (binomial_pair_mul_pow_le A B C D j hr).trans
  apply Real.exp_le_exp.mpr
  have h₁ := (entropy_mono (Nat.cast_nonneg A) (Nat.cast_nonneg B) hA hB).trans_eq
    (entropy_mul ha hb hs)
  have h₂ := (entropy_mono (Nat.cast_nonneg C) (Nat.cast_nonneg D) hC hD).trans_eq
    (entropy_mul hc hd hs)
  rw [hj]
  nlinarith only [h₁, h₂]

/-- Original numerator with the exact normalized pairs printed in277.
The floor equalities are replaced by their sufficient elementary bounds. -/
theorem numerator_normalized {N p q j : ℕ} {a b x r : ℝ}
    (hpN : p < N) (hj : j ≤ p) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hp : (p : ℝ) ≤ (N : ℝ)*a) (hq : (q : ℝ) ≤ (N : ℝ)*b)
    (hjx : (j : ℝ) = (N : ℝ)*x) (hx : 0 ≤ x) (hr : 0 < r) :
    ((p+q-j).choose q : ℝ)*((N+q).choose j : ℝ)*r^j ≤
      Real.exp ((N : ℝ)*(entropy b (a-x)+entropy x (1+b-x)+x*Real.log r)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjp : (j : ℝ) ≤ p := by exact_mod_cast hj
  have hxa : x ≤ a := by nlinarith only [hNp, hjp, hp, hjx]
  have h₁ : ((p-j : ℕ) : ℝ) ≤ (N : ℝ)*(a-x) := by
    rw [Nat.cast_sub hj, hjx]
    nlinarith only [hp]
  have hjN : j ≤ N+q := by omega
  have h₂ : ((N+q-j : ℕ) : ℝ) ≤ (N : ℝ)*(1+b-x) := by
    rw [Nat.cast_sub hjN, Nat.cast_add, hjx]
    nlinarith only [hq]
  have e₁ : q+(p-j) = p+q-j := by omega
  have e₂ : j+(N+q-j) = N+q := by omega
  simpa only [e₁, e₂] using pair_mul_pow_le_of_bounds q (p-j) j (N+q-j) j
    hNp.le hb (by linarith : 0 ≤ a-x) hx (by linarith : 0 ≤ 1+b-x)
    hq h₁ hjx.le h₂ hjx hr

/-- Shifted numerator. The extra floor lower bound is exactly what justifies
the source's N-p-1 <= (1-a)N substitution. -/
theorem shifted_numerator_normalized {N p q j : ℕ} {a b x r : ℝ}
    (hpN : p < N) (hj : j ≤ p) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hp : (p : ℝ) ≤ (N : ℝ)*a) (hpl : (N : ℝ)*a ≤ (p : ℝ)+1)
    (hq : (q : ℝ) ≤ (N : ℝ)*b)
    (hjx : (j : ℝ) = (N : ℝ)*x) (hx : 0 ≤ x) (hr : 0 < r) :
    ((N+q).choose j : ℝ)*((N-1-j).choose (p-j) : ℝ)*r^j ≤
      Real.exp ((N : ℝ)*(entropy (a-x) (1-a)+entropy x (1+b-x)+x*Real.log r)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjp : (j : ℝ) ≤ p := by exact_mod_cast hj
  have hxa : x ≤ a := by nlinarith only [hNp, hjp, hp, hjx]
  have h₁ : ((p-j : ℕ) : ℝ) ≤ (N : ℝ)*(a-x) := by
    rw [Nat.cast_sub hj, hjx]
    nlinarith only [hp]
  have h₂ : ((N-p-1 : ℕ) : ℝ) ≤ (N : ℝ)*(1-a) := by
    rw [Nat.cast_sub (show 1 ≤ N-p by omega), Nat.cast_sub (by omega)]
    norm_num only [Nat.cast_one]
    nlinarith only [hpl]
  have hjN : j ≤ N+q := by omega
  have h₃ : ((N+q-j : ℕ) : ℝ) ≤ (N : ℝ)*(1+b-x) := by
    rw [Nat.cast_sub hjN, Nat.cast_add, hjx]
    nlinarith only [hq]
  have e₁ : (p-j)+(N-p-1) = N-1-j := by omega
  have e₂ : j+(N+q-j) = N+q := by omega
  simpa [e₁, e₂, mul_comm, mul_left_comm, mul_assoc] using
    pair_mul_pow_le_of_bounds (p-j) (N-p-1) j (N+q-j) j
      hNp.le (by linarith : 0 ≤ a-x) (by linarith : 0 ≤ 1-a) hx
      (by linarith : 0 ≤ 1+b-x) h₁ h₂ hjx.le h₃ hjx hr

/-- Denominator with the normalized source pairs (a,b-x),(x,1-a). -/
theorem denominator_normalized {N p q j : ℕ} {a b x r : ℝ}
    (hpN : p < N) (hj : j ≤ q) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : (p : ℝ) ≤ (N : ℝ)*a) (hpl : (N : ℝ)*a ≤ (p : ℝ)+1)
    (hq : (q : ℝ) ≤ (N : ℝ)*b)
    (hjx : (j : ℝ) = (N : ℝ)*x) (hx : 0 ≤ x) (hr : 0 < r) :
    ((p+q-j).choose p : ℝ)*((N-p-1+j).choose j : ℝ)*r^j ≤
      Real.exp ((N : ℝ)*(entropy a (b-x)+entropy x (1-a)+x*Real.log r)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjq : (j : ℝ) ≤ q := by exact_mod_cast hj
  have hxb : x ≤ b := by nlinarith only [hNp, hjq, hq, hjx]
  have h₁ : ((q-j : ℕ) : ℝ) ≤ (N : ℝ)*(b-x) := by
    rw [Nat.cast_sub hj, hjx]
    nlinarith only [hq]
  have h₂ : ((N-p-1 : ℕ) : ℝ) ≤ (N : ℝ)*(1-a) := by
    rw [Nat.cast_sub (show 1 ≤ N-p by omega), Nat.cast_sub (by omega)]
    norm_num only [Nat.cast_one]
    nlinarith only [hpl]
  have e₁ : p+(q-j) = p+q-j := by omega
  have e₂ : j+(N-p-1) = N-p-1+j := by omega
  simpa only [e₁, e₂] using pair_mul_pow_le_of_bounds p (q-j) j (N-p-1) j
    hNp.le ha (by linarith : 0 ≤ b-x) hx (by linarith : 0 ≤ 1-a)
    hp h₁ hjx.le h₂ hjx hr

#print axioms entropy_le_tilt
#print axioms entropy_mono
#print axioms entropy_mul
#print axioms binomial_le_exp_entropy
#print axioms binomial_le_exp_of_bounds
#print axioms numerator_term_le_exp
#print axioms shifted_numerator_term_le_exp
#print axioms denominator_term_le_exp
#print axioms two_entropy_tangent_bound
#print axioms log_polynomial_overhead_antitone
#print axioms numerator_normalized
#print axioms shifted_numerator_normalized
#print axioms denominator_normalized

end CollatzConjecture.PadeEntropy
