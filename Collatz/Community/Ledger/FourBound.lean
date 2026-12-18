import Collatz.Community.Ledger.FourArithmetic
import Collatz.Community.Ledger.WideAll

/-!
# The four-interval estimate for direct rise contacts
See Principia note n-e1827ee198. The two exponent bounds use
only integer divisibility, finite determinants and real inequalities.
-/

/-!
# A change of polynomial basis for unequal row multiplicities

The coefficient matrix is block diagonal with one triangular block for
each row exponent. Its determinant depends only on the top coefficients.
-/

namespace CollatzConjecture.ShearUpper

open ShearRank Polynomial Finset

variable {L : ℕ} {K : Fin L → ℕ} {F : Type*} [CommRing F]

theorem block_det (A : ∀ ℓ : Fin L, Matrix (Fin (K ℓ)) (Fin (K ℓ)) F) :
    (Matrix.blockDiagonal' A).det = ∏ ℓ, (A ℓ).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' A).det_fintype]
  refine prod_congr rfl fun ℓ _ => ?_
  let e := (Equiv.sigmaSubtype (β := fun b => Fin (K b)) ℓ).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext d b
  exact Matrix.blockDiagonal'_apply_eq A ℓ d b

theorem det_factor (p : ℕ → F[X]) (hp : ∀ d, (p d).natDegree ≤ d)
    (x : Row K → F) (z : Fin L → Row K → F) :
    (Matrix.of fun r b : Row K => (p r.2.val).eval (x b) * z r.1 b).det =
      (∏ r : Row K, (p r.2.val).coeff r.2.val) *
        (Matrix.of fun r b : Row K => (x b)^r.2.val * z r.1 b).det := by
  let A : ∀ ℓ : Fin L, Matrix (Fin (K ℓ)) (Fin (K ℓ)) F :=
    fun _ => Matrix.of fun d b => (p d.val).coeff b.val
  have lower (ℓ : Fin L) : (A ℓ).IsLowerTriangular := by
    intro d b h
    exact coeff_eq_zero_of_natDegree_lt ((hp d.val).trans_lt (show d.val < b.val from h))
  have fact : (Matrix.of fun r b : Row K => (p r.2.val).eval (x b) * z r.1 b) =
      Matrix.blockDiagonal' A *
        (Matrix.of fun r b : Row K => (x b)^r.2.val * z r.1 b) := by
    ext ⟨ℓ,d⟩ b
    symm
    rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single ℓ]
    · simp only [Matrix.of_apply, Matrix.blockDiagonal'_apply_eq]
      rw [eval_eq_sum_range' ((hp d.val).trans_lt d.isLt), ← Fin.sum_univ_eq_sum_range,
        sum_mul]
      simp only [A, Matrix.of_apply, mul_assoc]
    · intro c _ hc
      exact sum_eq_zero fun k _ => by rw [Matrix.blockDiagonal'_apply_ne A d k hc.symm, zero_mul]
    · simp
  rw [fact, Matrix.det_mul, block_det, Fintype.prod_sigma]
  congr 1
  refine prod_congr rfl fun ℓ _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ (lower ℓ)]
  rfl

/-- Replace the binomial rows by arbitrary normalized polynomial rows.
The degree and coefficient conditions also apply to degree zero. -/
theorem change (q : ℕ → ℝ[X])
    (deg : ∀ d, (q d).natDegree ≤ d)
    (diag : ∀ d, (q d).coeff d = 1 / (d.factorial : ℝ))
    (x : Row K → ℕ) (z : Fin L → Row K → ℝ) :
    (Matrix.of fun r b : Row K => ((x b).choose r.2.val : ℝ) * z r.1 b).det =
      (Matrix.of fun r b : Row K => (q r.2.val).eval (x b : ℝ) * z r.1 b).det := by
  let p := ChebChange.binom ℝ
  have hp (d : ℕ) : (p d).natDegree ≤ d := (ChebChange.binom_spec ℝ d).1.le
  have he (d t : ℕ) : (p d).eval (t : ℝ) = (t.choose d : ℝ) :=
    (ChebChange.binom_spec ℝ d).2.2 t
  have hc (d : ℕ) : (p d).coeff d = (q d).coeff d := by
    rw [diag]
    simpa only [p, leadingCoeff, (ChebChange.binom_spec ℝ d).1] using
      (ChebChange.binom_spec ℝ d).2.1
  simp_rw [← he]
  rw [det_factor p hp, det_factor q deg]
  simp_rw [hc]

theorem weighted (q : ℕ → ℝ[X]) (W : ℕ → ℝ)
    (deg : ∀ d, (q d).natDegree ≤ d)
    (diag : ∀ d, (q d).coeff d = 1 / (d.factorial : ℝ))
    (x : Row K → ℕ) (z : Fin L → Row K → ℝ)
    (hw : ∀ d, 0 < W d)
    (heval : ∀ r b : Row K, |(q r.2.val).eval (x b : ℝ)| ≤ W r.2.val)
    {G : ℝ} (hg : ∀ σ : Equiv.Perm (Row K), |∏ r : Row K, z r.1 (σ r)| ≤ G) :
    |(Matrix.of fun r b : Row K => ((x b).choose r.2.val : ℝ) * z r.1 b).det| ≤
      ((Fintype.card (Row K)).factorial : ℝ) * ((∏ r : Row K, W r.2.val) * G) := by
  rw [change q deg diag]
  apply ChebBound.det_abs_le
  intro σ
  simp only [Matrix.of_apply]
  rw [prod_mul_distrib, abs_mul]
  refine mul_le_mul ?_ (hg σ) (abs_nonneg _) (prod_nonneg fun _ _ => (hw _).le)
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => heval r (σ r)

end CollatzConjecture.ShearUpper

/-!
# Common powers of the cleared determinant with unequal row sizes

Column exponents are permuted, so the total power used to clear the
denominator remains fixed. Minima of the first and second exponents
and a maximum of the second give a common divisor of all terms.
-/

namespace CollatzConjecture.ShearUpper

open ShearRank Finset

variable {L S n e : ℕ} {K : Fin L → ℕ} {R : Fin S → ℕ} {A B : ℤ}

def I (a : Fin S → ℕ) (f : Row K → Col R) (σ : Equiv.Perm (Row K)) : ℕ :=
  ∑ r, r.1.val * i a (f (σ r))

def J (f : Row K → Col R) (σ : Equiv.Perm (Row K)) : ℕ :=
  ∑ r, r.1.val * j (f (σ r))

def D (f : Row K → Col R) : ℕ :=
  ∑ b, j (f b) * (L-1)

theorem complement (f : Row K → Col R) (σ : Equiv.Perm (Row K)) :
    (∑ r, (j (f (σ r)) * (L-1) - j (f (σ r)) * r.1.val)) + J f σ = D f := by
  rw [J, ← sum_add_distrib]
  calc
    _ = ∑ r, j (f (σ r)) * (L-1) := by
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.mul_comm r.1.val, Nat.sub_add_cancel (Nat.mul_le_mul_left _ (by omega))]
    _ = D f := Equiv.sum_comp σ (fun b => j (f b) * (L-1))

theorem bounded (f : Row K → Col R) (σ : Equiv.Perm (Row K)) :
    J f σ ≤ D f := by
  rw [← complement f σ]
  exact Nat.le_add_left _ _

theorem extremes (a : Fin S → ℕ) (f : Row K → Col R) :
    ∃ σi σl σu : Equiv.Perm (Row K), ∀ σ,
      I a f σi ≤ I a f σ ∧ J f σl ≤ J f σ ∧ J f σ ≤ J f σu := by
  obtain ⟨σi, _, hi⟩ := exists_min_image univ (I a f) univ_nonempty
  obtain ⟨σl, _, hl⟩ := exists_min_image univ (J f) univ_nonempty
  obtain ⟨σu, _, hu⟩ := exists_max_image univ (J f) univ_nonempty
  exact ⟨σi, σl, σu, fun σ => ⟨hi σ (mem_univ _), hl σ (mem_univ _), hu σ (mem_univ _)⟩⟩

/-- Powers carried by each entry in an exponent block, over either ℤ or ℝ. -/
def powers {F : Type*} [CommMonoid F] (u A B : F)
    (a : Fin S → ℕ) (f : Row K → Col R) (ℓ : Fin L) (b : Row K) : F :=
  (u ^ i a (f b) * A ^ j (f b)) ^ ℓ.val * B ^ (j (f b) * (L-1) - j (f b) * ℓ.val)

theorem powers_prod {F : Type*} [CommMonoid F] (u A B : F)
    (a : Fin S → ℕ) (f : Row K → Col R) (σ : Equiv.Perm (Row K)) :
    (∏ r, powers u A B a f r.1 (σ r)) = u^I a f σ * A^J f σ * B^(D f - J f σ) := by
  unfold powers
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← complement f σ, Nat.add_sub_cancel]
  congr 1
  rw [I, J, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (i a (f (σ r))), Nat.mul_comm (j (f (σ r)))]

theorem divides (n : ℕ) (A B : ℤ) (a : Fin S → ℕ) (f : Row K → Col R)
    {i₀ j₀ j₁ : ℕ}
    (h : ∀ σ, i₀ ≤ I a f σ ∧ j₀ ≤ J f σ ∧ J f σ ≤ j₁) :
    (-2 : ℤ)^i₀ * A^j₀ * B^(D f-j₁) ∣ (clearedMatrix n A B a f).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  simp only [Matrix.transpose_apply, clearedMatrix, Matrix.of_apply, mul_assoc]
  rw [← mul_assoc, prod_mul_distrib]
  apply dvd_mul_of_dvd_right
  change _ ∣ ∏ r, powers (-2 : ℤ) A B a f r.1 (σ r)
  rw [powers_prod]
  obtain ⟨hi, h₀, h₁⟩ := h σ
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hi) (pow_dvd_pow _ h₀))
    (pow_dvd_pow _ (Nat.sub_le_sub_left h₁ _))

/-- Divide by the common powers inside the integers. No power of three
is lost when the bases A and B are units at three. -/
theorem normalize (a : Fin S → ℕ) (f : Row K → Col R)
    {i₀ j₀ j₁ : ℕ}
    (h : ∀ σ, i₀ ≤ I a f σ ∧ j₀ ≤ J f σ ∧ J f σ ≤ j₁)
    (ha : ¬ (3 : ℤ) ∣ A) (hb : ¬ (3 : ℤ) ∣ B)
    (hne : (clearedMatrix n A B a f).det ≠ 0)
    (h3 : (3 : ℤ)^e ∣ (clearedMatrix n A B a f).det) :
    ∃ Z : ℤ, Z ≠ 0 ∧ (3 : ℤ)^e ∣ Z ∧ (clearedMatrix n A B a f).det =
      (-2 : ℤ)^i₀ * A^j₀ * B^(D f-j₁) * Z := by
  obtain ⟨Z, hz⟩ := divides n A B a f h
  refine ⟨Z, ?_, ?_, hz⟩
  · intro hzero
    exact hne (by rw [hz, hzero, mul_zero])
  · have h2 : IsCoprime (3 : ℤ) (-2) := Int.prime_three.coprime_iff_not_dvd.mpr (by decide)
    have cop : IsCoprime ((3 : ℤ)^e) ((-2)^i₀ * A^j₀ * B^(D f-j₁)) :=
      (h2.pow.mul_right (Int.prime_three.coprime_iff_not_dvd.mpr ha).pow).mul_right
        (Int.prime_three.coprime_iff_not_dvd.mpr hb).pow
    exact cop.dvd_of_dvd_mul_left (hz ▸ h3)

end CollatzConjecture.ShearUpper

/-!
# A logarithmic bound for the interpolation determinant

The same integer quotient has the required divisibility and a real
upper bound. The permutation cost retains the dependence between the
two exponents assigned to a column.
-/

namespace CollatzConjecture.ShearUpper

open ShearRank Finset Polynomial Real

variable {L S n e M : ℕ} {K : Fin L → ℕ} {R : Fin S → ℕ}
  {A B : ℤ} {A₀ B₀ P : ℝ}

theorem cast_det (n : ℕ) (A B : ℤ) (a : Fin S → ℕ) (f : Row K → Col R) :
    ((clearedMatrix n A B a f).det : ℝ) =
      (Matrix.of fun r b : Row K => ((t n a (f b)).choose r.2.val : ℝ) *
        powers (-2 : ℝ) A B a f r.1 b).det := by
  change (Int.castRingHom ℝ) (clearedMatrix n A B a f).det = _
  rw [RingHom.map_det]
  congr 1
  ext r b
  change (((clearedMatrix n A B a f) r b : ℤ) : ℝ) = _
  simp only [clearedMatrix, Matrix.of_apply, powers, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_ofNat, mul_assoc]

private theorem log_powers {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y z : ℕ) :
    log |(-2 : ℝ)^x * a^y * b^z| =
      x * log 2 + y * log |a| + z * log |b| := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]

/-- Separate the fixed divisor from the varying powers in a single term. -/
theorem joint {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : log |a| ≤ M * A₀ * log 2) (hB : log |b| ≤ M * B₀ * log 2)
    {x y x₀ y₀ y₁ D : ℕ} (hl : y₀ ≤ y) (hu : y ≤ y₁) (hd : y₁ ≤ D)
    (hp : 2 * log 2 * (((x : ℝ) - x₀) + M*A₀*((y : ℝ) - y₀) +
        M*B₀*((y₁ : ℝ) - y)) ≤ P) :
    |(-2 : ℝ)^x * a^y * b^(D-y)| ≤
      |(-2 : ℝ)^x₀ * a^y₀ * b^(D-y₁)| * exp (P/2) := by
  have pos (u v w : ℕ) : 0 < |(-2 : ℝ)^u * a^v * b^w| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ha))
      (pow_ne_zero _ hb))
  apply (log_le_log_iff (pos _ _ _) (mul_pos (pos _ _ _) (exp_pos _))).mp
  rw [log_mul (pos _ _ _).ne' (exp_pos _).ne', log_exp, log_powers ha hb,
    log_powers ha hb, Nat.cast_sub (hu.trans hd), Nat.cast_sub hd]
  have h₁ := mul_le_mul_of_nonneg_left hA
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hl))
  have h₂ := mul_le_mul_of_nonneg_left hB
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hu))
  linarith only [hp, h₁, h₂]

/-- A nonzero integer normalized at three, bounded above by the transformed
polynomial determinant and the joint permutation cost. -/
theorem normalized (a : Fin S → ℕ) (f : Row K → Col R) (q : ℕ → ℝ[X]) (W : ℕ → ℝ)
    (deg : ∀ d, (q d).natDegree ≤ d)
    (diag : ∀ d, (q d).coeff d = 1 / (d.factorial : ℝ))
    (hW : ∀ d, 0 < W d)
    (heval : ∀ r b : Row K, |(q r.2.val).eval (t n a (f b) : ℝ)| ≤ W r.2.val)
    (ha : ¬ (3 : ℤ) ∣ A) (hb : ¬ (3 : ℤ) ∣ B)
    (hne : (clearedMatrix n A B a f).det ≠ 0)
    (h3 : (3 : ℤ)^e ∣ (clearedMatrix n A B a f).det)
    (hA : log |(A : ℝ)| ≤ M * A₀ * log 2) (hB : log |(B : ℝ)| ≤ M * B₀ * log 2)
    (hP : ∀ σ σi σl σu : Equiv.Perm (Row K),
      2 * log 2 * (((I a f σ : ℝ) - I a f σi) + M*A₀*((J f σ : ℝ) - J f σl) +
        M*B₀*((J f σu : ℝ) - J f σ)) ≤ P) :
    ∃ Z : ℤ, Z ≠ 0 ∧ (3 : ℤ)^e ∣ Z ∧
      |(Z : ℝ)| ≤ ((Fintype.card (Row K)).factorial : ℝ) *
        ((∏ r : Row K, W r.2.val) * exp (P/2)) := by
  obtain ⟨σi, σl, σu, h⟩ := extremes a f
  obtain ⟨Z, hz0, hz3, hz⟩ := normalize a f h ha hb hne h3
  refine ⟨Z, hz0, hz3, ?_⟩
  have an : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun he => ha (he.symm ▸ dvd_zero _))
  have bn : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun he => hb (he.symm ▸ dvd_zero _))
  let C₀ := |(-2 : ℝ)^I a f σi * (A : ℝ)^J f σl * (B : ℝ)^(D f-J f σu)|
  have hc : 0 < C₀ := abs_pos.mpr
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ an)) (pow_ne_zero _ bn))
  have hg (σ : Equiv.Perm (Row K)) :
      |∏ r, powers (-2 : ℝ) A B a f r.1 (σ r)| ≤ C₀ * exp (P/2) := by
    rw [powers_prod]
    exact joint an bn hA hB (h σ).2.1 (h σ).2.2 (bounded f σu) (hP σ σi σl σu)
  have hu := weighted q W deg diag (fun b => t n a (f b))
    (powers (-2 : ℝ) A B a f) hW heval hg
  rw [← cast_det, hz, Int.cast_mul, abs_mul] at hu
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at hu
  apply le_of_mul_le_mul_left _ hc
  exact hu.trans_eq (by unfold C₀; ring)

/-- The final bound has one log of the polynomial majorant per row. -/
theorem upper (a : Fin S → ℕ) (f : Row K → Col R) (q : ℕ → ℝ[X]) (W : ℕ → ℝ)
    (deg : ∀ d, (q d).natDegree ≤ d)
    (diag : ∀ d, (q d).coeff d = 1 / (d.factorial : ℝ))
    (hW : ∀ d, 0 < W d)
    (heval : ∀ r b : Row K, |(q r.2.val).eval (t n a (f b) : ℝ)| ≤ W r.2.val)
    (ha : ¬ (3 : ℤ) ∣ A) (hb : ¬ (3 : ℤ) ∣ B)
    (hne : (clearedMatrix n A B a f).det ≠ 0)
    (h3 : (3 : ℤ)^e ∣ (clearedMatrix n A B a f).det)
    (hA : log |(A : ℝ)| ≤ M * A₀ * log 2) (hB : log |(B : ℝ)| ≤ M * B₀ * log 2)
    (hP : ∀ σ σi σl σu : Equiv.Perm (Row K),
      2 * log 2 * (((I a f σ : ℝ) - I a f σi) + M*A₀*((J f σ : ℝ) - J f σl) +
        M*B₀*((J f σu : ℝ) - J f σ)) ≤ P) :
    2 * (e : ℝ) * log 3 ≤ 2 * log ((Fintype.card (Row K)).factorial : ℝ) +
      2 * (∑ r : Row K, log (W r.2.val)) + P := by
  obtain ⟨Z, hz0, hz3, hz⟩ :=
    normalized a f q W deg diag hW heval ha hb hne h3 hA hB hP
  have hlow : (3 : ℝ)^e ≤ |(Z : ℝ)| := by
    have hd := Int.le_of_dvd (abs_pos.mpr hz0) ((dvd_abs _ _).mpr hz3)
    exact_mod_cast hd
  have hf : 0 < ((Fintype.card (Row K)).factorial : ℝ) := by positivity
  have hw : 0 < ∏ r : Row K, W r.2.val := prod_pos fun _ _ => hW _
  have hl := log_le_log (by positivity) (hlow.trans hz)
  rw [log_pow, log_mul hf.ne' (mul_pos hw (exp_pos _)).ne',
    log_mul hw.ne' (exp_pos _).ne', log_exp, log_prod (fun _ _ => (hW _).ne')] at hl
  linarith only [hl]

end CollatzConjecture.ShearUpper

/-! # Positive parts on centered integer intervals

The quadratic primitive of the positive part gives a midpoint bound
on each unit cell. Summing the differences leaves just the endpoints.
-/

namespace CollatzConjecture.ShearPower

open Finset
noncomputable section

def hinge (t x : ℝ) := max 0 (x - t) + max 0 (-x - t)

def primitive (x : ℝ) := (max 0 x)^2 / 2

def pair (a v : ℝ) := primitive (a + v) + primitive (a - v)

theorem hinge_nonneg (t x : ℝ) : 0 ≤ hinge t x :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem hinge_neg (t x : ℝ) : hinge t (-x) = hinge t x := by
  rw [hinge, neg_neg, add_comm]
  rfl

theorem hinge_scale {m : ℝ} (hm : 0 ≤ m) (t x : ℝ) :
    hinge (m*t) (m*x) = m * hinge t x := by
  unfold hinge
  rw [mul_add, mul_max_of_nonneg _ _ hm, mul_max_of_nonneg _ _ hm,
    mul_zero, mul_sub, mul_sub, mul_neg]

private theorem primitive_nonneg (x : ℝ) : 0 ≤ primitive x := by
  unfold primitive
  positivity

private theorem primitive_mono : Monotone primitive := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_left 0 x) (max_le_max (le_refl 0) h) 2) (by norm_num)

private theorem primitive_zero {x : ℝ} (hx : x ≤ 0) : primitive x = 0 := by
  simp [primitive, max_eq_left hx]

private theorem primitive_pos {x : ℝ} (hx : 0 ≤ x) : primitive x = x^2/2 := by
  rw [primitive, max_eq_right hx]

private theorem cell (x : ℝ) :
    max 0 x ≤ primitive (x+1/2) - primitive (x-1/2) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h]
    exact sub_nonneg.mpr (primitive_mono (by linarith))
  rw [max_eq_right h, primitive_pos (by linarith)]
  rcases le_total (x-1/2) 0 with ht|ht
  · rw [primitive_zero ht]
    nlinarith only [sq_nonneg (x-1/2)]
  rw [primitive_pos ht]
  linarith

/-- The contribution of a pair of opposite deviations increases with their size. -/
private theorem spread {u v : ℝ} (a : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    pair a u ≤ pair a v := by
  unfold pair
  rcases le_total a u with h|h
  · rw [primitive_zero (sub_nonpos.mpr h), primitive_zero (sub_nonpos.mpr (h.trans hv))]
    exact add_le_add (primitive_mono (by linarith)) le_rfl
  rw [primitive_pos (by linarith : 0 ≤ a+u), primitive_pos (sub_nonneg.mpr h),
    primitive_pos (by linarith : 0 ≤ a+v)]
  rcases le_total v a with q|q
  · rw [primitive_pos (sub_nonneg.mpr q)]
    linarith only [pow_le_pow_left₀ hu hv 2]
  rw [primitive_zero (sub_nonpos.mpr q)]
  linarith only [pow_le_pow_left₀ hu h 2,
    pow_le_pow_left₀ (by linarith : 0 ≤ a+a) (add_le_add le_rfl q) 2]

theorem pair_neg (a v : ℝ) : pair a (-v) = pair a v := by
  rw [pair, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  rfl

theorem pair_mono {a b u v : ℝ} (ha : a ≤ b) (hv : |u| ≤ |v|) :
    pair a u ≤ pair b v := by
  have abs_pair (x : ℝ) : pair a |x| = pair a x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, pair_neg]
  have h := spread a (abs_nonneg _) hv
  rw [abs_pair, abs_pair] at h
  exact h.trans (add_le_add (primitive_mono (add_le_add ha le_rfl))
    (primitive_mono (sub_le_sub ha le_rfl)))

theorem pair_scale {m : ℝ} (hm : 0 ≤ m) (a v : ℝ) :
    pair (m*a) (m*v) = m^2 * pair a v := by
  unfold pair primitive
  rw [← mul_add, ← mul_sub, ← mul_zero m, ← mul_max_of_nonneg _ _ hm,
    ← mul_max_of_nonneg _ _ hm, mul_pow, mul_pow]
  ring_nf

/-- The full interval has coordinates -h through h. -/
theorem interval (h : ℕ) (t v : ℝ) :
    (∑ p : Fin (2*h+1), hinge t (((p.val : ℝ) - h) + v)) ≤
      pair ((((2*h+1:ℕ):ℝ)/2)-t) v := by
  let F (n : ℕ) := primitive (n - (h : ℝ) + v - t - 1/2)
  let G (n : ℕ) := primitive ((h : ℝ) - n - v - t + 1/2)
  rw [Fin.sum_univ_eq_sum_range (fun p => hinge t (((p : ℝ)-h)+v))]
  calc
    _ ≤ ∑ n ∈ range (2*h+1), ((F (n+1) - F n) + (G n - G (n+1))) := by
      refine sum_le_sum fun n _ => ?_
      unfold F G hinge
      push_cast
      refine add_le_add ?_ ?_
      · convert cell ((n : ℝ) - h + v - t) using 2
        ring_nf
      · convert cell (-((n : ℝ) - h + v) - t) using 2 <;> ring_nf
    _ = F (2*h+1) - F 0 + (G 0 - G (2*h+1)) := by
      rw [sum_add_distrib, sum_range_sub, sum_range_sub']
    _ ≤ F (2*h+1) + G 0 :=
      add_le_add (sub_le_self _ (primitive_nonneg _)) (sub_le_self _ (primitive_nonneg _))
    _ = _ := by
      unfold F G pair
      push_cast
      ring_nf

end
end CollatzConjecture.ShearPower

/-! # Dual estimate for centered assignments

A row at distance d from the center uses d signed unit steps. At each
step a threshold splits its contribution into a row cost and a nonnegative
excess. The excess can be summed over all columns by injectivity.
-/

namespace CollatzConjecture.ShearPower

open ShearRank ShearRank.Four Finset
noncomputable section

def s (l : Fin 11) : ℝ := (l.val : ℝ) - 5

def step (l : Fin 11) (d : Fin 5) : ℝ :=
  if 6 + d.val ≤ l.val then 1 else if l.val + d.val < 5 then -1 else 0

def penalty (cut : Fin 5 → ℝ) (l : Fin 11) : ℝ :=
  ∑ d, |step l d| * cut d

def rowCost (cut : Fin 5 → ℝ) : ℝ := ∑ l, (k l : ℝ) / 10000 * penalty cut l

def colCost (U : Fin 4 → Fin 5 → ℝ) : ℝ := ∑ b, ∑ d, U b d

private theorem step_sum (l : Fin 11) : ∑ d, step l d = s l := by
  fin_cases l <;> norm_num [s, step, Fin.sum_univ_succ]
  intro x
  fin_cases x <;> decide

theorem step_le (l : Fin 11) (d : Fin 5) (m t x : ℝ) :
    step l d * x ≤ m * (|step l d| * t) + hinge (m*t) x := by
  have a := le_max_right 0 (x - m*t)
  have b := le_max_right 0 (-x - m*t)
  have c := le_max_left (0:ℝ) (x - m*t)
  have e := le_max_left (0:ℝ) (-x - m*t)
  unfold step hinge
  split
  · rw [abs_one]
    linarith
  split
  · rw [abs_neg, abs_one]
    linarith
  rw [abs_zero]
  linarith

theorem pointwise (l : Fin 11) (cut : Fin 5 → ℝ) (m x : ℝ) :
    s l * x ≤ m * penalty cut l + ∑ d, hinge (m * cut d) x := by
  rw [← step_sum, sum_mul, penalty, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun d _ => step_le l d m (cut d) x

variable {M : ℕ}

private theorem rows (M : ℕ) (cut : Fin 5 → ℝ) (hc : ∀ d, 0 ≤ cut d) :
    (∑ r : Row (K M), (M : ℝ) * penalty cut r.1) ≤ (M : ℝ)^2 * rowCost cut := by
  rw [Fintype.sum_sigma, rowCost, mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (10000 : ℝ) * (K M l : ℝ) ≤ (k l : ℝ) * M := by
    exact_mod_cast (K_bounds M l).1
  have h : (K M l : ℝ) ≤ (k l : ℝ) / 10000 * M := by linarith
  have hp : 0 ≤ penalty cut l :=
    sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (hc d)
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg _) hp)).trans_eq
    (by ring)

private theorem cols (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (g : Col (R M) → ℝ) (hg : ∀ c, 0 ≤ g c) :
    ∑ r, g (f r) ≤ ∑ c, g c := by
  let e : Row (K M) ↪ Col (R M) := ⟨f, hf⟩
  calc
    _ = ∑ c ∈ univ.map e, g c := (sum_map _ e g).symm
    _ ≤ ∑ c, g c := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun c _ _ => hg c

theorem dual (cut : Fin 5 → ℝ) (hc : ∀ d, 0 ≤ cut d)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (X : Col (R M) → ℝ) (U : Fin 4 → Fin 5 → ℝ)
    (hU : ∀ b d, (∑ n : Fin (R M b), hinge ((M : ℝ) * cut d) (X ⟨b,n⟩))
      ≤ (M : ℝ)^2 * U b d) :
    ∑ r, s r.1 * X (f r) ≤ (M : ℝ)^2 * (rowCost cut + colCost U) := by
  have h := sum_le_sum (s := univ) (fun (r : Row (K M)) _ =>
      pointwise r.1 cut (M : ℝ) (X (f r)))
  rw [sum_add_distrib] at h
  rw [mul_add]
  refine h.trans (add_le_add (rows M cut hc) ?_)
  let g (c : Col (R M)) := ∑ d, hinge ((M : ℝ) * cut d) (X c)
  refine (cols f hf g (fun _ => sum_nonneg fun _ _ => hinge_nonneg _ _)).trans ?_
  rw [Fintype.sum_sigma, colCost, mul_sum]
  refine sum_le_sum fun b _ => ?_
  unfold g
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun d _ => hU b d

theorem dual_abs (cut : Fin 5 → ℝ) (hc : ∀ d, 0 ≤ cut d)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (X : Col (R M) → ℝ) (U : Fin 4 → Fin 5 → ℝ)
    (hU : ∀ b d, (∑ n : Fin (R M b), hinge ((M : ℝ) * cut d) (X ⟨b,n⟩))
      ≤ (M : ℝ)^2 * U b d) :
    |∑ r, s r.1 * X (f r)| ≤ (M : ℝ)^2 * (rowCost cut + colCost U) := by
  refine abs_le.mpr ⟨neg_le.mp ?_, dual cut hc f hf X U hU⟩
  have h := dual cut hc f hf (fun x => -X x) U (by
    intro b d
    simpa only [hinge_neg] using hU b d)
  simpa only [mul_neg, sum_neg_distrib] using h

end
end CollatzConjecture.ShearPower

/-! # Interval costs for the four-column family -/

namespace CollatzConjecture.ShearPower

open ShearRank ShearRank.Four Finset
noncomputable section

def y (b : Fin 4) : ℝ := (b.val : ℝ) - 3 / 2

def p (M : ℕ) (c : Col (R M)) : ℝ := (c.2.val : ℝ) - half M c.1

def wp (b : Fin 4) : ℝ := (w b : ℝ) / 10000 + 0.000000023

def Fcut : Fin 5 → ℝ := ![0.0281, 0.081, 0.1311, 0.1755, 0.2106]

def Gcut : Fin 5 → ℝ := ![0.5, 0.5, 1.5, 1.5, 1.5]

def Fcol (q : ℝ) (b : Fin 4) (d : Fin 5) := pair (wp b / 2 - Fcut d) (q * y b)

def Gcol (b : Fin 4) (d : Fin 5) := wp b * hinge (Gcut d) (y b)

def F (q : ℝ) := rowCost Fcut + colCost (Fcol q)

def G := rowCost Gcut + colCost Gcol

def FP (M : ℕ) (f : Row (K M) → Col (R M)) (z : ℝ) :=
  ∑ r, s r.1 * (p M (f r) + z * y (f r).1)

def JP (M : ℕ) (f : Row (K M) → Col (R M)) :=
  ∑ r, s r.1 * ((M : ℝ) * y (f r).1)

variable {M : ℕ}

theorem width_bound (big : 10^9 ≤ M) (b : Fin 4) : (R M b : ℝ) ≤ (M : ℝ) * wp b := by
  have hm : (10 : ℝ)^9 ≤ (M : ℝ) := by exact_mod_cast big
  have h : 10000 * (R M b : ℝ) ≤ (w b : ℝ) * M + 230000 := by
    exact_mod_cast (R_bounds M b).2
  unfold wp
  linarith

theorem fp_bound (big : 10^9 ≤ M) (f : Row (K M) → Col (R M))
    (hf : Function.Injective f) {q z : ℝ} (hz : |z| ≤ q * M) :
    |FP M f z| ≤ (M : ℝ)^2 * F q := by
  refine dual_abs Fcut (by intro d; fin_cases d <;> norm_num [Fcut]) f hf
    (fun c => p M c + z * y c.1) (Fcol q) ?_
  intro b d
  refine (interval (half M b) ((M : ℝ)*Fcut d) (z*y b)).trans ?_
  change pair ((R M b : ℝ)/2 - M * Fcut d) (z*y b) ≤ (M : ℝ)^2 * Fcol q b d
  rw [Fcol, ← pair_scale (Nat.cast_nonneg M)]
  refine pair_mono (by linarith [width_bound big b]) ?_
  rw [abs_mul, ← mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [mul_comm (M : ℝ) q]
  exact hz.trans (le_abs_self _)

theorem jp_bound (big : 10^9 ≤ M) (f : Row (K M) → Col (R M))
    (hf : Function.Injective f) :
    |JP M f| ≤ (M : ℝ)^2 * G := by
  refine dual_abs Gcut (by intro d; fin_cases d <;> norm_num [Gcut]) f hf
    (fun c => M * y c.1) Gcol ?_
  intro b d
  simp only [hinge_scale (Nat.cast_nonneg M), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Gcol]
  exact (mul_le_mul_of_nonneg_right (width_bound big b)
    (mul_nonneg (Nat.cast_nonneg M) (hinge_nonneg (Gcut d) (y b)))).trans_eq (by ring)

end
end CollatzConjecture.ShearPower

/-! # Translation of the powers in a determinant term

Centering each factor in a scalar product changes its value by a constant
independent of the assignment permutation. The shear therefore contributes
to a single combined slope for the term under consideration.
-/

namespace CollatzConjecture.ShearPower

open ShearRank ShearRank.Four Finset
noncomputable section

def I (M H : ℕ) (f : Row (K M) → Col (R M)) (σ : Equiv.Perm (Row (K M))) :=
  ∑ r, r.1.val * i (a M H) (f (σ r))

def J (M : ℕ) (f : Row (K M) → Col (R M)) (σ : Equiv.Perm (Row (K M))) :=
  ∑ r, r.1.val * j (f (σ r))

private theorem center {ι : Type} [Fintype ι] (x u : ι → ℝ) (c d : ℝ)
    (σ τ : Equiv.Perm ι) :
    (∑ r, x r * u (σ r)) - (∑ r, x r * u (τ r)) =
      (∑ r, (x r-c) * (u (σ r)-d)) - (∑ r, (x r-c) * (u (τ r)-d)) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, Equiv.sum_comp]
  ring

private theorem translate (M H : ℕ) (c : Col (R M)) :
    (i (a M H) c : ℝ) - ((half M 1 : ℝ) + 3/2*(H : ℝ)) =
      p M c + (-(H : ℝ)) * y c.1 := by
  have h := congrArg (Nat.cast (R := ℝ)) (i_center M H c)
  have hj : j c ≤ 3 := Nat.le_of_lt_succ c.1.isLt
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj] at h
  unfold p y
  unfold j at h
  push_cast at h
  linarith

variable {M H : ℕ}

theorem diff_I (M H : ℕ) (f : Row (K M) → Col (R M))
    (σ τ : Equiv.Perm (Row (K M))) :
    (I M H f σ : ℝ) - (I M H f τ : ℝ) =
      FP M (f ∘ σ) (-(H : ℝ)) - FP M (f ∘ τ) (-(H : ℝ)) := by
  simp only [I, Nat.cast_sum, Nat.cast_mul]
  rw [center (fun r : Row (K M) => (r.1.val : ℝ)) (fun r => (i (a M H) (f r) : ℝ))
    5 ((half M 1 : ℝ) + 3/2*(H : ℝ)) σ τ]
  simp only [translate, FP, s, Function.comp_apply]

theorem diff_J (M : ℕ) (f : Row (K M) → Col (R M))
    (σ τ : Equiv.Perm (Row (K M))) :
    (M : ℝ) * ((J M f σ : ℝ) - (J M f τ : ℝ)) =
      JP M (f ∘ σ) - JP M (f ∘ τ) := by
  simp only [J, Nat.cast_sum, Nat.cast_mul]
  rw [center (fun r : Row (K M) => (r.1.val : ℝ)) (fun r => (j (f r) : ℝ)) 5 (3/2) σ τ]
  simp only [JP, s, Function.comp_apply, y, j, mul_sub, mul_sum]
  congr 1 <;> refine sum_congr rfl (fun r _ => ?_) <;> ring

theorem slope (M : ℕ) (f : Row (K M) → Col (R M)) (z h : ℝ) :
    FP M f ((M : ℝ) * z - h) = FP M f (-h) + z * JP M f := by
  rw [FP, FP, JP, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

theorem combine (M H : ℕ) (f : Row (K M) → Col (R M)) (A B : ℝ)
    (σ σi σl σu : Equiv.Perm (Row (K M))) :
    ((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * A * ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * B * ((J M f σu : ℝ) - (J M f σ : ℝ)) =
      FP M (f ∘ σ) ((M : ℝ) * (A - B) - H) - FP M (f ∘ σi) (-(H : ℝ)) +
        B * JP M (f ∘ σu) - A * JP M (f ∘ σl) := by
  rw [diff_I, mul_comm (M : ℝ) A, mul_comm (M : ℝ) B, mul_assoc A, mul_assoc B,
    diff_J, diff_J, slope]
  ring

theorem terms (big : 10^9 ≤ M) (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (σ σi σl σu : Equiv.Perm (Row (K M))) {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : (H : ℝ) ≤ q*M) (hz : |(M : ℝ)*(A-B)-H| ≤ q*M) :
    ((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * A * ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * B * ((J M f σu : ℝ) - (J M f σ : ℝ)) ≤
      (M : ℝ)^2 * (2*F q + (A+B)*G) := by
  rw [combine]
  have hi : |-(H : ℝ)| ≤ q*M := by rwa [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 := (abs_le.mp (fp_bound big _ (hf.comp σ.injective) hz)).2
  have h2 := (abs_le.mp (fp_bound big _ (hf.comp σi.injective) hi)).1
  have h3 := mul_le_mul_of_nonneg_left
    (abs_le.mp (jp_bound big _ (hf.comp σu.injective))).2 hB
  have h4 := mul_le_mul_of_nonneg_left
    (abs_le.mp (jp_bound big _ (hf.comp σl.injective))).1 hA
  linarith only [h1, h2, h3, h4]

end
end CollatzConjecture.ShearPower

/-! # Exact costs for the two shears -/

namespace CollatzConjecture.ShearPower

open ShearRank ShearRank.Four Finset
noncomputable section

set_option maxHeartbeats 1500000

theorem row_F : rowCost Fcut = 0.20145242 := by
  norm_num [rowCost, penalty, step, Fcut, k, Fin.sum_univ_succ]

theorem row_G : rowCost Gcut = 2.0486 := by
  norm_num [rowCost, penalty, step, Gcut, k, Fin.sum_univ_succ]

theorem cost_G : G = 3.395400092 := by
  rw [G, row_G]
  norm_num [colCost, Gcol, Gcut, wp, w, hinge, y, Fin.sum_univ_succ, max_def]

theorem cost_F_small : F 0.033495 = 0.374506352208727116 := by
  rw [F, row_F]
  norm_num [colCost, Fcol, Fcut, wp, w, pair, primitive, y, Fin.sum_univ_succ, max_def]

theorem cost_F_large : F 0.035995 = 0.377513152496227116 := by
  rw [F, row_F]
  norm_num [colCost, Fcol, Fcut, wp, w, pair, primitive, y, Fin.sum_univ_succ, max_def]

end
end CollatzConjecture.ShearPower

/-! # Joint permutation bound for the four-interval minors

Each of the four assignments may be chosen independently. In particular
the three reference assignments can attain the minimum of I, the minimum
of J, and the maximum of J respectively.
-/

namespace CollatzConjecture.ShearPower

open ShearRank ShearRank.Four Finset
noncomputable section

variable {M H : ℕ}

theorem size (big : 10^9 ≤ M) :
    1.469199989 * (M : ℝ) ≤ ((∑ l, K M l : ℕ) : ℝ) := by
  have hm : (10 : ℝ)^9 ≤ (M : ℝ) := by exact_mod_cast big
  have h : (14692 : ℝ) * M ≤ 10000 * (((∑ l, K M l : ℕ) : ℝ) + 11) := by
    exact_mod_cast size_lower M
  linarith

private theorem budget (big : 10^9 ≤ M) {X C P : ℝ}
    (hX : X ≤ (M : ℝ)^2 * C) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (h : 2 * 0.6931471808 * C ≤ 1.469199989 * P) :
    2 * Real.log 2 * X ≤ ((∑ l, K M l : ℕ) : ℝ) * M * P := by
  have hm := Nat.cast_nonneg (α := ℝ) M
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  calc
    _ ≤ 2 * Real.log 2 * ((M : ℝ)^2 * C) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (M : ℝ)^2 * (2 * Real.log 2 * C) := by ring
    _ ≤ (M : ℝ)^2 * (1.469199989 * P) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num)) hC
    _ = 1.469199989 * (M : ℝ) * M * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (size big) hm) hP

theorem power_of_bounds (big : 10^9 ≤ M) {q A P : ℝ}
    (hH : (H : ℝ) ≤ q * M) (hH' : q * M < (H : ℝ) + 1)
    (hA : 0.000011 ≤ A) (hgap : A - 0.000011 ≤ 2*q - 0.000000001)
    (hP : 0 ≤ P) (hc : 0 ≤ 2*F q + (A+0.000011)*G)
    (hp : 2 * 0.6931471808 * (2*F q + (A+0.000011)*G) ≤ 1.469199989 * P)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (σ σi σl σu : Equiv.Perm (Row (K M))) :
    2 * Real.log 2 * (((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * A * ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * 0.000011 * ((J M f σu : ℝ) - (J M f σ : ℝ))) ≤
      ((∑ l, K M l : ℕ) : ℝ) * M * P := by
  have hm : (10 : ℝ)^9 ≤ (M : ℝ) := by exact_mod_cast big
  refine budget big (terms big f hf σ σi σl σu (by linarith) (by norm_num) hH ?_)
    hc hP hp
  exact abs_le.mpr ⟨by linarith only [hH, mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hA)],
    by linarith only [hm, hH', mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg M)]⟩

theorem power_small (big : 10^9 ≤ M) (hH : H = ⌊0.033495 * (M : ℝ)⌋₊)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (σ σi σl σu : Equiv.Perm (Row (K M))) :
    2 * Real.log 2 * (((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * 0.0670003 * ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * 0.000011 * ((J M f σu : ℝ) - (J M f σ : ℝ))) ≤
      ((∑ l, K M l : ℕ) : ℝ) * M * 0.92144 := by
  subst H
  refine power_of_bounds (q := 0.033495) big (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one _) ?_ ?_ ?_ ?_ ?_ f hf σ σi σl σu <;>
    (try rw [cost_F_small, cost_G]) <;> norm_num

theorem power_large (big : 10^9 ≤ M) (hH : H = ⌊0.035995 * (M : ℝ)⌋₊)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (σ σi σl σu : Equiv.Perm (Row (K M))) :
    2 * Real.log 2 * (((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * 0.0720003 * ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * 0.000011 * ((J M f σu : ℝ) - (J M f σ : ℝ))) ≤
      ((∑ l, K M l : ℕ) : ℝ) * M * 0.94314 := by
  subst H
  refine power_of_bounds (q := 0.035995) big (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one _) ?_ ?_ ?_ ?_ ?_ f hf σ σi σl σu <;>
    (try rw [cost_F_large, cost_G]) <;> norm_num

theorem power (small : Bool) (big : 10^9 ≤ M)
    (hH : H = ⌊(if small then 0.033495 else 0.035995) * (M : ℝ)⌋₊)
    (f : Row (K M) → Col (R M)) (hf : Function.Injective f)
    (σ σi σl σu : Equiv.Perm (Row (K M))) :
    2 * Real.log 2 * (((I M H f σ : ℝ) - (I M H f σi : ℝ)) +
        (M : ℝ) * (if small then 0.0670003 else 0.0720003) *
          ((J M f σ : ℝ) - (J M f σl : ℝ)) +
        (M : ℝ) * 0.000011 * ((J M f σu : ℝ) - (J M f σ : ℝ))) ≤
      ((∑ l, K M l : ℕ) : ℝ) * M * (if small then 0.92144 else 0.94314) := by
  cases small
  · exact power_large big hH f hf σ σi σl σu
  · exact power_small big hH f hf σ σi σl σu

end
end CollatzConjecture.ShearPower

namespace CollatzConjecture.MaxSeparation

/-- The two estimates on the first change required by the counting proof. -/
def Input : Prop :=
  ∀ {M r k x n : ℕ} {A B : ℤ}, 10^9 ≤ M → 4*M < n →
    (n:ℝ) ≤ 4*(M:ℝ)+82+x+1.585*M → (k:ℝ) < 0.00001*M →
    A ≠ 0 → B ≠ 0 →
    |(A:ℝ)| ≤ 3*(M:ℝ)*2^((x:ℝ)+0.000000112*M) →
    |B| ≤ (2:ℤ)^(k+1) → (3:ℤ)^r ∣ 2^n*B-A →
    (1.354*(M:ℝ)<r → 0.067*(M:ℝ)≤x) ∧ (1.396*(M:ℝ)<r → 0.072*(M:ℝ)≤x)

end CollatzConjecture.MaxSeparation

/-!
# Integer inputs to the four-interval rank argument

Use a natural ceiling for the precision, paying the rounding and all
powers of three in the original denominator from the available gap.
-/

namespace CollatzConjecture.FourReduce
open Real ChebReduce

variable {A B : ℤ} {M r k n x : ℕ} {τ P h : ℝ}

def Bad (M n : ℕ) (τ P : ℝ) : Prop :=
  ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ ¬ (3:ℤ) ∣ a ∧ ¬ (3:ℤ) ∣ b ∧
    (3:ℤ)^⌈P*M⌉₊ ∣ b*(-2)^n-a ∧
    log |(a:ℝ)| ≤ M*(τ+0.0000003)*log 2 ∧ log |(b:ℝ)| ≤ M*0.000011*log 2

theorem reduce (big : 10^9 ≤ M) (klt : (k:ℝ) < 0.00001*M)
    (nz : A ≠ 0) (ne : B ≠ 0)
    (small : |(A:ℝ)| ≤ 3*(M:ℝ)*2^((x:ℝ)+0.000000112*M))
    (tiny : |B| ≤ (2:ℤ)^(k+1)) (hc : (3:ℤ)^r ∣ 2^n*B-A)
    (pos : 0 ≤ P) (hr : (P+0.00001)*M < (r:ℝ)) (hx : (x:ℝ) < τ*M) : Bad M n τ P := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have m : 0 < M := by omega
  have hb : log |(B:ℝ)| ≤ M * 0.000011 * log 2 := by
    have h := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr ne))
      (by exact_mod_cast tiny : |(B:ℝ)| ≤ (2:ℝ)^(k+1))
    rw [log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num)))
  have ha : log |(A:ℝ)| ≤ M*(τ+0.0000003)*log 2 := by
    have h := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr nz)) small
    rw [log_mul (by positivity) (by positivity),log_rpow (by norm_num)] at h
    have sm := ChebNumeric.log_small hm (by positivity : 0 < 3*(M:ℝ)) le_rfl
    have hl : 0.69*(M:ℝ) ≤ (M:ℝ)*log 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9]) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hx.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      h, sm, hl, hm]
  obtain ⟨b,hb',ub⟩ :=
    (Int.prime_three.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  have hs : multiplicity (3:ℤ) B + ⌈P*M⌉₊ < r := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_add]
    have y := exponent_le ne (s:=multiplicity (3:ℤ) B) ⟨b,hb'⟩
    have h₂ : (M:ℝ) * log 2 ≤ M * 0.7 := by
      exact mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) (by positivity)
    linarith only [hm,y,h₂,hr,hb,Nat.ceil_lt_add_one (show 0 ≤ P*M by positivity)]
  have signed : (3:ℤ)^r ∣ B*(-2)^n-(-1)^n*A := by
    rw [neg_pow,← mul_assoc,mul_comm B,mul_assoc,← mul_sub,mul_comm B]
    exact dvd_mul_of_dvd_right hc _
  obtain ⟨a,ha',ua,congr⟩ := cancel (by decide : ¬ (3:ℤ) ∣ -2) signed hb' ub hs
  have an : a ≠ 0 := fun e => ua (e.symm ▸ dvd_zero _)
  have bn : b ≠ 0 := fun e => ub (e.symm ▸ dvd_zero _)
  refine ⟨a,b,an,bn,ua,ub,congr,?_,?_⟩
  · have u : (-1:ℤ)^n*A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) nz
    have h := log_dvd an u (by rw [ha']; exact dvd_mul_left _ _)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul] at h
    exact h.trans ha
  · exact (log_dvd bn ne (by rw [hb'];exact dvd_mul_left _ _)).trans hb

def Block (τ P h : ℝ) : Prop :=
  ∀ {M n : ℕ}, 10^9 ≤ M → 4*M < n → ⌊h*M⌋₊ ≤ M →
    (n:ℝ) - ⌊h*M⌋₊ ≤ 5.6211*M → ¬ Bad M n τ P

theorem finish (first : Block 0.067 1.35399 0.033495)
    (second : Block 0.072 1.39599 0.035995) : MaxSeparation.Input := by
  intro M r k x n A B big hn top kl nz ne sm tiny hc
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have q (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) : ⌊u*M⌋₊ ≤ M := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) hv)
  constructor
  · intro hr
    by_contra! hx
    exact first big hn (q _ (by norm_num) (by norm_num))
      (by linarith only [hm, hx, top, Nat.lt_floor_add_one (0.033495*(M:ℝ))])
      (reduce big kl nz ne sm tiny hc (by norm_num) (by linarith only [hr]) hx)
  · intro hr
    by_contra! hx
    exact second big hn (q _ (by norm_num) (by norm_num))
      (by linarith only [hm, hx, top, Nat.lt_floor_add_one (0.035995*(M:ℝ))])
      (reduce big kl nz ne sm tiny hc (by norm_num) (by linarith only [hr]) hx)

end CollatzConjecture.FourReduce

/-!
# Excluding both short initial segments with an elementary determinant

The two shears share a matrix construction, a Newton expansion and
one row basis. All numerical estimates are internal to the proof.
-/

namespace CollatzConjecture.FourSeparation
open ShearRank ShearRank.Four Real IntervalCost FourReduce

private theorem contradiction {M : ℕ} {E D : ℝ}
    (big : 10^9 ≤ M) (gap : 1.4692*(0.736+D)+0.00001 ≤ 2*E*1.0986)
    (hd : 0 ≤ D)
    (bad : 2 * (⌊E*(M:ℝ)^2⌋₊:ℝ) * log 3 ≤
      2 * log ((Fintype.card (Row (K M))).factorial:ℝ) +
      2 * (∑ r : Row (K M), log (W M 1.038 r.2.val)) +
      ((∑ l, K M l : ℕ):ℝ)*M*D) : False := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have card : (∑ l, K M l : ℕ) = Fintype.card (Row (K M)) := by simp [Fintype.card_sigma]
  rw [card] at bad
  have hi := (N_bounds big).2
  have up := mul_le_mul_of_nonneg_right hi (show 0 ≤ (M:ℝ)*(0.736+D) by positivity)
  have down := mul_le_mul_of_nonneg_left (show 1.0986 ≤ log 3 by linarith only [log_three_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) ⌊E*(M:ℝ)^2⌋₊)
  have g := mul_le_mul_of_nonneg_right gap (sq_nonneg (M:ℝ))
  have w := Nat.lt_floor_add_one (E*(M:ℝ)^2)
  have m2 := pow_le_pow_left₀ (by norm_num) hm 2
  linarith only [bad, up, down, g, w, m2, total big (by norm_num : (1.038:ℝ) ≤ 1.04)]

theorem first : Block 0.067 1.35399 0.033495 := by
  intro M n big hn hh hgap bad
  obtain ⟨A,B,nA,nB,ha,hb,h,hA,hB⟩ := bad
  let H := ⌊0.033495*(M:ℝ)⌋₊
  obtain ⟨f,hf,hd⟩ := Four.nonzero nA nB big hn.le hh
  have div := PairEnergy.low (H := H) big (Nat.le_ceil _) hb h f
  have hA' : log |(A:ℝ)| ≤ M*0.0670003*log 2 := by
    rw [show (0.0670003:ℝ) = 0.067+0.0000003 by norm_num]
    exact hA
  refine contradiction (M:=M) (E:=1.1152) (D:=0.92144) big (by norm_num) (by norm_num) ?_
  refine ShearUpper.upper (a M H) f (LocalCheb.row M n H) (W M 1.038)
    (fun d => (LocalCheb.row_coeff M n H d).1)
    (fun d => (LocalCheb.row_coeff M n H d).2) (W_pos big _)
    (fun r b => LocalCheb.row_bound big hn.le hh hgap r.2.val (f b))
    ha hb hd div hA' hB ?_
  exact ShearPower.power_small big (H:=H) rfl f hf

theorem second : Block 0.072 1.39599 0.035995 := by
  intro M n big hn hh hgap bad
  obtain ⟨A,B,nA,nB,ha,hb,h,hA,hB⟩ := bad
  let H := ⌊0.035995*(M:ℝ)⌋₊
  obtain ⟨f,hf,hd⟩ := Four.nonzero nA nB big hn.le hh
  have div := PairEnergy.high (H := H) big (Nat.le_ceil _) hb h f
  have hA' : log |(A:ℝ)| ≤ M*0.0720003*log 2 := by
    rw [show (0.0720003:ℝ) = 0.072+0.0000003 by norm_num]
    exact hA
  refine contradiction (M:=M) (E:=1.1244) (D:=0.94314) big (by norm_num) (by norm_num) ?_
  refine ShearUpper.upper (a M H) f (LocalCheb.row M n H) (W M 1.038)
    (fun d => (LocalCheb.row_coeff M n H d).1)
    (fun d => (LocalCheb.row_coeff M n H d).2) (W_pos big _)
    (fun r b => LocalCheb.row_bound big hn.le hh hgap r.2.val (f b))
    ha hb hd div hA' hB ?_
  exact ShearPower.power_large big (H:=H) rfl f hf

theorem input : MaxSeparation.Input := FourReduce.finish first second

end CollatzConjecture.FourSeparation
