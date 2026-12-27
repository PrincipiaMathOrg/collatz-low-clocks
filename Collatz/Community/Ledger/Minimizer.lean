import Mathlib

/-!
# Separation by a rational interpolation determinant

This file proves the arithmetic alternative for the minimizing pair in
the Collatz project, note n-81dcc7b945. The matrix and its rank argument
adapt Bugeaud and Laurent, Journal of Number Theory 61 (1996), 311–342.
All determinant and approximation estimates used here are proved below.
The full count of paid contacts is a separate theorem.
-/

/-!
# Reduction to a congruence between units at three

The small height of B bounds the power of three lost to cancellation.
One extra power of three guarantees that the reduced numerator is also
a unit at three, including when the required final precision is zero.
-/

namespace CollatzConjecture.ChebReduce

open Real

variable {A B a b u : ℤ} {M n r K s N : ℕ}

/-- The exponent of any power of three dividing B is bounded by its log size. -/
theorem exponent_le (hB : B ≠ 0) (hd : (3 : ℤ)^s ∣ B) :
    (s : ℝ) ≤ log |(B : ℝ)| := by
  have hm : (3 : ℤ)^s ≤ |B| := Int.le_of_dvd (abs_pos.mpr hB) ((dvd_abs _ _).mpr hd)
  have hm' : (3 : ℝ)^s ≤ |(B : ℝ)| := by exact_mod_cast hm
  have hl := log_le_log (by positivity) hm'
  rw [log_pow] at hl
  have h3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg s) h3).trans hl

theorem log_dvd (ha : a ≠ 0) (hA : A ≠ 0) (hd : a ∣ A) :
    log |(a : ℝ)| ≤ log |(A : ℝ)| := by
  apply log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr ha))
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr hA) ((abs_dvd_abs _ _).mpr hd)

/-- After removing the full 3-part of the denominator the numerator
is forced to be a unit by the remaining congruence modulo three. -/
theorem cancel (hu : ¬ (3 : ℤ) ∣ u) (h : (3 : ℤ)^r ∣ B*u^n - A)
    (hb : B = 3^s * b) (ub : ¬ (3 : ℤ) ∣ b) (hs : s + N < r) :
    ∃ a : ℤ, A = 3^s * a ∧ ¬ (3 : ℤ) ∣ a ∧ (3 : ℤ)^N ∣ b*u^n - a := by
  have da : (3 : ℤ)^s ∣ A :=
    (dvd_sub_right (dvd_mul_of_dvd_left (show (3 : ℤ)^s ∣ B from ⟨b,hb⟩) (u^n))).mp
      ((pow_dvd_pow 3 (show s ≤ r by omega)).trans h)
  obtain ⟨a,ha⟩ := da
  have reduced : (3 : ℤ)^(N+1) ∣ b*u^n - a := by
    have step := (pow_dvd_pow (3 : ℤ) (show s+(N+1) ≤ r by omega)).trans h
    rw [hb, ha, mul_assoc, ← mul_sub, pow_add] at step
    exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ)^s ≠ 0)).mp step
  refine ⟨a,ha,?_,(pow_dvd_pow 3 (Nat.le_succ _)).trans reduced⟩
  intro h3
  have h1 : (3 : ℤ) ∣ b*u^n - a :=
    (dvd_pow_self _ (by omega : N+1 ≠ 0)).trans reduced
  rcases Int.prime_three.dvd_or_dvd ((dvd_sub_left h3).mp h1) with bad | bad
  · exact ub bad
  · exact hu (Int.prime_three.dvd_of_dvd_pow bad)

/-- The determinant has enough precision after cancelling the power of three. -/
theorem precision (hM : 10^9 ≤ M) (hk : (14 : ℝ)*K ≤ 1.3524*M)
    (hr : 1.354*(M : ℝ) < r) (hB : B ≠ 0)
    (hb : log |(B : ℝ)| < 0.00028*M) (hd : (3 : ℤ)^s ∣ B) :
    s + 14*K < r := by
  have hm : (10 : ℝ)^9 ≤ M := by exact_mod_cast hM
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [hm,hk,hr,hb,exponent_le hB hd]

/-- Normalize the base to −2 and cancel all common powers of three. -/
theorem reduce (hM : 10^9 ≤ M) (hk : (14 : ℝ)*K ≤ 1.3524*M)
    (hr : 1.354*(M : ℝ) < r) (hA : A ≠ 0) (hB : B ≠ 0)
    (hb : log |(B : ℝ)| < 0.00028*M) (ha : log |(A : ℝ)| < 0.0066*M)
    (h : (3 : ℤ)^r ∣ B*2^n - A) :
    ∃ A' B' : ℤ, A' ≠ 0 ∧ B' ≠ 0 ∧ ¬ (3 : ℤ) ∣ A' ∧ ¬ (3 : ℤ) ∣ B' ∧
      (3 : ℤ)^(14*K) ∣ B'*(-2)^n - A' ∧
      log (max |(A' : ℝ)| |(B' : ℝ)|) < 0.0066*M := by
  obtain ⟨b,hb',ub⟩ :=
    (Int.prime_three.finiteMultiplicity_iff_ne_zero.mpr hB).exists_eq_pow_mul_and_not_dvd
  have hs := precision hM hk hr hB hb (s := multiplicity (3 : ℤ) B) ⟨b,hb'⟩
  have signed : (3 : ℤ)^r ∣ B*(-2)^n - (-1)^n*A := by
    rw [neg_pow, ← mul_assoc, mul_comm B, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨a,ha',ua,congr⟩ :=
    cancel (by decide : ¬ (3 : ℤ) ∣ -2) signed hb' ub hs
  have an : a ≠ 0 := fun e => ua (e.symm ▸ dvd_zero _)
  have bn : b ≠ 0 := fun e => ub (e.symm ▸ dvd_zero _)
  refine ⟨a,b,an,bn,ua,ub,congr,?_⟩
  rcases le_total |(b : ℝ)| |(a : ℝ)| with he | he
  · rw [max_eq_left he]
    have nz : (-1 : ℤ)^n*A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hA
    have hl := log_dvd an nz (by rw [ha']; exact dvd_mul_left _ _)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul] at hl
    exact hl.trans_lt ha
  · rw [max_eq_right he]
    have hl := log_dvd bn hB (by rw [hb']; exact dvd_mul_left _ _)
    exact hl.trans_lt (hb.trans_le (by linarith only [Nat.cast_nonneg (α := ℝ) M]))

end CollatzConjecture.ChebReduce

namespace CollatzConjecture.ChebWidth

open Finset

private theorem sum_offset (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 + n * (((n : ℝ) - 1) / 2 - c) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The exact sum of squared first coordinates about the midpoint. -/
theorem rectangle (m n : ℕ) :
    12 * (∑ p : Fin m × Fin n, ((p.1.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2) =
      (m : ℝ) * n * ((m : ℝ) ^ 2 - 1) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) - ((m : ℝ) - 1) / 2) ^ 2),
    sum_offset]
  ring

private theorem rectangle_le (m n : ℕ) :
    12 * (∑ p : Fin m × Fin n, ((p.1.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2) ≤
      (m : ℝ) * n * (m : ℝ) ^ 2 := by
  rw [rectangle]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

/-- The full rectangle bounds the sum over any subset of columns. -/
theorem selected {ι : Type*} [Fintype ι] {m n : ℕ} (f : ι ↪ Fin m × Fin n) :
    12 * (∑ k, (((f k).1.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2) ≤
      (m : ℝ) * n * (m : ℝ) ^ 2 := by
  refine le_trans ?_ (rectangle_le m n)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_map univ f (fun p => ((p.1.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- Subtracting arbitrary centers does not change the difference between
two permutation sums. Cauchy–Schwarz bounds it by the two centered moments. -/
theorem permuted {ι : Type*} [Fintype ι] (x y : ι → ℝ) (σ τ : Equiv.Perm ι)
    (a b : ℝ) {A B : ℝ}
    (hx : 12 * (∑ k, (x k - a) ^ 2) ≤ A)
    (hy : 12 * (∑ k, (y k - b) ^ 2) ≤ B) :
    12 ^ 2 * ((∑ k, x k * y (σ k)) - ∑ k, x k * y (τ k)) ^ 2 ≤ 4 * A * B := by
  let X := fun k => x k - a
  let Y := fun k => y k - b
  let Z := fun k => Y (σ k) - Y (τ k)
  have hz : ∑ k, Z k = 0 := by
    dsimp [Z]
    rw [sum_sub_distrib, Equiv.sum_comp σ Y, Equiv.sum_comp τ Y, sub_self]
  have hcenter : (∑ k, x k * y (σ k)) - ∑ k, x k * y (τ k) = ∑ k, X k * Z k := by
    calc
      _ = ∑ k, x k * Z k := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        dsimp [Z, Y]
        ring
      _ = _ := by
        dsimp [X]
        simp_rw [sub_mul]
        rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  have hdiff : (∑ k, Z k ^ 2) ≤ 4 * ∑ k, Y k ^ 2 := by
    calc
      _ ≤ ∑ k, (2 * Y (σ k) ^ 2 + 2 * Y (τ k) ^ 2) := by
        refine sum_le_sum fun k _ => ?_
        dsimp [Z]
        nlinarith only [sq_nonneg (Y (σ k) + Y (τ k))]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp σ (fun k => Y k ^ 2),
          Equiv.sum_comp τ (fun k => Y k ^ 2)]
        ring
  have hz' : 12 * (∑ k, Z k ^ 2) ≤ 4 * B := by
    change 12 * (∑ k, Y k ^ 2) ≤ B at hy
    linarith only [hdiff, hy]
  have hX : 0 ≤ 12 * ∑ k, X k ^ 2 := by positivity
  rw [hcenter]
  calc
    _ ≤ 12 ^ 2 * ((∑ k, X k ^ 2) * ∑ k, Z k ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ X Z) (by norm_num)
    _ = (12 * ∑ k, X k ^ 2) * (12 * ∑ k, Z k ^ 2) := by ring
    _ ≤ A * (4 * B) := mul_le_mul hx hz' (by positivity) (hX.trans hx)
    _ = _ := by ring

variable {L K R S : ℕ}

/-- Squared width bound for the exponent of the first base. -/
theorem width (f : (Fin L × Fin K) ↪ Fin R × Fin S)
    (σ τ : Equiv.Perm (Fin L × Fin K)) :
    12 ^ 2 * ((∑ p, (p.1.val : ℝ) * (f (σ p)).1.val) -
      ∑ p, (p.1.val : ℝ) * (f (τ p)).1.val) ^ 2 ≤
      4 * ((L : ℝ) * K) * (L : ℝ) ^ 2 * ((R : ℝ) * S) * (R : ℝ) ^ 2 := by
  have h := permuted (fun p : Fin L × Fin K => (p.1.val : ℝ)) (fun p => ((f p).1.val : ℝ))
    σ τ (((L : ℝ) - 1) / 2) (((R : ℝ) - 1) / 2) (rectangle_le L K) (selected f)
  exact le_trans h (le_of_eq (by ring))

/-- Swapping the rectangle gives the exponent bound for the second base. -/
theorem width_snd (f : (Fin L × Fin K) ↪ Fin R × Fin S)
    (σ τ : Equiv.Perm (Fin L × Fin K)) :
    12 ^ 2 * ((∑ p, (p.1.val : ℝ) * (f (σ p)).2.val) -
      ∑ p, (p.1.val : ℝ) * (f (τ p)).2.val) ^ 2 ≤
      4 * ((L : ℝ) * K) * (L : ℝ) ^ 2 * ((R : ℝ) * S) * (S : ℝ) ^ 2 := by
  refine le_trans (width (f.trans (Equiv.prodComm _ _).toEmbedding) σ τ) ?_
  exact le_of_eq (by ring)

end CollatzConjecture.ChebWidth

/-!
# Chebyshev polynomials on a finite real interval

The substitution x ↦ (2/W)(x−W/2) maps [0,W] into [−1,1].
The normalization matches the leading term of the binomial polynomial.
-/

namespace CollatzConjecture.ChebInterval

open Polynomial Polynomial.Chebyshev

private noncomputable def linear (W : ℝ) : Polynomial ℝ :=
  C (2/W) * (X - C (W/2))

/-- The normalized interval polynomials, with the constant row fixed at one. -/
noncomputable def basis (W : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | d+1 => C (2*(W/4)^(d+1)/((d+1).factorial : ℝ)) *
      (T ℝ (↑(d+1 : ℕ) : ℤ)).comp (linear W)

theorem spec {W : ℝ} (hW : 0 < W) (d : ℕ) :
    (basis W d).natDegree = d ∧ (basis W d).leadingCoeff = 1 / (d.factorial : ℝ) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ W →
      |(basis W d).eval t| ≤ 2*(W/4)^d/(d.factorial : ℝ) := by
  cases d with
  | zero => norm_num [basis]
  | succ d =>
    have degree : (linear W).natDegree = 1 := by
      unfold linear
      rw [natDegree_C_mul (by positivity), natDegree_X_sub_C]
    have lead : (linear W).leadingCoeff = 2/W := by
      unfold linear
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
    have fact : 0 < ((d+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have pos : 0 < 2*(W/4)^(d+1)/((d+1).factorial : ℝ) := by positivity
    rw [basis]
    refine ⟨?_, ?_, ?_⟩
    · rw [natDegree_C_mul pos.ne', natDegree_comp, natDegree_T, degree, mul_one]
      exact Int.natAbs_natCast (d+1)
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega : (linear W).natDegree ≠ 0),
          leadingCoeff_T, natDegree_T, lead]
      simp only [Int.natAbs_natCast, Nat.add_sub_cancel]
      have scale : W/4 * 2 * (2/W) = 1 := by field_simp; ring
      calc
        _ = (W/4 * 2 * (2/W))^(d+1)/((d+1).factorial : ℝ) := by
          rw [mul_pow, mul_pow, pow_succ (2:ℝ) d]
          ring
        _ = _ := by rw [scale, one_pow]
    · intro t ht htw
      have inside : |(linear W).eval t| ≤ 1 := by
        rw [linear, eval_mul, eval_C, eval_sub, eval_X, eval_C,
            div_mul_eq_mul_div, abs_div, abs_of_pos hW, div_le_iff₀ hW, one_mul]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos pos]
      exact mul_le_of_le_one_right pos.le (abs_eval_T_real_le_one _ inside)

theorem interval {W : ℝ} (hW : 0 < W) (d : ℕ) :
    ∃ q : Polynomial ℝ, q.natDegree = d ∧ q.leadingCoeff = 1 / (d.factorial : ℝ) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ W → |q.eval t| ≤ 2*(W/4)^d/(d.factorial : ℝ) :=
  ⟨basis W d, spec hW d⟩

end CollatzConjecture.ChebInterval

/-!
# Changing polynomial rows in an evaluation determinant

Express each row in the monomial basis. The coefficient matrix is lower
triangular. The same change of basis acts on each block because the factors
within a block depend only on the column.
-/
namespace CollatzConjecture.ChebChange

open Polynomial
open scoped Kronecker

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

section Ring
variable [CommRing R]

/-- Factor an evaluation determinant through the monomial rows.
The degree bounds need not be attained. -/
theorem det_factor (p : Fin K → Polynomial R) (hp : ∀ d, (p d).natDegree ≤ d.val)
    (t : ι × Fin K → R) (z : ι → ι × Fin K → R) :
    (Matrix.of fun i j : ι × Fin K => (p i.2).eval (t j) * z i.1 j).det =
      (∏ d, (p d).coeff d.val) ^ Fintype.card ι *
        (Matrix.of fun i j : ι × Fin K => (t j) ^ i.2.val * z i.1 j).det := by
  let A : Matrix (Fin K) (Fin K) R := Matrix.of fun i j => (p i).coeff j.val
  have lower : A.IsLowerTriangular := by
    intro i j hij
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp i) (show i.val < j.val from hij))
  have fact :
      (Matrix.of fun i j : ι × Fin K => (p i.2).eval (t j) * z i.1 j) =
      ((1 : Matrix ι ι R) ⊗ₖ A) *
        (Matrix.of fun i j : ι × Fin K => (t j) ^ i.2.val * z i.1 j) := by
    ext ⟨a,d⟩ j
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
      rw [eval_eq_sum_range' ((hp d).trans_lt d.isLt), ← Fin.sum_univ_eq_sum_range,
          Finset.sum_mul]
      simp only [A, Matrix.of_apply, mul_assoc]
    · intro c _ hca
      simp [Ne.symm hca]
    · simp
  rw [fact, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
      Matrix.det_of_isLowerTriangular A lower]
  rfl

/-- Matching leading terms give the same determinant over any commutative ring. -/
theorem det_eq (q p : Fin K → Polynomial R)
    (hq : ∀ d, (q d).natDegree = d.val) (hp : ∀ d, (p d).natDegree = d.val)
    (hl : ∀ d, (q d).leadingCoeff = (p d).leadingCoeff)
    (t : ι × Fin K → R) (z : ι → ι × Fin K → R) :
    (Matrix.of fun i j : ι × Fin K => (q i.2).eval (t j) * z i.1 j).det =
      (Matrix.of fun i j : ι × Fin K => (p i.2).eval (t j) * z i.1 j).det := by
  have diag (d : Fin K) : (q d).coeff d.val = (p d).coeff d.val := by
    simpa only [leadingCoeff, hq, hp] using hl d
  rw [det_factor q (fun d => (hq d).le), det_factor p (fun d => (hp d).le)]
  simp_rw [diag]

/-- The same identity for families indexed by all natural numbers. -/
theorem det_nat (q p : ℕ → Polynomial R)
    (hq : ∀ d, (q d).natDegree = d) (hp : ∀ d, (p d).natDegree = d)
    (hl : ∀ d, (q d).leadingCoeff = (p d).leadingCoeff)
    (t : ι × Fin K → R) (z : ι → ι × Fin K → R) :
    (Matrix.of fun i j : ι × Fin K => (q i.2.val).eval (t j) * z i.1 j).det =
      (Matrix.of fun i j : ι × Fin K => (p i.2.val).eval (t j) * z i.1 j).det :=
  det_eq (fun d => q d.val) (fun d => p d.val)
    (fun d => hq d.val) (fun d => hp d.val) (fun d => hl d.val) t z

end Ring

/-- The scaled falling factorial represents the binomial coefficient. -/
noncomputable def binom (F : Type*) [Field F] (d : ℕ) : Polynomial F :=
  C (1 / (d.factorial : F)) * descPochhammer F d

theorem binom_spec (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    (binom F d).natDegree = d ∧ (binom F d).leadingCoeff = 1 / (d.factorial : F) ∧
      ∀ n : ℕ, (binom F d).eval (n : F) = (n.choose d : F) := by
  have h : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  unfold binom
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_C_mul (one_div_ne_zero h), descPochhammer_natDegree]
  · rw [leadingCoeff_mul, leadingCoeff_C, (monic_descPochhammer F d).leadingCoeff, mul_one]
  · intro n
    rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
    ring

/-- Replace all binomial entries by their normalized Chebyshev counterparts. -/
theorem cheb_choose {W : ℝ} (hW : 0 < W)
    (t : ι × Fin K → ℕ) (z : ι → ι × Fin K → ℝ) :
    (Matrix.of fun i j : ι × Fin K =>
      (ChebInterval.basis W i.2.val).eval (t j : ℝ) * z i.1 j).det =
    (Matrix.of fun i j : ι × Fin K =>
      ((t j).choose i.2.val : ℝ) * z i.1 j).det := by
  have h := det_nat (ChebInterval.basis W) (binom ℝ)
    (fun d => (ChebInterval.spec hW d).1) (fun d => (binom_spec ℝ d).1)
    (fun d => (ChebInterval.spec hW d).2.1.trans (binom_spec ℝ d).2.1.symm)
    (fun j => (t j : ℝ)) z
  simpa only [(binom_spec ℝ _).2.2] using h

end CollatzConjecture.ChebChange

/-!
# The translated polynomial determinant for the cap 1.36 argument

A rectangle of rational samples detects every nonzero family of
polynomials of bounded degree, weighted by powers of (-2)^i v^j.
Zero members of the family are replaced by the constant one in the
determinant and masked in the kernel vector.
-/

namespace CollatzConjecture.ChebRank

open Polynomial Matrix Finset

variable {K L R S T n : ℕ}

/-- The columns are indexed by the exponents ℓ and the rows by translations a. -/
noncomputable def translate (Q : Fin L → ℚ[X]) : Matrix (Fin L) (Fin L) ℚ[X] :=
  Matrix.of fun a ℓ => taylor (a.val : ℚ) (Q ℓ) * C (((-2 : ℚ) ^ ℓ.val) ^ a.val)

private theorem scale_ne (a ℓ : Fin L) : ((-2 : ℚ) ^ ℓ.val) ^ a.val ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ (by norm_num))

private theorem term_degree (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0)
    (σ : Equiv.Perm (Fin L)) :
    (∏ ℓ, translate Q (σ ℓ) ℓ).natDegree = ∑ ℓ, (Q ℓ).natDegree := by
  rw [natDegree_prod]
  · exact sum_congr rfl fun ℓ _ => by
      rw [translate, of_apply, natDegree_mul_C (scale_ne (σ ℓ) ℓ), natDegree_taylor]
  · intro ℓ _
    rw [translate, of_apply]
    exact mul_ne_zero ((taylor_eq_zero _ _).not.mpr (nz ℓ))
      (C_ne_zero.mpr (scale_ne (σ ℓ) ℓ))

/-- The degree bound uses the sum of the individual polynomial degrees. -/
theorem translate_degree (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0) :
    (translate Q).det.natDegree ≤ ∑ ℓ, (Q ℓ).natDegree := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, term_degree Q nz]
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg, term_degree Q nz]

/-- The highest candidate coefficient is a Vandermonde determinant
times the product of the leading coefficients. -/
theorem translate_coeff (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0) :
    (translate Q).det.coeff (∑ ℓ, (Q ℓ).natDegree) =
      (∏ ℓ, (Q ℓ).leadingCoeff) *
        (vandermonde fun ℓ : Fin L => (-2 : ℚ) ^ ℓ.val).det := by
  rw [← det_transpose (vandermonde _), ← det_mul_row, det_apply, det_apply, finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  have h : (∏ ℓ, translate Q (σ ℓ) ℓ).coeff (∑ ℓ, (Q ℓ).natDegree) =
      ∏ ℓ, (Q ℓ).leadingCoeff * ((-2 : ℚ) ^ ℓ.val) ^ (σ ℓ).val := by
    rw [← term_degree Q nz σ, coeff_natDegree, leadingCoeff_prod]
    simp only [translate, of_apply, leadingCoeff_mul, leadingCoeff_taylor, leadingCoeff_C]
  simp only [of_apply, transpose_apply, vandermonde_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul, h]
  · simp only [hs, Units.neg_smul, one_smul, coeff_neg, h]

theorem neg_two_injective :
    Function.Injective fun ℓ : Fin L => (-2 : ℚ) ^ ℓ.val := by
  intro i j h
  apply Fin.ext
  apply (pow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  simpa [abs_pow] using congrArg abs h

theorem translate_ne (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0) :
    (translate Q).det ≠ 0 := by
  have h := translate_coeff Q nz
  have hn : (∏ ℓ, (Q ℓ).leadingCoeff) ≠ 0 :=
    prod_ne_zero_iff.mpr fun ℓ _ => leadingCoeff_ne_zero.mpr (nz ℓ)
  intro hz
  rw [hz, coeff_zero] at h
  exact (mul_ne_zero hn (det_vandermonde_ne_zero_iff.mpr neg_two_injective)) h.symm

/-- The sample points on the shorter rectangle are distinct. -/
theorem sample_injective (hn : T ≤ n) :
    Function.Injective fun ij : Fin T × Fin S =>
      ((ij.1.val + n * ij.2.val : ℕ) : ℚ) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  change ((i.val + n * j.val : ℕ) : ℚ) = ((a.val + n * b.val : ℕ) : ℚ) at h
  have h' := Nat.cast_injective (R := ℚ) h
  have div (x : Fin T) (y : Fin S) : (x.val + n * y.val) / n = y.val := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm y.val n]
      omega
    · rw [Nat.add_mul, Nat.mul_comm y.val n, one_mul]
      omega
  have eq : j.val = b.val := by rw [← div i j, h', div a b]
  rw [eq] at h'
  exact Prod.ext (Fin.ext (Nat.add_right_cancel h')) (Fin.ext eq)

/-- Nonzero translated determinant at some sample of the shorter rectangle. -/
theorem exists_regular (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0)
    (deg : ∀ ℓ, (Q ℓ).natDegree < K) (hl : 0 < L)
    (hn : T ≤ n) (size : K * L ≤ T * S) :
    ∃ i : Fin T, ∃ j : Fin S, ((evalRingHom ((i.val + n*j.val : ℕ) : ℚ)).mapMatrix
      (translate Q)).det ≠ 0 := by
  by_contra! h
  apply translate_ne Q nz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (sample_injective (S := S) hn)
  · rintro ⟨i,j⟩
    simpa only [← RingHom.map_det, coe_evalRingHom] using h i j
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hs : (∑ ℓ, (Q ℓ).natDegree) < ∑ _ : Fin L, K :=
      sum_lt_sum_of_nonempty ⟨⟨0,hl⟩, mem_univ _⟩ fun ℓ _ => deg ℓ
    simpa [mul_comm] using (lt_of_le_of_lt (translate_degree Q nz) hs).trans_le
      (show (∑ _ : Fin L, K) ≤ T * S by simpa [mul_comm] using size)

/-- A vanishing relation on all translates gives a kernel vector. -/
theorem kernel (Q : Fin L → ℚ[X]) (c : Fin L → ℚ) (v : ℚ)
    (i j n : ℕ)
    (zero : ∀ a : Fin L, ∑ ℓ : Fin L,
        (Q ℓ).eval ((i + a.val + n*j : ℕ) : ℚ) * c ℓ *
          ((-2 : ℚ) ^ (i + a.val) * v ^ j) ^ ℓ.val = 0) :
    ((evalRingHom ((i + n*j : ℕ) : ℚ)).mapMatrix (translate Q)) *ᵥ
      (fun ℓ => c ℓ * ((-2 : ℚ) ^ i * v ^ j) ^ ℓ.val) = 0 := by
  funext a
  rw [Pi.zero_apply, ← zero a, mulVec, dotProduct]
  refine sum_congr rfl fun ℓ _ => ?_
  change (evalRingHom ((i+n*j : ℕ) : ℚ) ((translate Q) a ℓ)) * _ = _
  rw [coe_evalRingHom, translate, of_apply, eval_mul, taylor_eval, eval_C]
  rw [show ((i + n*j : ℕ) : ℚ) + (a.val : ℚ) = ((i + a.val + n*j : ℕ) : ℚ) by
    push_cast; ring]
  rw [pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm ℓ.val a.val, pow_mul]
  ring

/-- A polynomial family of degrees below K vanishing on the rectangle is zero.
The result permits T = n, any larger R, and v = 1. -/
theorem rectangle (Q : Fin L → ℚ[X]) (deg : ∀ ℓ, (Q ℓ).natDegree < K)
    {v : ℚ} (hv : v ≠ 0) (hn : T ≤ n) (width : T + L ≤ R + 1)
    (size : K * L ≤ T * S)
    (zero : ∀ i < R, ∀ j < S, ∑ ℓ : Fin L,
        (Q ℓ).eval ((i + n*j : ℕ) : ℚ) * ((-2 : ℚ) ^ i * v ^ j) ^ ℓ.val = 0) :
    ∀ ℓ, Q ℓ = 0 := by
  classical
  intro b
  by_contra hb
  let P : Fin L → ℚ[X] := fun ℓ => if Q ℓ = 0 then 1 else Q ℓ
  let c : Fin L → ℚ := fun ℓ => if Q ℓ = 0 then 0 else 1
  have nz : ∀ ℓ, P ℓ ≠ 0 := by
    intro ℓ
    by_cases h : Q ℓ = 0 <;> simp [P,h]
  have hd : ∀ ℓ, (P ℓ).natDegree < K := by
    intro ℓ
    by_cases h : Q ℓ = 0 <;> simpa [P,h] using deg ℓ
  obtain ⟨i,j,hdet⟩ := exists_regular P nz hd (Nat.zero_lt_of_lt b.isLt) hn size
  have van : ∀ a : Fin L, ∑ ℓ : Fin L,
      (P ℓ).eval ((i.val + a.val + n*j.val : ℕ) : ℚ) * c ℓ *
        ((-2 : ℚ) ^ (i.val + a.val) * v ^ j.val) ^ ℓ.val = 0 := by
    intro a
    rw [← zero (i.val + a.val) (by omega) j.val j.isLt]
    refine sum_congr rfl fun ℓ _ => ?_
    by_cases he : Q ℓ = 0 <;> simp [P,c,he]
  have ker := eq_zero_of_mulVec_eq_zero hdet (kernel P c v i.val j.val n van)
  have hb' := congrFun ker b
  have hne := pow_ne_zero b.val (mul_ne_zero
    (pow_ne_zero i.val (show (-2 : ℚ) ≠ 0 by norm_num)) (pow_ne_zero j.val hv))
  exact hne (by simpa [c,hb] using hb')

/-- A rational combination of binomial polynomials. -/
noncomputable def combination (c : Fin K → ℚ) : ℚ[X] :=
  ∑ d, C (c d) * ChebChange.binom ℚ d.val

theorem combination_degree (c : Fin K → ℚ) (hk : 0 < K) :
    (combination c).natDegree < K := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (show K - 1 < K by omega)
  intro d _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [(ChebChange.binom_spec ℚ d.val).1]
  omega

theorem combination_eval (c : Fin K → ℚ) (t : ℕ) :
    (combination c).eval (t : ℚ) = ∑ d, c d * (t.choose d.val : ℚ) := by
  rw [combination, eval_finsetSum]
  exact sum_congr rfl fun d _ => by
    rw [eval_mul, eval_C, (ChebChange.binom_spec ℚ d.val).2.2]

/-- Evaluation at 0,…,K−1 is triangular with diagonal entries 1. -/
theorem combination_zero (c : Fin K → ℚ) (h : combination c = 0) : ∀ d, c d = 0 := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have eq := combination_eval c d.val
    rw [h, eval_zero, sum_eq_single_of_mem d (mem_univ _)] at eq
    · simpa using eq.symm
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [ih j hlt, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (show d.val < j.val from hgt), Nat.cast_zero, mul_zero]

/-- The full rectangle, with rows (ℓ,d) and columns (i,j). -/
noncomputable def samples (K L R S n : ℕ) (v : ℚ) :
    Matrix (Fin L × Fin K) (Fin R × Fin S) ℚ :=
  Matrix.of fun r p => ((p.1.val + n*p.2.val).choose r.2.val : ℚ) *
    ((-2 : ℚ)^p.1.val * v^p.2.val)^r.1.val

theorem independent {v : ℚ} (hv : v ≠ 0) (hn : T ≤ n) (width : T + L ≤ R + 1)
    (size : K * L ≤ T * S) :
    LinearIndependent ℚ (samples K L R S n v).row := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨b,d⟩
  let Q (ℓ : Fin L) := combination fun t => c (ℓ,t)
  have hd (ℓ : Fin L) : (Q ℓ).natDegree < K :=
    combination_degree _ (Nat.zero_lt_of_lt d.isLt)
  have hz : ∀ i < R, ∀ j < S, ∑ ℓ : Fin L,
      (Q ℓ).eval ((i + n*j : ℕ) : ℚ) * ((-2 : ℚ) ^ i * v ^ j) ^ ℓ.val = 0 := by
    intro i hi j hj
    have he := congrFun hc (⟨i,hi⟩, ⟨j,hj⟩)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Pi.zero_apply] at he
    simpa only [Q, combination_eval, sum_mul, samples, row_def, of_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc] using he
  exact combination_zero (fun t => c (b,t)) (rectangle Q hd hv hn width size hz b) d

/-- Select a nonsingular square minor by taking a basis among the columns. -/
theorem minor_of_independent {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℚ) (h : LinearIndependent ℚ A.row) :
    ∃ f : I → J, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' ℚ A.col
  let _ := Fintype.ofInjective a ha
  have card : Fintype.card I = Fintype.card κ := by
    rw [← finrank_span_eq_card h, ← finrank_span_eq_card hli, hspan,
      ← A.rank_eq_finrank_span_row, ← A.rank_eq_finrank_span_cols]
  let e := Fintype.equivOfCardEq card
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  apply nonsingular_iff_det_ne_zero.mp
  apply linearIndependent_col_iff.mp
  exact hli.comp e e.injective

/-- The binomial matrix has an injective choice of KL columns whose
square minor has nonzero determinant, even when v=1. -/
theorem minor {v : ℚ} (hv : v ≠ 0) (hn : T ≤ n) (width : T + L ≤ R + 1)
    (size : K * L ≤ T * S) :
    ∃ f : Fin L × Fin K → Fin R × Fin S, Function.Injective f ∧
      (Matrix.of fun r s : Fin L × Fin K =>
        (((f s).1.val + n*(f s).2.val).choose r.2.val : ℚ) *
          ((-2 : ℚ)^(f s).1.val * v^(f s).2.val)^r.1.val).det ≠ 0 :=
  minor_of_independent _ (independent hv hn width size)

end CollatzConjecture.ChebRank

/-!
# Clearing the denominators of the selected interpolation minor

Each column of the rational matrix receives a power of B large enough
for every exponent in that column. This gives the integer entries used
in ChebDivisor.cleared.
-/
namespace CollatzConjecture.ChebNonzero

open Matrix

variable {K L R S T n : ℕ} {A B : ℤ}

/-- The column indexed by b is scaled by B^(j b * (L−1)). -/
def clearedMatrix (n : ℕ) (A B : ℤ) (f : Fin L × Fin K → Fin R × Fin S) :
    Matrix (Fin L × Fin K) (Fin L × Fin K) ℤ :=
  Matrix.of fun a b =>
    (((f b).1.val + n * (f b).2.val).choose a.2.val : ℤ) *
      ((-2 : ℤ) ^ (f b).1.val * A ^ (f b).2.val) ^ a.1.val *
      B ^ ((f b).2.val * (L - 1) - (f b).2.val * a.1.val)

/-- The denominator exponent may depend on the column. -/
theorem entry {u x y z : ℚ} {i j l D : ℕ} (hy : y ≠ 0) (hd : j * l ≤ D) :
    z * (u ^ i * x ^ j) ^ l * y ^ (D - j*l) =
      y ^ D * (z * (u ^ i * (x/y) ^ j) ^ l) := by
  have hp : y ^ D = y ^ (D - j*l) * y ^ (j*l) := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hp, div_pow, ← mul_div_assoc, div_pow, ← pow_mul]
  field_simp

/-- Identity over the rationals before applying the nonvanishing result. -/
theorem det_cast (n : ℕ) (A : ℤ) (hB : B ≠ 0)
    (f : Fin L × Fin K → Fin R × Fin S) :
    ((clearedMatrix n A B f).det : ℚ) =
      (∏ b, (B : ℚ) ^ ((f b).2.val * (L - 1))) *
      ((ChebRank.samples K L R S n ((A : ℚ) / (B : ℚ))).submatrix id f).det := by
  change (Int.castRingHom ℚ) (clearedMatrix n A B f).det = _
  rw [RingHom.map_det, ← det_mul_row]
  congr 1
  ext a b
  change (((clearedMatrix n A B f) a b : ℤ) : ℚ) = _
  simp only [clearedMatrix, ChebRank.samples, submatrix_apply, id_eq, of_apply,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
  exact entry (Int.cast_ne_zero.mpr hB) (Nat.mul_le_mul_left _ (by omega))

/-- An injective choice of columns yields a nonzero integer determinant. -/
theorem nonzero (hA : A ≠ 0) (hB : B ≠ 0)
    (hn : T ≤ n) (width : T + L ≤ R + 1) (size : K * L ≤ T * S) :
    ∃ f : Fin L × Fin K → Fin R × Fin S,
      Function.Injective f ∧ (clearedMatrix n A B f).det ≠ 0 := by
  have hb : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hv : (A : ℚ) / (B : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hA) hb
  obtain ⟨f, hf, hdet⟩ := ChebRank.minor hv hn width size
  refine ⟨f, hf, ?_⟩
  apply (Int.cast_ne_zero (α := ℚ)).mp
  rw [det_cast n A hB f]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hb) hdet

end CollatzConjecture.ChebNonzero

/-!
# Archimedean estimate for a weighted binomial determinant

The determinant is unchanged under the Chebyshev substitution for each
fixed exponent. Transposition in the Leibniz formula lets a permutation
assign a column to each row. Thus a single common bound on the power
products works for the transformed expansion.
-/

namespace CollatzConjecture.ChebBound

open Finset

/-- A bound on each unsigned permutation product gives the factorial estimate. -/
theorem det_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {G : ℝ} (h : ∀ σ : Equiv.Perm ι, |∏ r, A r (σ r)| ≤ G) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℝ) * G := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← Fintype.card_perm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [abs_mul, abs_unit_intCast, one_mul]
  exact h σ

variable {L K : ℕ} {W F : ℝ}

/-- The weight may depend on the row block and the selected column. -/
theorem weighted (hW : 0 < W) (t : Fin L × Fin K → ℕ)
    (ht : ∀ c, (t c : ℝ) ≤ W) (z : Fin L → Fin L × Fin K → ℝ)
    (hF : ∀ σ : Equiv.Perm (Fin L × Fin K), |∏ r, z r.1 (σ r)| ≤ F) :
    |(Matrix.of fun r c : Fin L × Fin K => ((t c).choose r.2.val : ℝ) * z r.1 c).det| ≤
      ((L*K).factorial : ℝ) *
        (∏ r : Fin L × Fin K, 2*(W/4)^r.2.val/(r.2.val.factorial : ℝ)) * F := by
  have size : Fintype.card (Fin L × Fin K) = L*K := by simp
  rw [← ChebChange.cheb_choose hW t z, mul_assoc, ← size]
  apply det_abs_le
  intro σ
  simp only [Matrix.of_apply]
  rw [prod_mul_distrib, abs_mul]
  refine mul_le_mul ?_ (hF σ) (abs_nonneg _) (prod_nonneg (fun _ _ => by positivity))
  rw [abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  exact fun r _ => (ChebInterval.spec hW r.2.val).2.2 _ (Nat.cast_nonneg _) (ht (σ r))

/-- Collect the two exponents assigned by a permutation. -/
theorem powers {R : Type*} [CommMonoid R] (i j : Fin L × Fin K → ℕ)
    (x y : R) (σ : Equiv.Perm (Fin L × Fin K)) :
    (∏ r, (x ^ i (σ r) * y ^ j (σ r)) ^ r.1.val) =
      x ^ (∑ r, r.1.val * i (σ r)) * y ^ (∑ r, r.1.val * j (σ r)) := by
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (i (σ r)), Nat.mul_comm (j (σ r))]

/-- Chebyshev interval bound with a common estimate on the power products. -/
theorem bound (hW : 0 < W) (i j t : Fin L × Fin K → ℕ)
    (ht : ∀ c, (t c : ℝ) ≤ W) (x y : ℝ)
    (hF : ∀ σ : Equiv.Perm (Fin L × Fin K),
      |x ^ (∑ r, r.1.val * i (σ r)) * y ^ (∑ r, r.1.val * j (σ r))| ≤ F) :
    |(Matrix.of fun r c : Fin L × Fin K =>
        ((t c).choose r.2.val : ℝ) * (x ^ i c * y ^ j c) ^ r.1.val).det| ≤
      ((L*K).factorial : ℝ) *
        (∏ r : Fin L × Fin K, 2*(W/4)^r.2.val/(r.2.val.factorial : ℝ)) * F := by
  refine weighted hW t ht (fun ℓ c => (x ^ i c * y ^ j c) ^ ℓ.val) ?_
  intro σ
  rw [powers]
  exact hF σ

end CollatzConjecture.ChebBound

/-!
# Common powers in the cleared interpolation determinant

The column scaling gives a fixed total exponent D before cancellation.
Every permutation assigns J of those powers to the numerator. The
remaining D−J powers stay on the denominator base in the integer matrix.
-/

namespace CollatzConjecture.ChebFactors

open Finset ChebNonzero

variable {L K R S : ℕ}

def I (f : Fin L × Fin K → Fin R × Fin S) (σ : Equiv.Perm (Fin L × Fin K)) : ℕ :=
  ∑ r, r.1.val * (f (σ r)).1.val

def J (f : Fin L × Fin K → Fin R × Fin S) (σ : Equiv.Perm (Fin L × Fin K)) : ℕ :=
  ∑ r, r.1.val * (f (σ r)).2.val

def D (f : Fin L × Fin K → Fin R × Fin S) : ℕ :=
  ∑ b, (f b).2.val * (L-1)

/-- No column uses more powers of the numerator than its clearing exponent. -/
theorem complement (f : Fin L × Fin K → Fin R × Fin S) (σ : Equiv.Perm (Fin L × Fin K)) :
    (∑ r, ((f (σ r)).2.val * (L-1) - (f (σ r)).2.val * r.1.val)) + J f σ = D f := by
  rw [J, ← sum_add_distrib]
  calc
    _ = ∑ r, (f (σ r)).2.val * (L-1) := by
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.mul_comm r.1.val, Nat.sub_add_cancel (Nat.mul_le_mul_left _ (by omega))]
    _ = D f := Equiv.sum_comp σ (fun b => (f b).2.val * (L-1))

theorem bounded (f : Fin L × Fin K → Fin R × Fin S) (σ : Equiv.Perm (Fin L × Fin K)) :
    J f σ ≤ D f := by
  rw [← complement f σ]
  exact Nat.le_add_left _ _

/-- The same collection of powers works before and after changing scalars. -/
theorem weight_product_eq {α : Type*} [CommMonoid α] (u a b : α)
    (f : Fin L × Fin K → Fin R × Fin S) (σ : Equiv.Perm (Fin L × Fin K)) :
    (∏ r, (u ^ (f (σ r)).1.val * a ^ (f (σ r)).2.val) ^ r.1.val *
      b ^ ((f (σ r)).2.val * (L-1) - (f (σ r)).2.val * r.1.val)) =
      u ^ I f σ * a ^ J f σ * b ^ (D f - J f σ) := by
  rw [prod_mul_distrib, ChebBound.powers (fun c => (f c).1.val)
      (fun c => (f c).2.val) u a σ, prod_pow_eq_pow_sum,
      ← complement f σ, Nat.add_sub_cancel]
  rfl

theorem weight_product (A B : ℤ) (f : Fin L × Fin K → Fin R × Fin S)
    (σ : Equiv.Perm (Fin L × Fin K)) :
    (∏ r, ((-2 : ℤ) ^ (f (σ r)).1.val * A ^ (f (σ r)).2.val) ^ r.1.val *
      B ^ ((f (σ r)).2.val * (L-1) - (f (σ r)).2.val * r.1.val)) =
      (-2 : ℤ) ^ I f σ * A ^ J f σ * B ^ (D f - J f σ) :=
  weight_product_eq (-2) A B f σ

/-- A common integer divisor of all permutation terms divides the determinant,
including when some binomial factors vanish. -/
theorem divides (n : ℕ) (A B : ℤ) (f : Fin L × Fin K → Fin R × Fin S)
    {i0 j0 j1 : ℕ}
    (h : ∀ σ, i0 ≤ I f σ ∧ j0 ≤ J f σ ∧ J f σ ≤ j1) (hj : j1 ≤ D f) :
    (-2 : ℤ) ^ i0 * A ^ j0 * B ^ (D f - j1) ∣ (clearedMatrix n A B f).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  simp only [Matrix.transpose_apply, clearedMatrix, Matrix.of_apply, mul_assoc]
  rw [← mul_assoc, prod_mul_distrib, weight_product]
  obtain ⟨hi, h0, h1⟩ := h σ
  have sub : D f - j1 ≤ D f - J f σ := by omega
  exact dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow (-2 : ℤ) hi)
    (pow_dvd_pow A h0)) (pow_dvd_pow B sub)) _

end CollatzConjecture.ChebFactors

namespace CollatzConjecture.ChebRanges

open Finset ChebFactors

private theorem unsquare {N M L T x : ℝ} (hn : 10 ^ 9 ≤ N) (hm : M ≤ N + 154)
    (hl : 0 ≤ L) (ht : 0 ≤ T)
    (h : 12 ^ 2 * x ^ 2 ≤ 4 * N * L ^ 2 * M * T ^ 2) :
    2 * x ≤ 0.33334 * N * L * T := by
  have hn' : 0 ≤ N := by linarith only [hn]
  have hm' : M ≤ 9 * 0.33334 ^ 2 * N := by linarith only [hn, hm]
  have hprod := mul_le_mul_of_nonneg_left hm' (show 0 ≤ N * L ^ 2 * T ^ 2 by positivity)
  exact le_of_sq_le_sq (by linarith only [h, hprod]) (by positivity)

/-- The extreme powers occur among the permutations of the selected columns.
All permutations count, including those contributing zero to the determinant. -/
theorem extremes {L K R S : ℕ} (f : Fin L × Fin K → Fin R × Fin S)
    (hf : Function.Injective f) (hn : 10 ^ 9 ≤ L * K) (hm : R * S ≤ L * K + 154) :
    ∃ i0 i1 j0 j1 : ℕ,
      (∀ σ, i0 ≤ I f σ ∧ I f σ ≤ i1 ∧ j0 ≤ J f σ ∧ J f σ ≤ j1) ∧
      j1 ≤ D f ∧
      2 * ((i1 - i0 : ℕ) : ℝ) ≤ 0.33334 * (L * K : ℝ) * L * R ∧
      2 * ((j1 - j0 : ℕ) : ℝ) ≤ 0.33334 * (L * K : ℝ) * L * S := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ (I f) univ_nonempty
  obtain ⟨b, hb', hb⟩ := exists_max_image univ (I f) univ_nonempty
  obtain ⟨c, _, hc⟩ := exists_min_image univ (J f) univ_nonempty
  obtain ⟨d, hd', hd⟩ := exists_max_image univ (J f) univ_nonempty
  have hN : 10 ^ 9 ≤ (L * K : ℝ) := by exact_mod_cast hn
  have hM : (R * S : ℝ) ≤ (L * K : ℝ) + 154 := by exact_mod_cast hm
  refine ⟨I f a, I f b, J f c, J f d, ?_, bounded f d, ?_, ?_⟩
  · exact fun σ => ⟨ha σ (mem_univ σ), hb σ (mem_univ σ),
      hc σ (mem_univ σ), hd σ (mem_univ σ)⟩
  · rw [Nat.cast_sub (ha b hb')]
    apply unsquare hN hM (Nat.cast_nonneg L) (Nat.cast_nonneg R)
    simp only [I, Nat.cast_sum, Nat.cast_mul]
    exact ChebWidth.width ⟨f, hf⟩ b a
  · rw [Nat.cast_sub (hc d hd')]
    apply unsquare hN hM (Nat.cast_nonneg L) (Nat.cast_nonneg S)
    simp only [J, Nat.cast_sum, Nat.cast_mul]
    exact ChebWidth.width_snd ⟨f, hf⟩ d c

end CollatzConjecture.ChebRanges

namespace CollatzConjecture.ChebExpand

open Finset

variable {R : Type*} [CommRing R]

/-- The coefficient of the row whose entries are `t.choose a`. -/
def coeff (z : R) (d a : ℕ) : R :=
  (a.choose d : R) * z ^ d * (z - 1) ^ (a - d)

/-- Finite binomial expansion, valid also for `t < d`. -/
theorem expand (z : R) (t d : ℕ) :
    (t.choose d : R) * z ^ t =
      ∑ a ∈ range (t + 1), (t.choose a : R) * (a.choose d : R) *
        z ^ d * (z - 1) ^ (a - d) := by
  let f : ℕ → R := fun a =>
    (t.choose a : R) * (a.choose d : R) * z ^ d * (z - 1) ^ (a - d)
  have low (a : ℕ) (ha : a < d) : f a = 0 := by
    simp [f, Nat.choose_eq_zero_of_lt ha]
  change _ = ∑ a ∈ range (t + 1), f a
  by_cases h : d ≤ t
  · have hzero : ∑ a ∈ range d, f a = 0 :=
      sum_eq_zero (fun a ha => low a (mem_range.mp ha))
    have hb : z ^ (t - d) =
        ∑ j ∈ range (t - d + 1), (z - 1) ^ j * ((t - d).choose j : R) := by
      simpa using add_pow (z - 1) (1 : R) (t - d)
    rw [show t + 1 = d + (t - d + 1) by omega, sum_range_add, hzero, zero_add]
    calc
      _ = (t.choose d : R) * z ^ d * z ^ (t - d) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]
      _ = _ := by
        rw [hb, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp [f]
        rw [← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right d j),
          Nat.cast_mul, Nat.add_sub_cancel_left]
        ring
  · rw [Nat.choose_eq_zero_of_lt (show t < d by omega), Nat.cast_zero, zero_mul]
    exact (sum_eq_zero fun a ha => low a (by have := mem_range.mp ha; omega)).symm

/-- All columns in the rectangle can use the same upper limit `W`. -/
theorem expand_to (z : R) {t W : ℕ} (ht : t ≤ W) (d : ℕ) :
    (t.choose d : R) * z ^ t =
      ∑ a ∈ range (W + 1), coeff z d a * (t.choose a : R) := by
  rw [expand]
  calc
    _ = ∑ a ∈ range (t + 1), coeff z d a * (t.choose a : R) := by
      refine sum_congr rfl fun a _ => ?_
      unfold coeff
      ring
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_succ ht)) fun a _ hn => ?_
      have := mt mem_range.mpr hn
      simp [Nat.choose_eq_zero_of_lt (show t < a by omega)]

theorem coeff_dvd {z : ℤ} (hz : (3 : ℤ) ∣ z - 1) (d a : ℕ) :
    (3 : ℤ) ^ (a - d) ∣ coeff z d a :=
  dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz _) _

theorem power_coeff_dvd {u : ℤ} (hu : (3 : ℤ) ∣ u - 1) (ℓ d a : ℕ) :
    (3 : ℤ) ^ (a - d) ∣ coeff (u ^ ℓ) d a := by
  apply coeff_dvd
  simpa using dvd_trans hu (sub_dvd_pow_sub_pow u 1 ℓ)

/-- A rational main row with integer coefficients available for divisibility. -/
theorem main_row {t W : ℕ} (ht : t ≤ W) (u : ℤ) (ℓ d : ℕ) :
    (t.choose d : ℚ) * (u : ℚ) ^ (ℓ * t) =
      ∑ a ∈ range (W + 1), ((coeff (u ^ ℓ) d a : ℤ) : ℚ) * (t.choose a : ℚ) := by
  rw [pow_mul, expand_to _ ht]
  refine sum_congr rfl fun a _ => ?_
  simp [coeff]

end CollatzConjecture.ChebExpand

namespace CollatzConjecture.ChebError

open Finset ChebExpand

variable {u A B : ℤ} {n N : ℕ}

/-- Clearing the denominator in a column preserves the main-row congruence. -/
theorem row_dvd {i j ℓ D : ℕ} (h : (3 : ℤ) ^ N ∣ B * u ^ n - A)
    (hD : j * ℓ ≤ D) (d : ℕ) :
    (3 : ℤ) ^ N ∣
      ((i + n * j).choose d : ℤ) * (u ^ i * A ^ j) ^ ℓ * B ^ (D - j * ℓ) -
      ((i + n * j).choose d : ℤ) * (u ^ ℓ) ^ (i + n * j) * B ^ D := by
  have hd : (3 : ℤ) ^ N ∣ A ^ (j * ℓ) - (B * u ^ n) ^ (j * ℓ) := by
    rw [← neg_sub]
    exact dvd_neg.mpr (dvd_trans h (sub_dvd_pow_sub_pow _ _ _))
  have hu : (u ^ ℓ) ^ (i + n * j) = (u ^ i) ^ ℓ * (u ^ n) ^ (j * ℓ) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hB : B ^ D = B ^ (j * ℓ) * B ^ (D - j * ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hD]
  calc
    (3 : ℤ) ^ N ∣ ((i + n * j).choose d : ℤ) * (u ^ i) ^ ℓ * B ^ (D - j * ℓ) *
        (A ^ (j * ℓ) - (B * u ^ n) ^ (j * ℓ)) := dvd_mul_of_dvd_right hd _
    _ = _ := by
      rw [hu, hB, mul_pow (u ^ i) (A ^ j), ← pow_mul A, mul_pow B]
      ring

/-- An integer entry of the cleared matrix decomposes into a common binomial
basis and an error with a prescribed power of three. -/
theorem row_expand {i j ℓ D W : ℕ} (h : (3 : ℤ) ^ N ∣ B * u ^ n - A)
    (hD : j * ℓ ≤ D) (ht : i + n * j ≤ W) (d : ℕ) :
    ∃ e : ℤ,
      ((i + n * j).choose d : ℤ) * (u ^ i * A ^ j) ^ ℓ * B ^ (D - j * ℓ) =
        (∑ a ∈ range (W + 1), coeff (u ^ ℓ) d a *
          (((i + n * j).choose a : ℤ) * B ^ D)) + (3 : ℤ) ^ N * e := by
  obtain ⟨e, he⟩ := row_dvd (i := i) h hD d
  rw [expand_to _ ht d, sum_mul] at he
  simp only [mul_assoc] at he ⊢
  exact ⟨e, sub_eq_iff_eq_add'.mp he⟩

/-- A complete row as a sum of scalar multiples of common vectors.
The clearing exponent `D` may depend on the column. -/
theorem vector_expand {ι : Type*} {i j D : ι → ℕ} {ℓ W : ℕ}
    (h : (3 : ℤ) ^ N ∣ B * u ^ n - A)
    (hD : ∀ k, j k * ℓ ≤ D k) (ht : ∀ k, i k + n * j k ≤ W) (d : ℕ) :
    ∃ E : ι → ℤ,
      (fun k => ((i k + n * j k).choose d : ℤ) * (u ^ i k * A ^ j k) ^ ℓ *
        B ^ (D k - j k * ℓ)) =
        (∑ a ∈ range (W + 1), coeff (u ^ ℓ) d a •
          (fun k => ((i k + n * j k).choose a : ℤ) * B ^ D k)) + (3 : ℤ) ^ N • E := by
  choose E hE using fun k => row_expand h (hD k) (ht k) d
  refine ⟨E, ?_⟩
  funext k
  rw [Pi.add_apply, Finset.sum_apply (M := fun _ : ι => ℤ)]
  simpa only [Pi.smul_apply, smul_eq_mul] using hE k

end CollatzConjecture.ChebError

/-!
# Divisibility from a common family of rows with successive powers of three

Rows of index at least the matrix size can be arbitrary error rows.
No distinctness assumption on the chosen indices is required.
-/
namespace CollatzConjecture.ChebDivisor
open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- The indices below the dimension do not repeat. All larger indices
can be counted at face value, even if they occur more than once. -/
theorem sum_indices (f : ι → ℕ)
    (unique : ∀ i j, f i < Fintype.card ι → f i = f j → i = j) :
    (∑ a ∈ range (Fintype.card ι), a) ≤ ∑ i, f i := by
  let n := Fintype.card ι
  let s := univ.filter (fun i => f i < n)
  have hinj : Set.InjOn f (↑s : Set ι) := by
    intro i hi j _ he
    exact unique i j (mem_filter.mp hi).2 he
  have sub : s.image f ⊆ range n := by
    intro a h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_range.mpr (mem_filter.mp hi).2
  have loss : ∑ i, (n - f i) ≤ ∑ a ∈ range n, (n-a) := by
    calc
      _ = ∑ i ∈ s, (n - f i) := by
        symm
        exact sum_subset (subset_univ _) (by
          intro i _ hi
          simp [s] at hi
          exact Nat.sub_eq_zero_of_le hi)
      _ = ∑ a ∈ s.image f, (n-a) := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have hr : (∑ a ∈ range n, a) + ∑ a ∈ range n, (n-a) = n*n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a ∈ range n, n := sum_congr rfl (fun i hi =>
        Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hi)))
      _ = _ := by simp
  have hs : n*n ≤ (∑ i, f i) + ∑ i, (n - f i) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : ι, n := by simp [n]
      _ ≤ _ := sum_le_sum (by intros; omega)
  change (∑ a ∈ range n, a) ≤ _
  omega

variable [DecidableEq ι]

/-- Each summand in row i at index a bears a factor 3^(a−d i).
Below the dimension, equal indices give the same unscaled vector. -/
theorem rows {α : Type*} (S : Finset α) (idx : α → ℕ) (d : ι → ℕ)
    (c : ι → α → ℤ) (w : ι → α → ι → ℤ)
    (weight : ∀ i u, (3:ℤ)^(idx u - d i) ∣ c i u)
    (common : ∀ i j u v, idx u < Fintype.card ι → idx u = idx v → w i u = w j v) :
    (3:ℤ)^((∑ a ∈ range (Fintype.card ι), a) - ∑ i, d i) ∣
      (Matrix.of fun i j => ∑ u ∈ S, c i u * w i u j).det := by
  classical
  let D := (detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).toMultilinearMap
  let g : ι → α → ι → ℤ := fun i u j => c i u * w i u j
  have eq : (Matrix.of fun i j => ∑ u ∈ S, c i u * w i u j).det =
      D (fun i => ∑ u ∈ S, g i u) := by
    change D (fun i j => ∑ u ∈ S, g i u j) = _
    congr 1
    ext i j
    simp
  rw [eq, D.map_sum_finset g (fun _ => S)]
  apply dvd_sum
  intro f _
  let A := Matrix.of fun i => w i (f i)
  change _ ∣ (Matrix.of fun i j => c i (f i) * A i j).det
  rw [det_mul_column (fun i => c i (f i)) A]
  by_cases hA : A.det = 0
  · simp [hA]
  have uniq : ∀ i j, idx (f i) < Fintype.card ι → idx (f i) = idx (f j) → i = j := by
    intro i j h e
    by_contra ne
    exact hA (det_zero_of_row_eq ne (common i j _ _ h e))
  have hs := sum_indices (fun i => idx (f i)) uniq
  have bound : (∑ a ∈ range (Fintype.card ι), a) - ∑ i, d i ≤
      ∑ i, (idx (f i) - d i) := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [← sum_add_distrib]
    exact hs.trans (sum_le_sum (by intros; omega))
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (3:ℤ) bound).trans
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun i _ => weight i _)

/-- The integer determinant obtained by clearing B to powers D separately in
each column is divisible by the indicated power of three. -/
theorem cleared {u A B : ℤ} {n W : ℕ} (i j D l d : ι → ℕ)
    (hu : (3:ℤ) ∣ u - 1)
    (h : (3:ℤ)^(Fintype.card ι) ∣ B * u^n - A)
    (hD : ∀ a b, j b * l a ≤ D b)
    (ht : ∀ b, i b + n * j b ≤ W) :
    (3:ℤ)^((∑ z ∈ range (Fintype.card ι), z) - ∑ a, d a) ∣
       (Matrix.of fun a b => ((i b+n*j b).choose (d a) : ℤ) *
         (u ^ i b * A ^ j b) ^ l a * B ^ (D b - j b * l a)).det := by
  choose E he using fun a b => ChebError.row_expand h (hD a b) (ht b) (d a)
  let idx : ℕ → ℕ := fun z => if z=0 then Fintype.card ι else z-1
  let c : ι → ℕ → ℤ := fun a z =>
    if z=0 then 3^(Fintype.card ι) else ChebExpand.coeff (u^l a) (d a) (z-1)
  let w : ι → ℕ → ι → ℤ := fun a z b =>
    if z=0 then E a b else ((i b+n*j b).choose (z-1) : ℤ) * B ^ D b
  have div : ∀ a z, (3:ℤ)^(idx z - d a) ∣ c a z := by
    intro a z
    by_cases hz : z=0
    · simp only [c, idx, hz]
      exact pow_dvd_pow _ (Nat.sub_le _ _)
    · simp only [c, idx, hz]
      exact ChebExpand.power_coeff_dvd hu _ _ _
  have common : ∀ a b r s, idx r < Fintype.card ι → idx r = idx s →
      w a r = w b s := by
    intro a b r s hr eq
    have hs : idx s < Fintype.card ι := eq ▸ hr
    have nr : r ≠ 0 := by intro er; simp [idx,er] at hr
    have ns : s ≠ 0 := by intro es; simp [idx,es] at hs
    simp [idx, nr, ns] at eq
    funext k
    simp [w,nr,ns,eq]
  convert rows (range (W+2)) idx d c w div common using 2
  congr 1
  ext a b
  simp only [sum_range_succ' _ (W+1)]
  simpa [c,w] using he a b

end CollatzConjecture.ChebDivisor

/-! # Real size and 3-divisibility of one and the same interpolation minor -/
namespace CollatzConjecture.ChebMass
open Finset ChebNonzero
variable {L K R S n : ℕ}

def exponent (L K : ℕ) : ℕ :=
  (∑ z ∈ range (L*K), z) - ∑ a : Fin L × Fin K, a.2.val

theorem twice (hl : 1 ≤ L) (hk : 1 ≤ K) :
    2 * exponent L K = (L*K) * K * (L-1) := by
  have inner : (∑ a : Fin L × Fin K, a.2.val) = L * ∑ a ∈ range K, a := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun x => x) K
  unfold exponent
  rw [inner, Nat.mul_sub, mul_comm 2 (∑ z ∈ range (L*K), z), sum_range_id_mul_two]
  rw [mul_comm 2, mul_assoc L (∑ a ∈ range K, a) 2, sum_range_id_mul_two]
  have hv : L * K * (L*K-1) = L*(K*(K-1)) + L*K*K*(L-1) := by
    zify [hk, hl, show 1 ≤ L*K by simpa using Nat.mul_le_mul hl hk]
    ring
  omega

theorem three {A B : ℤ} (f : Fin L × Fin K → Fin R × Fin S)
    (h : (3:ℤ)^(L*K) ∣ B * (-2)^n - A) :
    (3:ℤ)^(exponent L K) ∣ (clearedMatrix n A B f).det := by
  have eq : Fintype.card (Fin L × Fin K) = L*K := by simp
  unfold exponent
  rw [← eq]
  rw [← eq] at h
  exact ChebDivisor.cleared (W := R+n*S) (fun b => (f b).1.val) (fun b => (f b).2.val)
    (fun b => (f b).2.val * (L-1)) (fun a => a.1.val) (fun a => a.2.val)
    (by decide) h (fun a b => Nat.mul_le_mul_left _ (by omega))
    (fun b => Nat.add_le_add (f b).1.isLt.le (Nat.mul_le_mul_left _ (f b).2.isLt.le))

theorem lower {A B z : ℤ} {e i j k : ℕ}
    (ha : ¬(3:ℤ) ∣ A) (hb : ¬(3:ℤ) ∣ B) (hne : z ≠ 0)
    (h3 : (3:ℤ)^e ∣ z) (hdiv : (-2:ℤ)^i * A^j * B^k ∣ z) :
    (3:ℝ)^e * (2^i * |(A:ℝ)|^j * |(B:ℝ)|^k) ≤ |(z:ℝ)| := by
  have h2 : IsCoprime (3:ℤ) (-2) := Int.prime_three.coprime_iff_not_dvd.mpr (by decide)
  have cop : IsCoprime ((3:ℤ)^e) ((-2)^i * A^j * B^k) :=
    (h2.pow.mul_right (Int.prime_three.coprime_iff_not_dvd.mpr ha).pow).mul_right
      (Int.prime_three.coprime_iff_not_dvd.mpr hb).pow
  have ha' := Int.natAbs_le_of_dvd_ne_zero (cop.mul_dvd h3 hdiv) hne
  have hb' := Nat.cast_le (α := ℝ) |>.mpr ha'
  simpa [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_pow] using hb'

theorem split {a b : ℝ} {i j i₀ i₁ j₀ j₁ D : ℕ}
    (h₀ : i₀ ≤ i) (h₁ : i ≤ i₁) (h₂ : j₀ ≤ j) (h₃ : j ≤ j₁) (h₄ : j₁ ≤ D) :
    |(-2:ℝ)^i * a^j * b^(D-j)| ≤ (2^i₀ * |a|^j₀ * |b|^(D-j₁)) *
      (2^(i₁-i₀) * (max |a| |b|)^(j₁-j₀)) := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  norm_num
  calc
    _ = (2^i₀ * |a|^j₀ * |b|^(D-j₁)) *
        (2^(i-i₀) * (|a|^(j-j₀) * |b|^(j₁-j))) := by
      have hi : (2:ℝ)^i = 2^i₀ * 2^(i-i₀) := by rw [←pow_add, Nat.add_sub_of_le h₀]
      have hj : |a|^j = |a|^j₀ * |a|^(j-j₀) := by rw [←pow_add, Nat.add_sub_of_le h₂]
      have hd : |b|^(D-j) = |b|^(D-j₁) * |b|^(j₁-j) := by
        rw [←pow_add, show D-j₁+(j₁-j)=D-j by omega]
      rw [hi, hj, hd]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right h₁ i₀))
         _ (by positivity) (by positivity)
      rw [show j₁-j₀ = j-j₀ + (j₁-j) by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left ..) _)
        (pow_le_pow_left₀ (by positivity) (le_max_right ..) _) (by positivity) (by positivity)

end CollatzConjecture.ChebMass

namespace CollatzConjecture.ChebCost

open Finset Real

private theorem log_step (m : ℕ) :
    (m : ℝ) * (log ((m : ℝ) + 1) - log m) ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm]
  have hp : 0 < (m : ℝ) := by positivity
  have h := log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
  rw [log_div (by positivity) hp.ne'] at h
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  field_simp
  linarith

private theorem factorial_lower (m : ℕ) :
    (m : ℝ) * log m - m ≤ log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    linarith only [ih, log_step m]

/-- An induction using the one-step logarithm bound gives a uniform
lower bound for the product of factorials in a block of rows. -/
theorem factorial_sum (m : ℕ) :
    (m : ℝ) * (m + 1) / 2 * (log m - 1.5) ≤
      ∑ d ∈ range (m + 1), log (d.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step := mul_le_mul_of_nonneg_left (log_step m)
      (show 0 ≤ (m : ℝ) + 1 by positivity)
    have hf := factorial_lower (m + 1)
    rw [Nat.cast_add, Nat.cast_one] at hf
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, step, hf]

private theorem sum_degrees (K : ℕ) :
    ∑ d ∈ range K, (d : ℝ) = (K : ℝ) * (K - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

variable {L K : ℕ} {W : ℝ}

private theorem row_log (hW : 0 < W) (d : ℕ) :
    log (2 * (W / 4) ^ d / (d.factorial : ℝ)) =
      log 2 + (d : ℝ) * log (W / 4) - log (d.factorial : ℝ) := by
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]

/-- Sum the logarithms over all degrees in a single block. -/
theorem block (hK : 2 ≤ K) (hW : 0 < W) :
    (∑ d ∈ range K, log (2 * (W / 4) ^ d / (d.factorial : ℝ))) ≤
      (K : ℝ) * log 2 + ((K : ℝ) * (K - 1) / 2) *
        (log (W / (4 * ((K : ℝ) - 1))) + 1.5) := by
  have hp : 0 < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hf := factorial_sum (K - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ K by omega), Nat.cast_sub (by omega), Nat.cast_one,
    sub_add_cancel] at hf
  have eq : log (W / (4 * ((K : ℝ) - 1))) = log (W / 4) - log ((K : ℝ) - 1) := by
    rw [← div_div, log_div (by positivity) hp.ne']
  simp_rw [row_log hW]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_mul, sum_degrees, eq]
  linarith only [hf]

private theorem factorial_upper (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

/-- Total logarithmic cost of all rows and the Leibniz expansion. -/
theorem sharp (hK : 2 ≤ K) (hL : 1 ≤ L) (hW : 0 < W) :
    log (((L * K).factorial : ℝ) *
      (∏ r : Fin L × Fin K, 2 * (W / 4) ^ r.2.val / (r.2.val.factorial : ℝ))) ≤
      (L * K : ℝ) * log (2 * (L * K : ℝ)) + ((L * K : ℝ) * ((K : ℝ) - 1) / 2) *
        (log (W / (4 * ((K : ℝ) - 1))) + 1.5) := by
  have hN : 0 < (L * K : ℝ) := by positivity
  have hf := factorial_upper (L * K)
  rw [Nat.cast_mul] at hf
  have hb := mul_le_mul_of_nonneg_left (block hK hW) (Nat.cast_nonneg (α := ℝ) L)
  rw [log_mul (by positivity) (prod_pos (fun _ _ => by positivity)).ne',
    log_prod (fun _ _ => by positivity), Fintype.sum_prod_type]
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, log_mul (by norm_num) hN.ne']
  rw [Fin.sum_univ_eq_sum_range
    (fun d => log (2 * (W / 4) ^ d / (d.factorial : ℝ)))]
  linarith only [hf, hb]

/-- The constant in the determinant bound also follows without a growth
assumption on the logarithm of the number of degrees. -/
theorem bound (hK : 2 ≤ K) (hL : 1 ≤ L) (hW : 0 < W) :
    log (((L * K).factorial : ℝ) *
      (∏ r : Fin L × Fin K, 2 * (W / 4) ^ r.2.val / (r.2.val.factorial : ℝ))) ≤
      (L * K : ℝ) * log (2 * (L * K : ℝ)) + ((L * K : ℝ) * ((K : ℝ) - 1) / 2) *
        (log (W / (4 * ((K : ℝ) - 1))) + 1.501) := by
  apply (sharp hK hL hW).trans
  have hk : 0 ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ K by omega))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by norm_num)) (by positivity))

end CollatzConjecture.ChebCost

/-!
# Numerical contradiction for the interpolation determinant

All parameters in the inequalities are real numbers. The estimates
follow from Mathlib's enclosures of log 2 and log 3 and two tangent
bounds for the logarithm.
-/

namespace CollatzConjecture.ChebNumeric

open Real

variable {M K R n x : ℝ}

private theorem tangent (hx : 0 < x) :
    log x ≤ x / 1073741824 - 1 + 30 * log 2 := by
  have h := log_le_sub_one_of_pos (div_pos hx (show (0 : ℝ) < 2^30 by positivity))
  rw [log_div hx.ne' (by positivity), log_pow] at h
  norm_num at h
  linarith only [h]

/-- Uniform bound on the small logarithmic costs for this range of M. -/
theorem log_small (hM : 10^9 ≤ M) (hx : 0 < x) (h : x ≤ 3*M) :
    log x < 0.0000001*M := by
  linarith only [tangent hx, log_two_lt_d9, hM, h]

theorem log_K (hM : 10^9 ≤ M) (hk : 0.096599999*M ≤ K) :
    log K ≤ 0.001*K := by
  have hK : 0 < K := by linarith
  linarith only [tangent hK, log_two_lt_d9, hM, hk]

/-- The tangent at 144 = 2^4 * 3^2 suffices for the interval endpoint. -/
theorem log_146 : log 146 < 4.985 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 146 / (2^4 * 3^2) by positivity)
  rw [log_div (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9, log_three_lt_d9]

theorem interval (hM : 10^9 ≤ M) (hk : 0.096599999*M ≤ K)
    (hr : 1 ≤ R) (hR : R ≤ 0.123*M) (hn : 4*M < n) (hu : n < 5.6*M) :
    log ((R - 1 + 10*n) / (4*(K - 1))) + 1.501 < 6.49 := by
  have hd : 0 < 4*(K-1) := by linarith
  have hW : 0 < R - 1 + 10*n := by linarith
  have hq : (R - 1 + 10*n) / (4*(K - 1)) < 146 :=
    (div_lt_iff₀ hd).mpr (by linarith)
  have h := log_lt_log (div_pos hW hd) hq
  linarith only [h, log_146]

/-- After dividing the determinant estimates by N/2, the lower bound
exceeds the upper bound by more than 0.0146 M. -/
theorem gap (hM : 10^9 ≤ M) (hk : 0.096599999*M ≤ K) (hK : K ≤ 0.0966*M)
    (hr : 1 ≤ R) (hR : R ≤ 0.123*M) (hn : 4*M < n) (hu : n < 5.6*M) :
    2*log (2*(14*K)) +
      (K-1)*(log ((R-1+10*n)/(4*(K-1)))+1.501) +
      0.33334*14*(R*log 2+11*(0.0066*M)) + 0.0146*M < K*13*log 3 := by
  have h₁ := log_small (x := 2*(14*K)) hM (by linarith) (by linarith)
  have h₂ := mul_lt_mul_of_pos_left (interval hM hk hr hR hn hu)
    (show 0 < K-1 by linarith)
  have h₃ := mul_lt_mul_of_pos_left log_two_lt_d9 (show 0 < R by linarith)
  have h₄ := mul_lt_mul_of_pos_left log_three_gt_d9 (show 0 < K*13 by linarith)
  linarith only [h₁, h₂, h₃, h₄, hM, hk, hR]

/-- The determinant inequality (3) is impossible at the specified parameters. -/
theorem contradiction (hM : 10^9 ≤ M) (hk : 0.096599999*M ≤ K) (hK : K ≤ 0.0966*M)
    (hr : 1 ≤ R) (hR : R ≤ 0.123*M) (hn : 4*M < n) (hu : n < 5.6*M) :
    2*log (2*(14*K)) +
      (K-1)*(log ((R-1+10*n)/(4*(K-1)))+1.501) +
      0.33334*14*(R*log 2+11*(0.0066*M)) < K*13*log 3 := by
  linarith only [gap hM hk hK hr hR hn hu, hM]

end CollatzConjecture.ChebNumeric

/-! # Converting the bounds on one minor into the logarithmic inequality -/
namespace CollatzConjecture.ChebLog
open Real Finset ChebMass

theorem constraint {K L I J : ℕ} {W R S H V : ℝ}
    (hK : 2 ≤ K) (hL : 1 ≤ L) (hW : 0 < W)
    (hH : 0 < H) (hV : 0 ≤ V) (hlog : log H ≤ V)
    (hI : 2*(I:ℝ) ≤ 0.33334*(L*K:ℝ)*L*R)
    (hJ : 2*(J:ℝ) ≤ 0.33334*(L*K:ℝ)*L*S)
    (comp : (3:ℝ)^exponent L K ≤
      (((L*K).factorial : ℝ) *
        (∏ r : Fin L × Fin K, 2*(W/4)^r.2.val/(r.2.val.factorial : ℝ))) *
        (2^I * H^J)) :
    K*((L:ℝ)-1)*log 3 ≤ 2*log (2*(L*K:ℝ)) +
      ((K:ℝ)-1)*(log (W/(4*((K:ℝ)-1)))+1.501) +
      0.33334*L*(R*log 2+S*V) := by
  have hcost := ChebCost.bound hK hL hW
  have hp : 0 < (((L*K).factorial : ℝ) *
        (∏ r : Fin L × Fin K, 2*(W/4)^r.2.val/(r.2.val.factorial : ℝ))) := by
    apply mul_pos (by positivity)
    exact prod_pos (fun _ _ => by positivity)
  have h := Real.log_le_log (by positivity) comp
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (x := (2:ℝ)^I) (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at h
  have hi := mul_le_mul_of_nonneg_right hI (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have hj := mul_le_mul_of_nonneg_right hJ hV
  have hj' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) J)
  have he : 2 * (exponent L K:ℝ) = (L*K:ℝ)*K*((L:ℝ)-1) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (twice hL (show 1 ≤ K by omega))
    push_cast [Nat.cast_sub hL] at e
    exact e
  have hpos : 0 < (L*K:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hcost,h,hi,hj,hj',congrArg (fun x : ℝ => x * log 3) he]

theorem impossible {K I J : ℕ} {M n R H : ℝ}
    (hM : 10^9 ≤ M) (hk : 0.096599999*M ≤ K) (hK : (K:ℝ) ≤ 0.0966*M)
    (hr : 1 ≤ R) (hR : R ≤ 0.123*M) (hn : 4*M < n) (hu : n < 5.6*M)
    (hH : 0 < H) (hlog : log H ≤ 0.0066*M)
    (hI : 2*(I:ℝ) ≤ 0.33334*(14*K:ℝ)*14*R)
    (hJ : 2*(J:ℝ) ≤ 0.33334*(14*K:ℝ)*14*11)
    (comp : (3:ℝ)^exponent 14 K ≤
      (((14*K).factorial : ℝ) *
        (∏ r : Fin 14 × Fin K, 2*((R-1+10*n)/4)^r.2.val/(r.2.val.factorial : ℝ))) *
        (2^I * H^J)) : False := by
  have hK' : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  apply (ChebNumeric.contradiction hM hk hK hr hR hn hu).not_ge
  have hx := constraint (L := 14) (S := 11) (R := R) (W := R-1+10*n)
    hK' (by decide) (by linarith) hH (by linarith : 0 ≤ 0.0066*M)
    hlog (by simpa using hI) (by simpa using hJ) comp
  norm_num at hx ⊢
  exact hx

end CollatzConjecture.ChebLog

/-!
# Real upper bound for the cleared integer determinant

Carry the column powers of B through the polynomial substitution.
The common powers then agree with the integer divisor in ChebFactors.
-/
namespace CollatzConjecture.ChebUpper

open ChebNonzero ChebFactors

variable {L K R S : ℕ}

/-- The common factor and the remaining power costs are kept separate. -/
theorem upper (n : ℕ) (A B : ℤ) (f : Fin L × Fin K → Fin R × Fin S)
    {W : ℝ} (hW : 0 < W)
    (ht : ∀ b, ((f b).1.val : ℝ) + n * ((f b).2.val : ℝ) ≤ W)
    {i0 i1 j0 j1 : ℕ}
    (h : ∀ σ, i0 ≤ I f σ ∧ I f σ ≤ i1 ∧ j0 ≤ J f σ ∧ J f σ ≤ j1)
    (hj : j1 ≤ D f) :
    |((clearedMatrix n A B f).det : ℝ)| ≤
      ((L*K).factorial : ℝ) *
        (∏ r : Fin L × Fin K, 2*(W/4)^r.2.val/(r.2.val.factorial : ℝ)) *
        ((2^i0 * |(A:ℝ)|^j0 * |(B:ℝ)|^(D f-j1)) *
         (2^(i1-i0) * (max |(A:ℝ)| |(B:ℝ)|)^(j1-j0))) := by
  let t := fun b => (f b).1.val + n * (f b).2.val
  let z := fun (ℓ : Fin L) b =>
    ((-2 : ℝ) ^ (f b).1.val * (A:ℝ) ^ (f b).2.val) ^ ℓ.val *
      (B:ℝ) ^ ((f b).2.val * (L-1) - (f b).2.val * ℓ.val)
  have points (b) : (t b : ℝ) ≤ W := by
    simpa only [t, Nat.cast_add, Nat.cast_mul] using ht b
  have cast : ((clearedMatrix n A B f).det : ℝ) =
      (Matrix.of fun r b : Fin L × Fin K => ((t b).choose r.2.val : ℝ) * z r.1 b).det := by
    change (Int.castRingHom ℝ) (clearedMatrix n A B f).det = _
    rw [RingHom.map_det]
    congr 1
    ext r b
    change (((clearedMatrix n A B f) r b : ℤ) : ℝ) = _
    simp only [clearedMatrix, Matrix.of_apply, t, z, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow, Int.cast_neg, Int.cast_ofNat, mul_assoc]
  rw [cast]
  refine ChebBound.weighted hW t points z ?_
  intro σ
  obtain ⟨hi0, hi1, hj0, hj1⟩ := h σ
  dsimp only [z]
  rw [weight_product_eq]
  exact ChebMass.split hi0 hi1 hj0 hj1 hj

end CollatzConjecture.ChebUpper

/-!
# An effective separation at the minimizing pair

The power-of-three congruence cannot occur with both signed coefficients small.
All bounds are explicit. There is no external approximation hypothesis.
-/
namespace CollatzConjecture.ChebSeparate

open Real Finset ChebNonzero ChebFactors

theorem separate {M n r : ℕ} {A B : ℤ}
    (hM : 10^9 ≤ M) (hn : 4*M < n) (hu : 5*n < 28*M)
    (hr : 1.354*(M:ℝ) < r)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : log |(A:ℝ)| < 0.0066*M)
    (hb : log |(B:ℝ)| < 0.00028*M) :
    ¬ (3:ℤ)^r ∣ B*2^n - A := by
  intro h
  let K := 483*M / 5000
  let T := (14*K+10)/11
  let R := T + 13
  have hm : (10 : ℝ)^9 ≤ M := by exact_mod_cast hM
  have h₁ : (483:ℝ)*M < 5000*((K:ℝ)+1) := by
    exact_mod_cast (show 483*M < 5000*(K+1) by unfold K; omega)
  have h₂ : (5000:ℝ)*K ≤ 483*M := by
    exact_mod_cast (show 5000*K ≤ 483*M by unfold K; omega)
  have h₃ : (11:ℝ)*R ≤ 14*K+153 := by
    exact_mod_cast (show 11*R ≤ 14*K+153 by unfold R T; omega)
  have hk : (0.096599999:ℝ)*M ≤ K := by linarith only [h₁,hm]
  have hK : (K:ℝ) ≤ 0.0966*M := by linarith only [h₂]
  have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by unfold R; omega)
  have hR : (R:ℝ) ≤ 0.123*M := by linarith only [hK,h₃,hm]
  have hl : (4:ℝ)*M < n := by exact_mod_cast hn
  have hh : (5:ℝ)*n < 28*M := by exact_mod_cast hu
  have hsmall : (n:ℝ) < 5.6*M := by linarith only [hh]
  obtain ⟨a,b,an,bn,ua,ub,hc,hheight⟩ :=
    ChebReduce.reduce (K := K) hM (by linarith only [hK]) hr hA hB hb ha h
  have ht : T ≤ n := by unfold T K; omega
  have hsize : K*14 ≤ T*11 := by unfold T; omega
  have hw : T+14 ≤ R+1 := by unfold R; omega
  obtain ⟨f,hf,hd⟩ := ChebNonzero.nonzero an bn ht hw hsize
  have hdim : 10^9 ≤ 14*K := by unfold K; omega
  have hrect : R*11 ≤ 14*K+154 := by unfold R T; omega
  obtain ⟨i₀,i₁,j₀,j₁,he,hj,hI,hJ⟩ := ChebRanges.extremes f hf hdim hrect
  have hdvd := ChebFactors.divides n a b f (i0 := i₀) (j0 := j₀)
    (fun σ => ⟨(he σ).1,(he σ).2.2⟩) hj
  have lo := ChebMass.lower ua ub hd (ChebMass.three f hc) hdvd
  let W := (R:ℝ)-1+10*n
  have hW : 0 < W := by unfold W; linarith only [hR₁,hl,hm]
  have points (c : Fin 14 × Fin K) :
      ((f c).1.val:ℝ)+n*((f c).2.val:ℝ) ≤ W := by
    have hx : ((f c).1.val:ℝ)+1 ≤ R := by exact_mod_cast (f c).1.isLt
    have hy : ((f c).2.val:ℝ) ≤ 10 := by
      exact_mod_cast (show (f c).2.val ≤ 10 by omega)
    unfold W
    linarith only [hx,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) n)]
  have up := ChebUpper.upper n a b f hW points he hj
  have pa : 0 < |(a:ℝ)| := abs_pos.mpr (by exact_mod_cast an)
  have pb : 0 < |(b:ℝ)| := abs_pos.mpr (by exact_mod_cast bn)
  apply ChebLog.impossible (I := i₁-i₀) (J := j₁-j₀) hm hk hK hR₁ hR hl hsmall
      (lt_max_of_lt_left pa) hheight.le (by simpa using hI) (by simpa using hJ)
  have hp : 0 < 2^i₀ * |(a:ℝ)|^j₀ * |(b:ℝ)|^(D f-j₁) := by positivity
  apply le_of_mul_le_mul_right _ hp
  exact lo.trans (up.trans_eq (by unfold W; ring))

end CollatzConjecture.ChebSeparate

/-!
# The three alternatives at the minimizing pair

The two small parameters x and k would put both coefficients and the
exponent n in the forbidden range of the interpolation determinant.
-/

namespace CollatzConjecture.ChebBranch

open Real

variable {M k x n r : ℕ} {A B : ℤ}

/-- The first change cannot be short when the modulus is large and
the retained terminal string is short. -/
theorem cases_bound (hM : 10^9 ≤ M) (hn : 4*M < n)
    (hu : (n : ℝ) ≤ 4*(M : ℝ) + 82 + x + 1.585*M)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : |(A : ℝ)| ≤ 2*(M : ℝ) * 2^((x : ℝ) + 0.000000112*M))
    (hb : |(B : ℝ)| ≤ 2^((k : ℝ) + 1))
    (h : (3 : ℤ)^r ∣ B*2^n - A) :
    (r : ℝ) ≤ 1.354*M ∨ 0.0004*(M : ℝ) ≤ k ∨ 0.0095*(M : ℝ) ≤ x := by
  by_contra! bad
  obtain ⟨hr,hk,hx⟩ := bad
  have hm : (10 : ℝ)^9 ≤ M := by exact_mod_cast hM
  have mpos : 0 < (M : ℝ) := by linarith only [hm]
  have upper : 5*n < 28*M := by
    have h' : (5 : ℝ)*n < 28*M := by linarith only [hu,hx,hm]
    exact_mod_cast h'
  apply ChebSeparate.separate hM hn upper hr hA hB _ _ h
  · have hl := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hA)) ha
    rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num)] at hl
    have hlm := ChebNumeric.log_small (x := 2*(M:ℝ)) hm (by positivity)
      (by linarith only [mpos])
    have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (show 0 ≤ (x:ℝ) + 0.000000112*M by positivity)
    linarith only [hl,hlm,h₂,hx,mpos]
  · have hl := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) hb
    rw [log_rpow (by norm_num)] at hl
    have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (show 0 ≤ (k:ℝ) + 1 by positivity)
    linarith only [hl,h₂,hk,hm]

end CollatzConjecture.ChebBranch
