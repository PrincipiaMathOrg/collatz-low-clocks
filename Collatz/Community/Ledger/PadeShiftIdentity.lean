import Collatz.Community.Ledger.PadeAdjacentSwitch
import Mathlib

/-! Exact all-parameter shifted numerator identity for the existing
Cycle Arithmetic Padé growth input. Binomial convolution developed
with the same-task adviser; original identities are from paper277 §1. -/


/-! An elementary integer Chu–Vandermonde calculation for the Padé shift. -/

namespace CollatzConjecture.PadeShift

open Finset

private theorem choose_neg_nat (q k : ℕ) :
    Ring.choose (-((q + 1 : ℕ) : ℤ)) k =
      (-1 : ℤ) ^ k * ((q + k).choose k : ℤ) := by
  rw [Ring.choose_neg]
  have ht : ((q + 1 : ℕ) : ℤ) + (k : ℤ) - 1 = ((q + k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [ht, Ring.choose_natCast]
  simp only [Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  norm_cast

/-- An assumption-free form with all top indices written as sums. -/
theorem alternating_vandermonde_add (a q m : ℕ) :
    (∑ i ∈ range (m + 1), (-1 : ℤ) ^ i *
      ((m + q - i).choose q : ℤ) * ((a + q + 1).choose i : ℤ)) =
      (-1 : ℤ) ^ m * (a.choose m : ℤ) := by
  have hv := Ring.add_choose_eq (R := ℤ)
    (r := ((a + q + 1 : ℕ) : ℤ)) (s := -((q + 1 : ℕ) : ℤ)) m (Commute.all _ _)
  have ht : ((a + q + 1 : ℕ) : ℤ) + -((q + 1 : ℕ) : ℤ) = (a : ℤ) := by
    push_cast
    ring
  rw [ht, Ring.choose_natCast, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  simp only [Ring.choose_natCast, choose_neg_nat] at hv
  rw [hv, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have him : i ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  have ht : m + q - i = q + (m - i) := by omega
  rw [ht, Nat.choose_symm_add]
  have hs : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - i) = (-1 : ℤ) ^ i := by
    have hself : (-1 : ℤ) ^ (m - i) * (-1 : ℤ) ^ (m - i) = 1 := by
      rw [← mul_pow]
      norm_num
    have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ i * (-1 : ℤ) ^ (m - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_assoc, hself, mul_one]
  calc
    _ = ((q + (m - i)).choose (m - i) : ℤ) *
        ((a + q + 1).choose i : ℤ) * (-1 : ℤ) ^ i := by ring
    _ = _ := by rw [← hs]; ring

/-- Alternating Vandermonde in the parameter convention of the Padé numerator. -/
theorem alternating_vandermonde (m q n : ℕ) (h : m + q < n) :
    (∑ i ∈ range (m + 1), (-1 : ℤ) ^ i *
      ((m + q - i).choose q : ℤ) * (n.choose i : ℤ)) =
      (-1 : ℤ) ^ m * ((n - q - 1).choose m : ℤ) := by
  have hn : n - q - 1 + q + 1 = n := by omega
  simpa only [hn] using alternating_vandermonde_add (n - q - 1) q m

end CollatzConjecture.PadeShift


noncomputable section

namespace CollatzConjecture.PadeShiftIdentity

open Polynomial Finset

def leftPolynomial (N p q : ℕ) : ℤ[X] :=
  ∑ j ∈ range (p + 1),
    C ((-1 : ℤ) ^ j * ((p + q - j).choose q : ℤ) * ((N + q).choose j : ℤ)) *
      (1 - X) ^ j

def rightPolynomial (N p q : ℕ) : ℤ[X] :=
  ∑ k ∈ range (p + 1),
    C ((-1 : ℤ) ^ (p - k) * ((N + q).choose k : ℤ) *
      ((N - 1 - k).choose (p - k) : ℤ)) * X ^ k

theorem coeff_one_sub_X_pow (j k : ℕ) :
    ((1 - X : ℤ[X]) ^ j).coeff k = (j.choose k : ℤ) * (-1 : ℤ) ^ k := by
  have h : ((1 + X : ℤ[X]) ^ j).comp (C (-1) * X) = (1 - X) ^ j := by
    simp only [pow_comp, add_comp, one_comp, X_comp]
    simp [sub_eq_add_neg]
  rw [← h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem coeff_left (N p q k : ℕ) (hk : k ≤ p) :
    (leftPolynomial N p q).coeff k =
      ((N + q).choose k : ℤ) *
        ∑ i ∈ range (p - k + 1),
          (-1 : ℤ) ^ i * ((p - k + q - i).choose q : ℤ) *
            ((N + q - k).choose i : ℤ) := by
  let f := fun j =>
    (-1 : ℤ) ^ j * ((p + q - j).choose q : ℤ) * ((N + q).choose j : ℤ) *
      ((j.choose k : ℤ) * (-1 : ℤ) ^ k)
  have hsmall : ∑ j ∈ range k, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have h := Nat.choose_eq_zero_of_lt (mem_range.mp hj)
    simp [f,h]
  have hrestrict : (∑ j ∈ range (p + 1), f j) =
      ∑ j ∈ Ico k (p + 1), f j := by
    have h := sum_range_add_sum_Ico f (show k ≤ p + 1 by omega)
    rw [hsmall,zero_add] at h
    exact h.symm
  unfold leftPolynomial
  simp only [finsetSum_coeff,coeff_C_mul,coeff_one_sub_X_pow]
  change (∑ j ∈ range (p + 1), f j) = _
  rw [hrestrict, sum_Ico_eq_sum_range,
    show p + 1 - k = p - k + 1 by omega, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have htop : p + q - (k + i) = p - k + q - i := by omega
  have hchoose : ((N + q).choose (k + i) : ℤ) * ((k + i).choose k : ℤ) =
      ((N + q).choose k : ℤ) * ((N + q - k).choose i : ℤ) := by
    have h := Nat.choose_mul (n := N + q) (k := k + i) (s := k) (by omega)
    rw [show k + i - k = i by omega] at h
    exact_mod_cast h
  have hsign : (-1 : ℤ) ^ (k + i) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ i := by
    rw [pow_add]
    have hkk : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ i := by ring
      _ = _ := by rw [hkk,one_mul]
  calc
    f (k + i) =
      ((-1 : ℤ) ^ (k + i) * (-1 : ℤ) ^ k) *
        ((p + q - (k + i)).choose q : ℤ) *
        (((N + q).choose (k + i) : ℤ) * ((k + i).choose k : ℤ)) := by
          dsimp [f]
          ring
    _ = _ := by rw [htop,hchoose,hsign]; ring

theorem coeff_right (N p q k : ℕ) (hk : k ≤ p) :
    (rightPolynomial N p q).coeff k =
      (-1 : ℤ) ^ (p - k) * ((N + q).choose k : ℤ) *
        ((N - 1 - k).choose (p - k) : ℤ) := by
  unfold rightPolynomial
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

theorem coeff_left_above (N p q k : ℕ) (hk : p < k) :
    (leftPolynomial N p q).coeff k = 0 := by
  unfold leftPolynomial
  simp only [finsetSum_coeff,coeff_C_mul,coeff_one_sub_X_pow]
  apply sum_eq_zero
  intro j hj
  have h := Nat.choose_eq_zero_of_lt (show j < k by have := mem_range.mp hj; omega)
  simp [h]

theorem coeff_right_above (N p q k : ℕ) (hk : p < k) :
    (rightPolynomial N p q).coeff k = 0 := by
  unfold rightPolynomial
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  apply sum_eq_zero
  intro j hj
  have h : k ≠ j := by have := mem_range.mp hj; omega
  simp [h]

end CollatzConjecture.PadeShiftIdentity

namespace CollatzConjecture.PadeShiftIdentity

open Polynomial Finset

/-- Equality as integer polynomials, uniformly in all admissible degrees. -/
theorem polynomial_shift {N p : ℕ} (hp : p < N) (q : ℕ) :
    leftPolynomial N p q = rightPolynomial N p q := by
  ext k
  by_cases hk : k ≤ p
  · rw [coeff_left N p q k hk, coeff_right N p q k hk,
      PadeShift.alternating_vandermonde (p - k) q (N + q - k) (by omega)]
    rw [show N + q - k - q - 1 = N - 1 - k by omega]
    ring
  · rw [coeff_left_above N p q k (by omega), coeff_right_above N p q k (by omega)]

/-- The shifted positive formula is the actual numerator, not a separate
conditional proxy. This identity contains no growth/certificate assumptions. -/
theorem numerator_shift {N p : ℕ} (hp : p < N) (q : ℕ) (w : ℤ) :
    PadeAdjacentSwitch.numerator N p q (1 - w) =
      PadeAdjacentSwitch.shiftedNumeratorForm N p q w := by
  have h := congrArg (evalRingHom w) (polynomial_shift hp q)
  simpa [leftPolynomial,rightPolynomial,PadeAdjacentSwitch.numerator,
    PadeAdjacentSwitch.shiftedNumeratorForm] using h

theorem numerator_nine_signed {N p : ℕ} (hp : p < N) (q : ℕ) :
    PadeAdjacentSwitch.numerator N p q 9 =
      (-1 : ℤ) ^ p * (PadeAdjacentSwitch.shiftedNumeratorSize N p q 8 : ℤ) := by
  rw [show (9 : ℤ) = 1 - (-8 : ℤ) by norm_num, numerator_shift hp q]
  exact PadeAdjacentSwitch.shifted_form_at_neg N p q 8

theorem abs_numerator_nine {N p : ℕ} (hp : p < N) (q : ℕ) :
    |PadeAdjacentSwitch.numerator N p q 9| =
      (PadeAdjacentSwitch.shiftedNumeratorSize N p q 8 : ℤ) := by
  rw [show (9 : ℤ) = 1 - (-8 : ℤ) by norm_num, numerator_shift hp q]
  exact PadeAdjacentSwitch.abs_shifted_form_at_neg N p q 8

/-- The earlier positive-sum switch now applies to the actual P(9). -/
theorem abs_numerator_switch_nine {N p : ℕ} (hp : p + 1 < N) (q : ℕ) :
    |PadeAdjacentSwitch.numerator N (p + 1) q 9| ≤
      9 * (N + q : ℕ) * |PadeAdjacentSwitch.numerator N p q 9| := by
  rw [abs_numerator_nine hp, abs_numerator_nine (show p < N by omega)]
  exact_mod_cast PadeAdjacentSwitch.shifted_numerator_switch_eight N p q

theorem numerator_nine_ne_zero {N p : ℕ} (hp : p < N) (q : ℕ) :
    PadeAdjacentSwitch.numerator N p q 9 ≠ 0 := by
  have hterm : 0 < (N + q).choose p * (N - 1 - p).choose (p - p) * 8 ^ p := by
    simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hsum : 0 < PadeAdjacentSwitch.shiftedNumeratorSize N p q 8 := by
    unfold PadeAdjacentSwitch.shiftedNumeratorSize
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun j : ℕ => (N + q).choose j * (N - 1 - j).choose (p - j) * 8 ^ j)
      (fun _ _ => Nat.zero_le _)
      (show p ∈ range (p + 1) by simp))
  apply abs_pos.mp
  rw [abs_numerator_nine hp q]
  exact_mod_cast hsum

/-- A nonzero numerator is not a nonzero integer linear form. The separate
adjacent-pair determinant argument cannot be removed by the theorem above. -/
theorem single_linear_form_can_vanish :
    (7 : ℤ) * 3 ^ 6 + 17 = 10 * 2 ^ 9 ∧
    (-1 : ℤ) ^ 3 * 10 * PadeAdjacentSwitch.numerator 3 1 1 9 -
      17 * PadeAdjacentSwitch.denominator 3 1 1 9 = 0 := by
  decide

end CollatzConjecture.PadeShiftIdentity

end


/-!
# Adjacent Padé forms at the place three cannot both vanish

Supporting component for paper277's Cycle Arithmetic growth argument.
The actual numerator identity is imported unchanged from its separate
author's PadeShiftIdentity. Original Padé machinery: paper277 section1
(with paper274); this is supporting formalization, not a growth theorem.

The argument here uses opposite signs of adjacent P(9) and positivity of
Q(9). It does not prove the general cross-product formula at z=-8 or the
Padé remainder, and does not duplicate the prime-cell cancellation API.
-/

namespace CollatzConjecture.PadeThreeNonvanishing

open Finset PadeAdjacentSwitch

/-- The actual denominator is positive at every nonnegative integer argument.
Its constant coefficient is already positive; no degree-domain assumption
or approximation estimate is needed. -/
theorem denominator_at_nat_pos (N p q r : ℕ) :
    0 < denominator N p q (r : ℤ) := by
  rw [denominator_at_nat]
  have hc : 0 < (p + q).choose p := Nat.choose_pos (by omega)
  have hs : (p + q).choose p ≤ denominatorSize N p q r := by
    change (p + q).choose p ≤ ∑ j ∈ range (q + 1),
      (p + q - j).choose p * (N - p - 1 + j).choose j * r ^ j
    simpa only [Nat.sub_zero, Nat.add_zero, Nat.choose_zero_right,
      pow_zero, mul_one] using
      (single_le_sum (f := fun j : ℕ =>
        (p + q - j).choose p * (N - p - 1 + j).choose j * r ^ j)
        (fun _ _ => Nat.zero_le _) (show 0 ∈ range (q + 1) by simp))
  exact_mod_cast hc.trans_le hs

/-- Positivity of the shifted numerator magnitude follows from the imported
actual-value identity and its nonvanishing theorem. -/
theorem shifted_size_pos {N p : ℕ} (hp : p < N) (q : ℕ) :
    0 < (shiftedNumeratorSize N p q 8 : ℤ) := by
  have h := abs_pos.mpr (PadeShiftIdentity.numerator_nine_ne_zero hp q)
  rw [PadeShiftIdentity.abs_numerator_nine hp q] at h
  exact h

def adjacentDeterminant (N p q : ℕ) (z : ℤ) : ℤ :=
  numerator N p q z * denominator N (p + 1) q z -
    numerator N (p + 1) q z * denominator N p q z

/-- At nine the determinant is a signed SUM of positive products, rather
than an unproved instance of the general monomial determinant formula. -/
theorem determinant_nine_signed {N p : ℕ} (hp : p + 1 < N) (q : ℕ) :
    (-1 : ℤ) ^ p * adjacentDeterminant N p q 9 =
      (shiftedNumeratorSize N p q 8 : ℤ) * denominator N (p + 1) q 9 +
      (shiftedNumeratorSize N (p + 1) q 8 : ℤ) * denominator N p q 9 := by
  change (-1 : ℤ) ^ p *
      (numerator N p q 9 * denominator N (p + 1) q 9 -
        numerator N (p + 1) q 9 * denominator N p q 9) = _
  rw [PadeShiftIdentity.numerator_nine_signed (show p < N by omega),
    PadeShiftIdentity.numerator_nine_signed hp, pow_succ]
  have hs : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) *
        ((shiftedNumeratorSize N p q 8 : ℤ) * denominator N (p + 1) q 9 +
          (shiftedNumeratorSize N (p + 1) q 8 : ℤ) * denominator N p q 9) := by ring
    _ = _ := by rw [hs, one_mul]

theorem determinant_nine_signed_pos {N p : ℕ} (hp : p + 1 < N) (q : ℕ) :
    0 < (-1 : ℤ) ^ p * adjacentDeterminant N p q 9 := by
  rw [determinant_nine_signed hp]
  exact add_pos
    (mul_pos (shifted_size_pos (show p < N by omega) q)
      (denominator_at_nat_pos N (p + 1) q 9))
    (mul_pos (shifted_size_pos hp q) (denominator_at_nat_pos N p q 9))

theorem determinant_nine_ne_zero {N p : ℕ} (hp : p + 1 < N) (q : ℕ) :
    adjacentDeterminant N p q 9 ≠ 0 := by
  intro h
  have hh := determinant_nine_signed_pos hp q
  rw [h, mul_zero] at hh
  omega

/-- The generic two-form selector can also be reused at the other place,
once its separately needed determinant is proved. -/
theorem two_forms_nonvanishing {A B C D x y : ℤ}
    (hdet : A * D - C * B ≠ 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    x * A - y * B ≠ 0 ∨ x * C - y * D ≠ 0 := by
  by_contra! h
  have hx : x * (A * D - C * B) = 0 := by
    linear_combination D * h.1 - B * h.2
  have hy : y * (A * D - C * B) = 0 := by
    linear_combination C * h.1 - A * h.2
  have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_right hdet
  have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_right hdet
  exact hxy.elim (fun h => h hx0) (fun h => h hy0)

def linearForm (N p q : ℕ) (x y : ℤ) : ℤ :=
  x * numerator N p q 9 - y * denominator N p q 9

/-- For actual P/Q at nine, one adjacent integer form is nonzero.
The coefficients are arbitrary integers, not both zero. -/
theorem adjacent_form_nonvanishing {N p : ℕ} (hp : p + 1 < N) (q : ℕ)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    linearForm N p q x y ≠ 0 ∨ linearForm N (p + 1) q x y ≠ 0 := by
  exact two_forms_nonvanishing (determinant_nine_ne_zero hp q) hxy

/-- Literal form used by paper277 at the place three. Neither the master
cofactor relation nor the Padé remainder is needed just for nonvanishing.
The separate divisibility owner supplies those inputs. -/
theorem place3_form_nonvanishing {N p : ℕ} (hp : p + 1 < N) (q L : ℕ)
    {b : ℤ} (hb : b ≠ 0) (c : ℤ) :
    linearForm N p q ((-1 : ℤ) ^ N * b * 2 ^ (L - 3 * N)) c ≠ 0 ∨
      linearForm N (p + 1) q ((-1 : ℤ) ^ N * b * 2 ^ (L - 3 * N)) c ≠ 0 := by
  apply adjacent_form_nonvanishing hp q
  left
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb)
    (pow_ne_zero _ (by norm_num))

/-- A real cancellation of the first integer form is resolved by its
adjacent degree. This is an arithmetic regression, not a Collatz cycle. -/
theorem first_form_zero_second_nonzero :
    linearForm 3 1 1 (-10) 17 = 0 ∧ linearForm 3 2 1 (-10) 17 = -4374 := by
  decide

#print axioms determinant_nine_signed
#print axioms determinant_nine_ne_zero
#print axioms adjacent_form_nonvanishing
#print axioms place3_form_nonvanishing
#print axioms first_form_zero_second_nonzero

end CollatzConjecture.PadeThreeNonvanishing
