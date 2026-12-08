import Mathlib
import Collatz.Community.Ledger.PrimeBlockPatternDenominators

/-!
# Dyadic composite block profiles cannot be integral cycles

Supporting proof under the existing Cycle Arithmetic / individual-norms part.
The complete result excludes actual positive block words, using a nonzero
cyclotomic norm derived from their bounded natural-height profile. No resultant nonvanishing,
forcing-unit or analytic estimate is supplied as a premise.

Precisely, let g=2^(J+1), J>=2, and read a cyclic profile 0<=eps<=H over
ZMod g. Each block is u++[a+eps(i+1)-eps(i)], with a>H and positive u.
Put q=sum(u)+a and K=(g/2)*2^H. If the two halves differ and K^2<=2^q, no
closed natural-number AffineWord trajectory has this word (`no_affine_cycle`).
When 3^(length(u)+1)<2^q and K^4<=2^q, the actual reduced root denominator b
satisfies 2^(g*q)<b^8. Every cyclic start has nonintegral root under K^2<=2^q.
Height bounds H>=3 allow seam variations outside the accepted balanced-window
exclusion. The binary integrality special case was already covered by
SingleWindowCycles and is not claimed as a new integer-family exclusion.

Credit: the actual-word construction and general block identities are reused
unchanged from BlockUnitDenominators and PrimeBlockPatternDenominators;
their binary-only proof interfaces are generalized here to all bounded heights.
The new step is the composite dyadic factor X^(g/2)+1, its internally
nonzero norm, and its surviving factor in the actual reduced denominator.

Connection to Collatz: this excludes a specified infinite family from the
still-unproved universal IntegralCycleWordExclusion, which is used by Cycle
Arithmetic to establish noNontrivialCycle. Arbitrary other candidate words
remain outside this theorem; noDivergentOrbit is also still open.
-/

set_option maxHeartbeats 2000000

namespace CollatzConjecture.DyadicBlock

open Polynomial Finset

noncomputable def modulus (J : ℕ) : ℤ[X] := X ^ (2 ^ J) + 1

theorem modulus_eq_cyclotomic (J : ℕ) :
    modulus J = cyclotomic (2 ^ (J + 1)) ℤ := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [modulus, Finset.sum_range_succ, add_comm]

theorem modulus_degree (J : ℕ) : (modulus J).natDegree = 2 ^ J := by
  simpa only [modulus, sub_neg_eq_add, map_neg, map_one] using
    natDegree_X_pow_sub_C (-1 : ℤ) (n := 2 ^ J)

theorem modulus_monic (J : ℕ) : (modulus J).Monic := by
  simpa only [modulus, C_neg, C_1, sub_neg_eq_add] using
    monic_X_pow_sub_C (-1 : ℤ) (by positivity : 2 ^ J ≠ 0)

theorem modulus_irreducible (J : ℕ) : Irreducible (modulus J) := by
  rw [modulus_eq_cyclotomic]
  exact cyclotomic.irreducible (by positivity)

theorem modulus_irreducible_rat (J : ℕ) :
    Irreducible ((modulus J).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (modulus_monic J).isPrimitive).mp (modulus_irreducible J)

/-- Low degree and the dyadic cyclotomic polynomial PROVE that the norm
certificate is nonzero. -/
theorem norm_ne_zero (J : ℕ) (P : ℤ[X]) (hP : P ≠ 0)
    (hdeg : P.natDegree < 2 ^ J) :
    (modulus J).resultant P ≠ 0 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hinj : Function.Injective f := Int.cast_injective
  have hPmap : P.map f ≠ 0 := by
    intro hz
    exact hP ((Polynomial.map_injective f hinj) (by simpa using hz))
  have hcop : IsCoprime ((modulus J).map f) (P.map f) := by
    refine (dvd_or_isCoprime _ _ (modulus_irreducible_rat J)).resolve_left ?_
    intro hd
    have h := natDegree_le_of_dvd hd hPmap
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      modulus_degree] at h
    omega
  have hres := Polynomial.resultant_ne_zero ((modulus J).map f) (P.map f) hcop
  have hmap :
      ((modulus J).map f).resultant (P.map f) = f ((modulus J).resultant P) := by
    simpa only [natDegree_map_eq_of_injective hinj] using
      Polynomial.resultant_map_map (modulus J) P (modulus J).natDegree P.natDegree f
  intro hz
  apply hres
  rw [hmap, hz, map_zero]

/-- A modular root pays the full norm even over rings with zero divisors.
The extra scalar d is retained, for actual source-numerator cancellation. -/
theorem norm_annihilated {R : Type*} [CommRing R] (J : ℕ) (P : ℤ[X])
    (z d : R) (hz : z ^ (2 ^ J) = -1)
    (hP : d * P.eval₂ (Int.castRingHom R) z = 0) :
    d * (((modulus J).resultant P : ℤ) : R) = 0 := by
  obtain ⟨U, V, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (modulus J) P
      (m := (modulus J).natDegree) (n := P.natDegree) le_rfl le_rfl
      (Or.inl (by rw [modulus_degree]; positivity))
  have heval := congrArg (fun Q : ℤ[X] => Q.eval₂ (Int.castRingHom R) z) hbez
  have hmod : (modulus J).eval₂ (Int.castRingHom R) z = 0 := by
    simp [modulus, hz]
  simp only [eval₂_add, eval₂_mul, eval₂_C, hmod, zero_mul, zero_add] at heval
  change P.eval₂ (Int.castRingHom R) z * V.eval₂ (Int.castRingHom R) z =
    (((modulus J).resultant P : ℤ) : R) at heval
  rw [← heval]
  calc
    _ = V.eval₂ (Int.castRingHom R) z * (d * P.eval₂ (Int.castRingHom R) z) := by ring
    _ = 0 := by rw [hP, mul_zero]

/-- A polynomial with m coefficients bounded by C has size at most m*C on the
unit circle. -/
theorem eval_norm_le (m C : ℕ) (P : ℤ[X]) (hdeg : P.natDegree < m)
    (hcoeff : ∀ i < m, |P.coeff i| ≤ (C : ℤ)) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖P.eval₂ (Int.castRingHom ℂ) z‖ ≤ (m * C : ℕ) := by
  rw [eval₂_eq_sum_range' (Int.castRingHom ℂ) hdeg z]
  calc
    _ ≤ ∑ i ∈ range m, ‖((P.coeff i : ℤ) : ℂ) * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, (C : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_intCast]
      exact_mod_cast hcoeff i (mem_range.mp hi)
    _ = _ := by simp

private theorem norm_multiset_prod_le (s : Multiset ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ z ∈ s, ‖z‖ ≤ C) : ‖s.prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    simpa only [mul_comm] using
      mul_le_mul (hs z (by simp)) (ih (fun x hx => hs x (by simp [hx])))
        (norm_nonneg _) hC

/-- Every dyadic cyclotomic norm of an m-coefficient polynomial bounded by C
has absolute value at most (m*C)^m. -/
theorem norm_le (J C : ℕ) (P : ℤ[X]) (hdeg : P.natDegree < 2 ^ J)
    (hcoeff : ∀ i < 2 ^ J, |P.coeff i| ≤ (C : ℤ)) :
    ((modulus J).resultant P).natAbs ≤ (2 ^ J * C) ^ (2 ^ J) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let Q := (modulus J).map f
  let W := P.map f
  have hmonic : Q.Monic := (modulus_monic J).map f
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hdegQ : Q.natDegree = 2 ^ J := by
    dsimp [Q]
    rw [natDegree_map_eq_of_injective Int.cast_injective, modulus_degree]
  have hdegW : W.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective P
  have hcast :
      Q.resultant W = (((modulus J).resultant P : ℤ) : ℂ) := by
    have hinj : Function.Injective f := Int.cast_injective
    change ((modulus J).map f).resultant (P.map f)
      ((modulus J).map f).natDegree (P.map f).natDegree = f ((modulus J).resultant P)
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
    exact Polynomial.resultant_map_map (modulus J) P (modulus J).natDegree P.natDegree f
  have hprod : (((modulus J).resultant P : ℤ) : ℂ) =
      (Q.roots.map W.eval).prod := by
    rw [← hcast]
    simpa only [hdegW, hmonic.leadingCoeff, one_pow, one_mul] using
      Polynomial.resultant_eq_prod_eval Q W W.natDegree le_rfl hsplit
  have hroot : ∀ z ∈ Q.roots, ‖W.eval z‖ ≤ (2 ^ J * C : ℕ) := by
    intro z hz
    have hzr := (Polynomial.mem_roots hmonic.ne_zero).mp hz
    have hzpow : z ^ (2 ^ J) = -1 := by
      have he := hzr
      change Q.eval z = 0 at he
      dsimp [Q, modulus] at he
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one] at he
      linear_combination he
    have hzpow' : z ^ (2 ^ J * 2) = 1 := by
      rw [pow_mul, hzpow]
      norm_num
    have hznorm := Complex.norm_eq_one_of_pow_eq_one hzpow' (by positivity)
    have h := eval_norm_le (2 ^ J) C P hdeg hcoeff z hznorm
    simpa only [W, eval_map] using h
  have hn := norm_multiset_prod_le (Q.roots.map W.eval)
    (2 ^ J * C : ℕ) (by positivity) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      exact hroot x hx)
  have hcard : (Q.roots.map W.eval).card = 2 ^ J := by
    rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots, hdegQ]
  rw [hcard, ← hprod, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast] at hn
  exact_mod_cast hn



/-- Difference of the two dyadic-character halves, reduced modulo X^m+1. -/
noncomputable def profile (m : ℕ) (h : ℕ → ℕ) : ℤ[X] :=
  ∑ i ∈ range m, monomial i ((2 : ℤ) ^ h i - 2 ^ h (i + m))

theorem profile_coeff (m n : ℕ) (h : ℕ → ℕ) :
    (profile m h).coeff n = if n < m then (2 : ℤ) ^ h n - 2 ^ h (n + m) else 0 := by
  classical
  simp only [profile, finsetSum_coeff, coeff_monomial]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [mem_range]

theorem profile_degree {m : ℕ} (hm : 0 < m) (h : ℕ → ℕ) :
    (profile m h).natDegree < m := by
  have hle : (profile m h).natDegree ≤ m - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr (by
      intro n hn
      rw [profile_coeff, ite_eq_right (by omega : ¬ n < m)])
  omega

theorem profile_coeff_bound {m H : ℕ} (h : ℕ → ℕ) (hh : ∀ i, h i ≤ H)
    (i : ℕ) : |(profile m h).coeff i| ≤ (2 : ℤ) ^ H := by
  rw [profile_coeff]
  split_ifs
  · have hi : (2 : ℤ) ^ h i ≤ 2 ^ H := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (hh i))
    have him : (2 : ℤ) ^ h (i + m) ≤ 2 ^ H := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (hh (i + m)))
    exact abs_le.mpr ⟨by linarith [show 0 ≤ (2 : ℤ) ^ h i by positivity],
      by linarith [show 0 ≤ (2 : ℤ) ^ h (i + m) by positivity]⟩
  · simp

theorem profile_ne_zero {m : ℕ} (h : ℕ → ℕ)
    (hne : ∃ i < m, h i ≠ h (i + m)) : profile m h ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := hne
  intro hz
  have hc := congrArg (fun P : ℤ[X] => P.coeff i) hz
  rw [profile_coeff, ite_eq_left hi, coeff_zero] at hc
  have he : (2 : ℤ) ^ h i = 2 ^ h (i + m) := sub_eq_zero.mp hc
  exact hne ((pow_right_injective₀ (by decide : 0 < (2 : ℤ)) (by decide)) he)

theorem profile_eval {R : Type*} [CommRing R] (m : ℕ) (h : ℕ → ℕ) (z : R) :
    (profile m h).eval₂ (Int.castRingHom R) z =
      ∑ i ∈ range m, ((2 : R) ^ h i - 2 ^ h (i + m)) * z ^ i := by
  simp only [profile, eval₂_finsetSum, eval₂_monomial]
  apply sum_congr rfl
  intro i _
  simp

/-- The complete natural-height character on 2m slots reduces to the signed
half-profile when z^m=-1. No unit assumption on its value is imposed. -/
theorem character_eq_profile {R : Type*} [CommRing R] (m : ℕ)
    (h : ℕ → ℕ) (z : R) (hz : z ^ m = -1) :
    (∑ i ∈ range (2 * m), (2 : R) ^ h i * z ^ i) =
      (profile m h).eval₂ (Int.castRingHom R) z := by
  rw [show 2 * m = m + m by omega, sum_range_add, profile_eval]
  simp_rw [pow_add, hz]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Nat.add_comm m i]
  ring

/-- The signed half-profile has a nonzero bounded integer norm for every
dyadic m, derived solely from the actual unequal bounded-height halves. -/
theorem profile_norm (J H : ℕ) (h : ℕ → ℕ) (hh : ∀ i, h i ≤ H)
    (hne : ∃ i < 2 ^ J, h i ≠ h (i + 2 ^ J)) :
    (modulus J).resultant (profile (2 ^ J) h) ≠ 0 ∧
    ((modulus J).resultant (profile (2 ^ J) h)).natAbs ≤
      (2 ^ J * 2 ^ H) ^ (2 ^ J) :=
  ⟨norm_ne_zero J _ (profile_ne_zero h hne) (profile_degree (by positivity) h),
    norm_le J (2 ^ H) _ (profile_degree (by positivity) h)
      (fun i _ => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using profile_coeff_bound h hh i)⟩

/-- The upper dyadic cyclotomic factor divides the complete return divisor. -/
theorem top_factor_dvd (A B m : ℕ) :
    A ^ m + B ^ m ∣ A ^ (2 * m) - B ^ (2 * m) := by
  refine ⟨A ^ m - B ^ m, ?_⟩
  rw [show 2 * m = m * 2 by omega, pow_mul, pow_mul]
  exact Nat.pow_two_sub_pow_two _ _

/-- Full cancellation with the actual numerator, retaining arbitrary
nonunit factors via the integer resultant certificate. -/
theorem top_factor_dvd_den_mul_norm (J A B W N b : ℕ) (h : ℕ → ℕ)
    (hB : Nat.Coprime B (A ^ (2 ^ J) + B ^ (2 ^ J)))
    (hcancel : A ^ (2 ^ J) + B ^ (2 ^ J) ∣ b * N)
    (hnum : 2 ^ h 0 * N = W * BlockUnit.weightedSum A B h (2 * 2 ^ J)) :
    A ^ (2 ^ J) + B ^ (2 ^ J) ∣
      b * W * ((modulus J).resultant (profile (2 ^ J) h)).natAbs := by
  let m := 2 ^ J
  let G := A ^ m + B ^ m
  let R := ZMod G
  let β : Rˣ := ZMod.unitOfCoprime B hB
  have hβ : (↑β : R) = (B : R) := ZMod.coe_unitOfCoprime B hB
  have hBunit : IsUnit (B : R) := (ZMod.isUnit_iff_coprime B G).mpr hB
  let z : R := (A : R) * ↑(β⁻¹)
  have hA : (A : R) = z * (B : R) := by
    dsimp [z]
    rw [← hβ]
    simp [mul_assoc]
  have hGzero : (G : R) = 0 := (ZMod.natCast_eq_zero_iff G G).mpr (dvd_refl G)
  have hroot : z ^ m = -1 := by
    have he : (B : R) ^ m * (z ^ m + 1) = (G : R) := by
      dsimp [G]
      push_cast
      rw [hA, mul_pow]
      ring
    have h0 : z ^ m + 1 = 0 :=
      (hBunit.pow m).mul_right_eq_zero.mp (he.trans hGzero)
    linear_combination h0
  have hchar := character_eq_profile m h z hroot
  have hweight := BlockUnit.weightedSum_cast_mul (R := R) A B h (2 * m) z hA
  rw [hchar] at hweight
  have hbN : (b : R) * (N : R) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (b * N) G).mpr hcancel
    simpa only [Nat.cast_mul] using hz
  have hnr : (2 : R) ^ h 0 * (N : R) =
      (W : R) * (BlockUnit.weightedSum A B h (2 * m) : R) := by
    have hncast := congrArg (fun x : ℕ => (x : R)) hnum
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, m] using hncast
  have he : ((b : R) * W) * ((B : R) ^ (2 * m) *
      (profile m h).eval₂ (Int.castRingHom R) z) = 0 := by
    calc
      _ = (b : R) * W * ((B : R) *
            (BlockUnit.weightedSum A B h (2 * m) : R)) := by rw [hweight]
      _ = (B : R) * (b : R) * ((W : R) *
            (BlockUnit.weightedSum A B h (2 * m) : R)) := by ring
      _ = (B : R) * (b : R) * ((2 : R) ^ h 0 * (N : R)) := by rw [← hnr]
      _ = (B : R) * (2 : R) ^ h 0 * ((b : R) * N) := by ring
      _ = 0 := by rw [hbN, mul_zero]
  have hP : ((b : R) * W) * (profile m h).eval₂ (Int.castRingHom R) z = 0 := by
    apply (hBunit.pow (2 * m)).mul_left_eq_zero.mp
    convert he using 1
    ring
  have hres := norm_annihilated J (profile m h) z ((b : R) * W) hroot hP
  have hdiv : (G : ℤ) ∣ ((b * W : ℕ) : ℤ) *
      (modulus J).resultant (profile m h) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ G).mp
    simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hres
  have hn := Int.natCast_dvd.mp hdiv
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, m, G] using hn

/-- A bounded nonunit loss still forces an exponential denominator bound.
The raw inequality is the actual surviving upper cyclotomic factor. -/
theorem eighth_power_gt_of_loss_bound {A m k W L b : ℕ}
    (hA : 0 < A) (hm : 4 ≤ m) (hW : W ≤ A ^ 2)
    (hL : L ≤ k ^ m) (hsize : k ^ 4 ≤ A)
    (hraw : A ^ m < b * W * L) : A ^ (2 * m) < b ^ 8 := by
  have hL4 : L ^ 4 ≤ A ^ m := by
    calc
      L ^ 4 ≤ (k ^ m) ^ 4 := Nat.pow_le_pow_left hL 4
      _ = (k ^ 4) ^ m := by simp only [← pow_mul]; congr 1; omega
      _ ≤ A ^ m := Nat.pow_le_pow_left hsize m
  have hW4 : W ^ 4 ≤ A ^ 8 := by
    calc
      W ^ 4 ≤ (A ^ 2) ^ 4 := Nat.pow_le_pow_left hW 4
      _ = A ^ 8 := by rw [← pow_mul]
  have hmain : A ^ (4 * m) < b ^ 4 * A ^ (m + 8) := by
    calc
      A ^ (4 * m) = (A ^ m) ^ 4 := by rw [← pow_mul]; congr 1; omega
      _ < (b * W * L) ^ 4 := Nat.pow_lt_pow_left hraw (by decide)
      _ = b ^ 4 * W ^ 4 * L ^ 4 := by simp only [mul_pow]
      _ ≤ b ^ 4 * A ^ 8 * A ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (b ^ 4) hW4) hL4
      _ = b ^ 4 * A ^ (m + 8) := by rw [pow_add]; ring
  have hless : A ^ m < b ^ 4 := by
    apply (Nat.mul_lt_mul_right (pow_pos hA (m + 8))).mp
    calc
      A ^ m * A ^ (m + 8) = A ^ (m + (m + 8)) := (pow_add _ _ _).symm
      _ ≤ A ^ (4 * m) := Nat.pow_le_pow_right hA (by omega)
      _ < b ^ 4 * A ^ (m + 8) := hmain
  calc
    A ^ (2 * m) = (A ^ m) ^ 2 := by rw [← pow_mul]; congr 1; omega
    _ < (b ^ 4) ^ 2 := Nat.pow_lt_pow_left hless (by decide)
    _ = b ^ 8 := by rw [← pow_mul]

/-- For integrality exclusion alone, the coefficient budget k^2<=A suffices.
Squaring avoids any need to round m/2 or assume m is even. -/
theorem den_ne_one_of_loss_bound {A m k W L b : ℕ}
    (hA : 0 < A) (hm : 4 ≤ m) (hW : W ≤ A ^ 2)
    (hL : L ≤ k ^ m) (hsize : k ^ 2 ≤ A)
    (hraw : A ^ m < b * W * L) : b ≠ 1 := by
  intro he
  rw [he, one_mul] at hraw
  have hL2 : L ^ 2 ≤ A ^ m := by
    calc
      L ^ 2 ≤ (k ^ m) ^ 2 := Nat.pow_le_pow_left hL 2
      _ = (k ^ 2) ^ m := by simp only [← pow_mul]; congr 1; omega
      _ ≤ A ^ m := Nat.pow_le_pow_left hsize m
  have hcap : W ^ 2 * L ^ 2 ≤ A ^ (2 * m) := by
    calc
      W ^ 2 * L ^ 2 ≤ (A ^ 2) ^ 2 * A ^ m :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hW 2) hL2
      _ = A ^ (m + 4) := by rw [← pow_mul, pow_add]; ring
      _ ≤ A ^ (2 * m) := Nat.pow_le_pow_right hA (by omega)
  have hlt : A ^ (2 * m) < W ^ 2 * L ^ 2 := by
    calc
      A ^ (2 * m) = (A ^ m) ^ 2 := by rw [← pow_mul]; congr 1; omega
      _ < (W * L) ^ 2 := Nat.pow_lt_pow_left hraw (by decide)
      _ = W ^ 2 * L ^ 2 := mul_pow _ _ _
  exact (not_lt_of_ge hcap) hlt

/-! Wider seam heights: the imported definitions work for all natural
profiles. These identities remove the binary restriction from their proofs. -/

theorem prefix_sum (u : List ℕ) {a H : ℕ} {h : ℕ → ℕ}
    (ha : H < a) (hh : ∀ j, h j ≤ H) (n : ℕ) :
    (BlockUnit.prefixWord u a h n).sum + h 0 = n * (u.sum + a) + h n := by
  induction n with
  | zero => simp [BlockUnit.prefixWord]
  | succ n ih =>
    have hb : (BlockUnit.block u a (h n) (h (n + 1))).sum + h n =
        u.sum + a + h (n + 1) := by
      simp only [BlockUnit.block, List.sum_append, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      have hn := hh n
      omega
    simp only [BlockUnit.prefixWord, List.sum_append, Nat.add_mul, Nat.one_mul]
    omega

theorem prefix_positive {u : List ℕ} {a H : ℕ} {h : ℕ → ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hh : ∀ j, h j ≤ H) (n : ℕ) :
    ∀ x ∈ BlockUnit.prefixWord u a h n, 0 < x := by
  induction n with
  | zero => simp [BlockUnit.prefixWord]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hu x hx
      · have he : x = a + h (n + 1) - h n := List.mem_singleton.mp hx
        have hn := hh n
        omega

/-- The same actual numerator identity, with the binary restriction removed.
Proof uses the accepted block numerator/append identities unchanged. -/
theorem prefix_numerator (u : List ℕ) {a H : ℕ} {h : ℕ → ℕ}
    (ha : H < a) (hh : ∀ j, h j ≤ H) (n : ℕ) :
    2 ^ h 0 * wordNumerator (BlockUnit.prefixWord u a h n) =
      wordNumerator (BlockUnit.base u a) *
        BlockUnit.weightedSum (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) h n := by
  induction n with
  | zero => simp [BlockUnit.prefixWord, wordNumerator, BlockUnit.weightedSum]
  | succ n ih =>
    have hs := prefix_sum u ha hh n
    have hp : 2 ^ h 0 * 2 ^ (BlockUnit.prefixWord u a h n).sum =
        (2 ^ (u.sum + a)) ^ n * 2 ^ h n := by
      rw [← pow_add, Nat.add_comm (h 0), hs, pow_add,
        Nat.mul_comm n (u.sum + a), pow_mul]
    simp only [BlockUnit.prefixWord, wordNumerator_append, BlockUnit.block_length,
      BlockUnit.block_wordNumerator, BlockUnit.weightedSum]
    calc
      _ = 3 ^ (u.length + 1) *
          (2 ^ h 0 * wordNumerator (BlockUnit.prefixWord u a h n)) +
          wordNumerator (BlockUnit.base u a) *
            (2 ^ h 0 * 2 ^ (BlockUnit.prefixWord u a h n).sum) := by ring
      _ = _ := by rw [ih, hp]; ring

theorem word_sum {g H : ℕ} (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : H < a) (hb : ∀ i, eps i ≤ H) :
    (PrimeBlock.word u a eps).sum = g * (u.sum + a) := by
  have hs := prefix_sum u ha (fun j => hb (j : ZMod g)) g
  have hc := PrimeBlock.height_closed eps
  change (BlockUnit.prefixWord u a (PrimeBlock.height eps) g).sum +
    PrimeBlock.height eps 0 = g * (u.sum + a) + PrimeBlock.height eps g at hs
  rw [hc] at hs
  exact Nat.add_right_cancel hs

theorem word_positive {g H : ℕ} {u : List ℕ} {a : ℕ} {eps : ZMod g → ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hb : ∀ i, eps i ≤ H) :
    ∀ x ∈ PrimeBlock.word u a eps, 0 < x :=
  prefix_positive hu ha (fun j => hb (j : ZMod g)) g

theorem word_cycleDenominator {g H : ℕ} (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : H < a) (hb : ∀ i, eps i ≤ H) :
    cycleDenominator (PrimeBlock.word u a eps) =
      ((2 : ℤ) ^ (u.sum + a)) ^ g - ((3 : ℤ) ^ (u.length + 1)) ^ g := by
  simp only [cycleDenominator, PrimeBlock.word_length, word_sum u eps ha hb,
    Nat.mul_comm g (u.sum + a), Nat.mul_comm g (u.length + 1), pow_mul]

theorem word_cycleDenominatorNat {g H : ℕ} (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : H < a) (hb : ∀ i, eps i ≤ H) :
    cycleDenominatorNat (PrimeBlock.word u a eps) =
      (2 ^ (u.sum + a)) ^ g - (3 ^ (u.length + 1)) ^ g := by
  simp only [cycleDenominatorNat, PrimeBlock.word_length, word_sum u eps ha hb,
    Nat.mul_comm g (u.sum + a), Nat.mul_comm g (u.length + 1), pow_mul]

theorem word_cycleDenominator_pos {g H : ℕ} [NeZero g]
    (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    0 < cycleDenominator (PrimeBlock.word u a eps) := by
  rw [word_cycleDenominator u eps ha hb]
  apply sub_pos.mpr
  exact_mod_cast (Nat.pow_lt_pow_left hgap (NeZero.ne g))

theorem word_numerator_identity {g H : ℕ} (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : H < a) (hb : ∀ i, eps i ≤ H) :
    2 ^ eps 0 * wordNumerator (PrimeBlock.word u a eps) =
      wordNumerator (BlockUnit.base u a) *
        BlockUnit.weightedSum (2 ^ (u.sum + a)) (3 ^ (u.length + 1))
          (PrimeBlock.height eps) g := by
  have hh : ∀ j, PrimeBlock.height eps j ≤ H := fun j => hb (j : ZMod g)
  simpa only [PrimeBlock.word, PrimeBlock.height_zero] using
    prefix_numerator u (h := PrimeBlock.height eps) ha hh g

/-- The upper dyadic factor survives cancellation in the actual word's
reduced root denominator, up to the explicitly bounded integer norm. -/
theorem word_top_factor_dvd_den_mul_norm (J : ℕ) {H : ℕ} (u : List ℕ) {a : ℕ}
    (eps : ZMod (2 * 2 ^ J) → ℕ) (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    (2 ^ (u.sum + a)) ^ (2 ^ J) + (3 ^ (u.length + 1)) ^ (2 ^ J) ∣
      (cycleRoot (PrimeBlock.word u a eps)).den * wordNumerator (BlockUnit.base u a) *
        ((modulus J).resultant (profile (2 ^ J) (PrimeBlock.height eps))).natAbs := by
  let A := 2 ^ (u.sum + a)
  let B := 3 ^ (u.length + 1)
  let w := PrimeBlock.word u a eps
  let G := A ^ (2 ^ J) + B ^ (2 ^ J)
  have hd : 0 < cycleDenominator w :=
    word_cycleDenominator_pos u eps ha hb hgap
  have hGD : G ∣ cycleDenominatorNat w := by
    rw [word_cycleDenominatorNat u eps ha hb]
    exact top_factor_dvd A B (2 ^ J)
  have hG3 : Nat.Coprime G 3 :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hGD).symm
  apply top_factor_dvd_den_mul_norm J A B
    (wordNumerator (BlockUnit.base u a)) (wordNumerator w) (cycleRoot w).den
    (PrimeBlock.height eps)
    (hG3.pow_right (u.length + 1)).symm
    (hGD.trans (BlockUnit.cycle_denominator_dvd_den_mul_numerator w hd))
  simpa only [PrimeBlock.height_zero] using word_numerator_identity u eps ha hb

/-- The single base numerator is uniformly smaller than the square of A.
This estimate comes from positivity of its actual exponent word. -/
theorem base_numerator_lt_square {u : List ℕ} {a : ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 0 < a)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    wordNumerator (BlockUnit.base u a) < (2 ^ (u.sum + a)) ^ 2 := by
  have hbase : ∀ x ∈ BlockUnit.base u a, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hu x hx
    · have hx' := List.mem_singleton.mp hx
      omega
  have hcap := wordNumerator_lt_pow_excess (BlockUnit.base u a) hbase
  simp only [BlockUnit.base, List.length_append, List.length_singleton, List.sum_append,
    List.sum_singleton] at hcap
  calc
    wordNumerator (BlockUnit.base u a) <
      2 ^ (u.sum + a - (u.length + 1)) * 3 ^ (u.length + 1) := hcap
    _ ≤ 2 ^ (u.sum + a) * 3 ^ (u.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ < 2 ^ (u.sum + a) * 2 ^ (u.sum + a) :=
      Nat.mul_lt_mul_of_pos_left hgap (by positivity)
    _ = (2 ^ (u.sum + a)) ^ 2 := by ring

/-- Actual cycle-root denominators for all unequal-half bounded-height dyadic
profiles grow exponentially, under the explicit base-clock size threshold.
No resultant nonvanishing, unit, or loss-bound premise is supplied by callers. -/
theorem denominator_eighth_power_exp_bound {J H : ℕ} {u : List ℕ} {a : ℕ}
    {eps : ZMod (2 * 2 ^ J) → ℕ} (hJ : 2 ≤ J)
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hne : ∃ i < 2 ^ J, PrimeBlock.height eps i ≠ PrimeBlock.height eps (i + 2 ^ J))
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (2 ^ J * 2 ^ H) ^ 4 ≤ 2 ^ (u.sum + a)) :
    2 ^ ((2 * 2 ^ J) * (u.sum + a)) <
      (cycleRoot (PrimeBlock.word u a eps)).den ^ 8 := by
  let A := 2 ^ (u.sum + a)
  let B := 3 ^ (u.length + 1)
  let m := 2 ^ J
  let W := wordNumerator (BlockUnit.base u a)
  let L := ((modulus J).resultant (profile m (PrimeBlock.height eps))).natAbs
  let b := (cycleRoot (PrimeBlock.word u a eps)).den
  have hnorm := profile_norm J H (PrimeBlock.height eps)
    (fun j => hb (j : ZMod (2 * 2 ^ J))) hne
  have hLpos : 0 < L := Int.natAbs_pos.mpr hnorm.1
  have hWpos : 0 < W := wordNumerator_pos (by simp [BlockUnit.base])
  have hbpos : 0 < b := (cycleRoot (PrimeBlock.word u a eps)).den_pos
  have hdiv := word_top_factor_dvd_den_mul_norm J u eps ha hb hgap
  have hraw : A ^ m < b * W * L := by
    calc
      A ^ m < A ^ m + B ^ m := Nat.lt_add_of_pos_right (by positivity)
      _ ≤ b * W * L := Nat.le_of_dvd (by positivity) hdiv
  have hm : 4 ≤ m := by
    change 2 ^ 2 ≤ 2 ^ J
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hJ
  have hbound := eighth_power_gt_of_loss_bound (by positivity : 0 < A) hm
    (base_numerator_lt_square hu (by omega) hgap).le hnorm.2 hsize hraw
  simpa only [A, m, b, ← pow_mul, Nat.mul_comm (u.sum + a)] using hbound

/-- This whole actual candidate-cycle family is nonintegral already under
the weaker square threshold ((g/2)*2^H)^2<=2^q. -/
theorem no_integral_root {J H : ℕ} {u : List ℕ} {a : ℕ}
    {eps : ZMod (2 * 2 ^ J) → ℕ} (hJ : 2 ≤ J)
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hne : ∃ i < 2 ^ J, PrimeBlock.height eps i ≠ PrimeBlock.height eps (i + 2 ^ J))
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (2 ^ J * 2 ^ H) ^ 2 ≤ 2 ^ (u.sum + a)) :
    (cycleRoot (PrimeBlock.word u a eps)).den ≠ 1 := by
  let A := 2 ^ (u.sum + a)
  let B := 3 ^ (u.length + 1)
  let m := 2 ^ J
  let W := wordNumerator (BlockUnit.base u a)
  let L := ((modulus J).resultant (profile m (PrimeBlock.height eps))).natAbs
  let b := (cycleRoot (PrimeBlock.word u a eps)).den
  have hnorm := profile_norm J H (PrimeBlock.height eps)
    (fun j => hb (j : ZMod (2 * 2 ^ J))) hne
  have hLpos : 0 < L := Int.natAbs_pos.mpr hnorm.1
  have hWpos : 0 < W := wordNumerator_pos (by simp [BlockUnit.base])
  have hbpos : 0 < b := (cycleRoot (PrimeBlock.word u a eps)).den_pos
  have hdiv := word_top_factor_dvd_den_mul_norm J u eps ha hb hgap
  have hraw : A ^ m < b * W * L := by
    calc
      A ^ m < A ^ m + B ^ m := Nat.lt_add_of_pos_right (by positivity)
      _ ≤ b * W * L := Nat.le_of_dvd (by positivity) hdiv
  have hm : 4 ≤ m := by
    change 2 ^ 2 ≤ 2 ^ J
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hJ
  exact den_ne_one_of_loss_bound (by positivity : 0 < A) hm
    (base_numerator_lt_square hu (by omega) hgap).le hnorm.2 hsize hraw

/-- All cyclic starts of the actual word are excluded as well. -/
theorem no_integral_rotated_root {J H : ℕ} {u : List ℕ} {a : ℕ}
    {eps : ZMod (2 * 2 ^ J) → ℕ} (hJ : 2 ≤ J)
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hne : ∃ i < 2 ^ J, PrimeBlock.height eps i ≠ PrimeBlock.height eps (i + 2 ^ J))
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (2 ^ J * 2 ^ H) ^ 2 ≤ 2 ^ (u.sum + a)) (j : ℕ) :
    (cycleRoot ((PrimeBlock.word u a eps).rotate j)).den ≠ 1 := by
  rw [cycleRoot_den_list_rotate (PrimeBlock.word u a eps) j
    (word_cycleDenominator_pos u eps ha hb hgap)]
  exact no_integral_root hJ hu ha hb hne hgap hsize

/-- Direct exclusion of actual closed natural-number trajectories. The
contracting-base inequality is now derived from the alleged closure. -/
theorem no_affine_cycle {J H : ℕ} {u : List ℕ} {a : ℕ}
    {eps : ZMod (2 * 2 ^ J) → ℕ} (hJ : 2 ≤ J)
    (hu : ∀ t ∈ u, 0 < t) (ha : H < a) (hb : ∀ i, eps i ≤ H)
    (hne : ∃ i < 2 ^ J, PrimeBlock.height eps i ≠ PrimeBlock.height eps (i + 2 ^ J))
    (hsize : (2 ^ J * 2 ^ H) ^ 2 ≤ 2 ^ (u.sum + a)) (x : ℕ) :
    ¬ AffineWord (PrimeBlock.word u a eps) x x := by
  intro hloop
  have hw : PrimeBlock.word u a eps ≠ [] := by
    intro he
    have hl := PrimeBlock.word_length u a eps
    rw [he, List.length_nil] at hl
    have hp : 0 < (2 * 2 ^ J) * (u.length + 1) := by positivity
    omega
  have hd := cycleDenominator_pos_of_affineWord hw hloop
  rw [word_cycleDenominator u eps ha hb] at hd
  have hpow : (3 ^ (u.length + 1) : ℕ) ^ (2 * 2 ^ J) <
      (2 ^ (u.sum + a)) ^ (2 * 2 ^ J) := by
    exact_mod_cast (sub_pos.mp hd)
  have hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a) := by
    by_contra! h
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left h (2 * 2 ^ J))
  have hn := no_integral_root hJ hu ha hb hne hgap hsize
  have hr := cycleRoot_of_affineWord hw hloop
  apply hn
  rw [hr]
  simp

/-- A genuinely nonbinary seam profile. It has both signed height-three
deviations at every proper block shift. -/
def sampleHeight (i : ZMod 8) : ℕ := [0, 0, 0, 3, 0, 3, 3, 1].getD i.val 0

theorem sampleHeight_bound : ∀ i : ZMod 8, sampleHeight i ≤ 3 := by decide

theorem sampleHeight_unequal : ∃ i < 2 ^ 2,
    PrimeBlock.height sampleHeight i ≠ PrimeBlock.height sampleHeight (i + 2 ^ 2) := by
  exact ⟨1, by decide, by decide⟩

def sampleWord : List ℕ := PrimeBlock.word [1, 1, 1, 1, 2, 2] 4 sampleHeight

theorem sample_word_clock : sampleWord.length = 56 ∧ sampleWord.sum = 96 := by decide

/-- The new exclusion applies to this nonbinary actual word. -/
theorem sample_nonintegral : (cycleRoot sampleWord).den ≠ 1 := by
  exact no_integral_root (J := 2) (H := 3) (by decide) (by simp) (by decide)
    sampleHeight_bound sampleHeight_unequal (by norm_num) (by norm_num)

/-- At EVERY proper balanced clock length 7,14,...,49 this actual word
meets BOTH signed deviation requirements of SingleWindowCycles. Thus that
necessary-condition theorem does not itself exclude this control word. -/
theorem sample_all_balanced_deviations : ∀ t : Fin 7,
    (∃ i : Fin 56, 12 * (t.val + 1) + 3 ≤
      ((sampleWord.rotate i.val).take (7 * (t.val + 1))).sum) ∧
    (∃ i : Fin 56, ((sampleWord.rotate i.val).take (7 * (t.val + 1))).sum + 3 ≤
      12 * (t.val + 1)) := by decide

end CollatzConjecture.DyadicBlock

#print axioms CollatzConjecture.DyadicBlock.norm_ne_zero
#print axioms CollatzConjecture.DyadicBlock.norm_annihilated
#print axioms CollatzConjecture.DyadicBlock.norm_le
#print axioms CollatzConjecture.DyadicBlock.character_eq_profile
#print axioms CollatzConjecture.DyadicBlock.profile_norm
#print axioms CollatzConjecture.DyadicBlock.top_factor_dvd_den_mul_norm
#print axioms CollatzConjecture.DyadicBlock.eighth_power_gt_of_loss_bound
#print axioms CollatzConjecture.DyadicBlock.den_ne_one_of_loss_bound
#print axioms CollatzConjecture.DyadicBlock.word_top_factor_dvd_den_mul_norm
#print axioms CollatzConjecture.DyadicBlock.denominator_eighth_power_exp_bound
#print axioms CollatzConjecture.DyadicBlock.no_integral_root
#print axioms CollatzConjecture.DyadicBlock.no_integral_rotated_root
#print axioms CollatzConjecture.DyadicBlock.no_affine_cycle
#print axioms CollatzConjecture.DyadicBlock.sample_nonintegral
#print axioms CollatzConjecture.DyadicBlock.sample_all_balanced_deviations
