import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# Rotated cycle numerator polynomials and local ideals

The scalar numerator formula lifts to an integer polynomial rotation identity.
At a root of the shape polynomial in any ring where two is a unit, all rotated
numerators are associated. This includes local quotient rings with zero divisors.
-/

namespace CollatzConjecture.RotatedNumeratorPolynomial

open Polynomial

noncomputable def numeratorPolynomial : List ℕ → Polynomial ℤ
  | [] => 0
  | a :: w => X ^ w.length + (2 : Polynomial ℤ) ^ a * numeratorPolynomial w

theorem eval_three (w : List ℕ) :
    Polynomial.eval 3 (numeratorPolynomial w) = (wordNumerator w : ℤ) := by
  induction w with
  | nil => simp [numeratorPolynomial, wordNumerator]
  | cons a w ih => simp [numeratorPolynomial, wordNumerator, ih]

theorem numeratorPolynomial_append (u v : List ℕ) :
    numeratorPolynomial (u ++ v) =
      X ^ v.length * numeratorPolynomial u +
        (2 : Polynomial ℤ) ^ u.sum * numeratorPolynomial v := by
  induction u with
  | nil => simp [numeratorPolynomial]
  | cons a u ih =>
    simp only [List.cons_append, numeratorPolynomial, List.length_append,
      List.sum_cons, pow_add, ih]
    ring

theorem rotation_identity (a : ℕ) (w : List ℕ) :
    (2 : Polynomial ℤ) ^ a * numeratorPolynomial (w ++ [a]) -
      X * numeratorPolynomial (a :: w) =
      (2 : Polynomial ℤ) ^ (a + w.sum) - X ^ (w.length + 1) := by
  rw [numeratorPolynomial_append]
  simp [numeratorPolynomial, pow_add, pow_succ]
  ring

noncomputable def value {R : Type*} [CommRing R] (z : R) (w : List ℕ) : R :=
  Polynomial.eval₂RingHom (Int.castRingHom R) z (numeratorPolynomial w)

theorem value_cons {R : Type*} [CommRing R] (z : R) (a : ℕ) (w : List ℕ) :
    value z (a :: w) = z ^ w.length + (2 : R) ^ a * value z w := by
  have hx : Polynomial.eval₂RingHom (Int.castRingHom R) z X = z := by simp
  have ht : Polynomial.eval₂RingHom (Int.castRingHom R) z (2 : Polynomial ℤ) = 2 := by norm_num
  simp only [value, numeratorPolynomial, map_add, map_mul, map_pow, ht, hx]

theorem value_rotation_identity {R : Type*} [CommRing R]
    (z : R) (a : ℕ) (w : List ℕ) :
    (2 : R) ^ a * value z (w ++ [a]) - z * value z (a :: w) =
      (2 : R) ^ (a + w.sum) - z ^ (w.length + 1) := by
  have hx : Polynomial.eval₂RingHom (Int.castRingHom R) z X = z := by simp
  have ht : Polynomial.eval₂RingHom (Int.castRingHom R) z (2 : Polynomial ℤ) = 2 := by norm_num
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) z) (rotation_identity a w)
  simpa only [value, map_sub, map_mul, map_pow, ht, hx] using h

theorem value_rotation_relation {R : Type*} [CommRing R]
    (z : R) (a : ℕ) (w : List ℕ)
    (hshape : z ^ (w.length + 1) = (2 : R) ^ (a + w.sum)) :
    (2 : R) ^ a * value z (w ++ [a]) = z * value z (a :: w) := by
  have h := value_rotation_identity z a w
  rw [hshape, sub_self] at h
  exact sub_eq_zero.mp h

theorem shape_unit {R : Type*} [CommRing R] (z : R) (w : List ℕ)
    (hw : w ≠ []) (h2 : IsUnit (2 : R))
    (hshape : z ^ w.length = (2 : R) ^ w.sum) : IsUnit z := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hw
  have he : z ^ w.length = z ^ (w.length - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ w.length)]
  have hp : IsUnit (z ^ w.length) := hshape.symm ▸ h2.pow w.sum
  obtain ⟨u, hu⟩ := hp
  have hu' : (u : R) = z ^ (w.length - 1) * z := hu.trans he
  have hm : z ^ (w.length - 1) * z * ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← hu']
    simp
  refine ⟨⟨z, z ^ (w.length - 1) * ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
  · calc
      _ = z ^ (w.length - 1) * z * ((u⁻¹ : Rˣ) : R) := by ring
      _ = 1 := hm
  · calc
      _ = z ^ (w.length - 1) * z * ((u⁻¹ : Rˣ) : R) := by ring
      _ = 1 := hm

#print axioms eval_three
#print axioms numeratorPolynomial_append
#print axioms rotation_identity
#print axioms shape_unit

theorem associated_of_unit_mul_eq {R : Type*} [CommRing R]
    (u v a b : R) (hu : IsUnit u) (hv : IsUnit v) (he : u * a = v * b) :
    Associated a b := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  refine ⟨U * V⁻¹, ?_⟩
  change a * ((U : R) * ((V⁻¹ : Rˣ) : R)) = b
  calc
    _ = ((U : R) * a) * ((V⁻¹ : Rˣ) : R) := by ring
    _ = ((V : R) * b) * ((V⁻¹ : Rˣ) : R) := by rw [he]
    _ = b * ((V : R) * ((V⁻¹ : Rˣ) : R)) := by ring
    _ = b := by simp

theorem rotation_associated {R : Type*} [CommRing R] (z : R) (a : ℕ)
    (w : List ℕ) (h2 : IsUnit (2 : R))
    (hshape : z ^ (w.length + 1) = (2 : R) ^ (a + w.sum)) :
    Associated (value z (w ++ [a])) (value z (a :: w)) := by
  have hz : IsUnit z := shape_unit z (a :: w) (by simp) h2 (by simpa using hshape)
  exact associated_of_unit_mul_eq ((2 : R) ^ a) z _ _ (h2.pow a) hz
    (value_rotation_relation z a w hshape)

theorem rotate_associated {R : Type*} [CommRing R] (z : R) (w : List ℕ)
    (h2 : IsUnit (2 : R)) (hshape : z ^ w.length = (2 : R) ^ w.sum) (n : ℕ) :
    Associated (value z (w.rotate n)) (value z w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (w.rotate n).sum = w.sum := (List.rotate_perm w n).sum_eq
    have hc : z ^ (w.rotate n).length = (2 : R) ^ (w.rotate n).sum := by
      rw [List.length_rotate, hs]
      exact hshape
    have hstep : Associated (value z ((w.rotate n).rotate 1)) (value z (w.rotate n)) := by
      cases hr : w.rotate n with
      | nil => simp
      | cons a u =>
        have hcs : z ^ (u.length + 1) = (2 : R) ^ (a + u.sum) := by simpa [hr] using hc
        simpa only [BinaryAlphabet.rotate_one_cons] using rotation_associated z a u h2 hcs
    rw [show w.rotate (n + 1) = (w.rotate n).rotate 1 from (List.rotate_rotate w n 1).symm]
    exact hstep.trans ih

theorem rotations_associated {R : Type*} [CommRing R] (z : R) (w : List ℕ)
    (h2 : IsUnit (2 : R)) (hshape : z ^ w.length = (2 : R) ^ w.sum) (i j : ℕ) :
    Associated (value z (w.rotate i)) (value z (w.rotate j)) :=
  (rotate_associated z w h2 hshape i).trans (rotate_associated z w h2 hshape j).symm

theorem rotated_span_eq {R : Type*} [CommRing R] (z : R) (w : List ℕ)
    (h2 : IsUnit (2 : R)) (hshape : z ^ w.length = (2 : R) ^ w.sum) (n : ℕ) :
    Ideal.span ({value z (w.rotate n)} : Set R) = Ideal.span ({value z w} : Set R) := by
  have h := rotate_associated z w h2 hshape n
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.mem_span_singleton.mpr h.symm.dvd
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.mem_span_singleton.mpr h.dvd

theorem rotated_divisor_iff {R : Type*} [CommRing R] (z : R) (w : List ℕ)
    (h2 : IsUnit (2 : R)) (hshape : z ^ w.length = (2 : R) ^ w.sum) (n : ℕ) (d : R) :
    d ∣ value z (w.rotate n) ↔ d ∣ value z w := by
  have h := rotate_associated z w h2 hshape n
  exact ⟨fun hd => hd.trans h.dvd, fun hd => hd.trans h.symm.dvd⟩

#print axioms associated_of_unit_mul_eq
#print axioms rotation_associated
#print axioms rotate_associated
#print axioms rotations_associated
#print axioms rotated_span_eq
#print axioms rotated_divisor_iff


/-- The closure equation alone does not permit cancellation of the dyadic factor. -/
theorem closure_without_two_unit_counterexample :
    (0 : ZMod 4) ^ ([1, 3] : List ℕ).length =
      (2 : ZMod 4) ^ ([1, 3] : List ℕ).sum ∧
    ¬Associated (value (0 : ZMod 4) [1, 3]) (value (0 : ZMod 4) [3, 1]) := by
  have hleft : value (0 : ZMod 4) [1, 3] = 2 := by
    norm_num [value_cons, value, numeratorPolynomial, map_pow]
  have hright : value (0 : ZMod 4) [3, 1] = 0 := by
    norm_num [value_cons, value, numeratorPolynomial, map_pow]
    decide
  refine ⟨by decide, ?_⟩
  intro h
  rw [hleft, hright] at h
  have hd : (0 : ZMod 4) ∣ 2 := h.symm.dvd
  have hz : (2 : ZMod 4) = 0 := by simpa using hd
  exact (by decide : (2 : ZMod 4) ≠ 0) hz

#print axioms closure_without_two_unit_counterexample

end CollatzConjecture.RotatedNumeratorPolynomial
