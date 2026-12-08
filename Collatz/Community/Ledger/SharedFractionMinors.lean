import Collatz.Community.Ledger.SharedFractionGram

/-! # All minors of a shared-fraction forcing family
One extra integer row/column clears ordinary minors by b.
Two extra integer rows/columns clear mixed Gram minors by b squared.
No invertibility of the integer base matrix is assumed.
-/

namespace CollatzConjecture.SharedFractionMinors

open scoped BigOperators
open SharedFractionGram

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def oneBorder {R : Type*} [CommRing R]
    (V : Matrix I I R) (y c : I → R) (b : R) :
    Matrix (I ⊕ Fin 1) (I ⊕ Fin 1) R :=
  Matrix.fromBlocks V (fun i _ => y i) (fun _ j => -c j) (fun _ _ => b)

theorem one_schur (V : Matrix I I ℚ) (y c : I → ℚ)
    (b : ℚ) (hb : b ≠ 0) :
    (oneBorder V y c b).det = b * (family V y c b).det := by
  let B : Matrix I (Fin 1) ℚ := fun i _ => y i
  let E : Matrix (Fin 1) I ℚ := fun _ j => -c j
  let D : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => b
  let K : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 1/b
  have hKD : K * D = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    change (∑ _ : Fin 1, (1/b)*b) = 1
    simp only [Fin.sum_univ_one]
    field_simp [hb]
  let : Invertible D := invertibleOfLeftInverse D K hKD
  have hinv : ⅟D = K := invOf_eq_left_inv hKD
  have hDdet : D.det = b := Matrix.det_fin_one D
  have hcomp : V - B * K * E = family V y c b := by
    ext i j
    change V i j -
      (∑ _ : Fin 1, (∑ _ : Fin 1, y i*(1/b))*(-c j)) =
        V i j + (y i/b)*c j
    simp only [Fin.sum_univ_one]
    ring
  have h := Matrix.det_fromBlocks₂₂ V B E D
  rw [hinv, hDdet, hcomp] at h
  exact h

theorem map_oneBorder (V : Matrix I I ℤ) (y c : I → ℤ) (b : ℤ) :
    (oneBorder V y c b).map (Int.castRingHom ℚ) =
      oneBorder (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
        (fun i => (c i : ℚ)) (b : ℚ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j =>
      change ((-c j : ℤ) : ℚ) = -(c j : ℚ)
      simp
    | inr j => rfl

theorem one_integral (V : Matrix I I ℤ) (y c : I → ℤ)
    (b : ℕ) (hb : 0 < b) :
    (b : ℚ) * (family (V.map (Int.castRingHom ℚ))
      (fun i => (y i : ℚ)) (fun i => (c i : ℚ)) b).det =
      (((oneBorder V y c (b : ℤ)).det : ℤ) : ℚ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (((oneBorder V y c (b : ℤ)).det : ℤ) : ℚ) =
      (b : ℚ) * (family (V.map f) (fun i => (y i : ℚ))
        (fun i => (c i : ℚ)) b).det := by
    calc
      _ = ((oneBorder V y c (b : ℤ)).map f).det := f.map_det _
      _ = _ := by
        rw [map_oneBorder]
        simpa only [Int.cast_natCast] using
          one_schur (V.map f) (fun i => (y i : ℚ)) (fun i => (c i : ℚ)) b hbq
  exact h.symm

theorem one_den_dvd (V : Matrix I I ℤ) (y c : I → ℤ)
    (b : ℕ) (hb : 0 < b) :
    ((family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
      (fun i => (c i : ℚ)) b).det).den ∣ b :=
  ForcingGram.den_dvd_of_nat_mul_eq_int (one_integral V y c b hb)

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem minor_den_dvd (V : Matrix I J ℤ) (y : I → ℤ) (c : J → ℤ)
    (b : ℕ) (hb : 0 < b) (a : K → I) (d : K → J) :
    (((family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
      (fun j => (c j : ℚ)) b).submatrix a d).det).den ∣ b := by
  exact one_den_dvd (V.submatrix a d) (fun i => y (a i)) (fun i => c (d i)) b hb

def crossBorder {R : Type*} [CommRing R] (C : Matrix I I R)
    (V W : Matrix I J R) (y z : I → R) (c : J → R) (b : R) :
    Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) R :=
  Matrix.fromBlocks (C + V * W.transpose) (borderColumns V y c)
    (-(borderColumns W z c).transpose) (borderCorner c b)

omit [Fintype I] [DecidableEq I] in
theorem cross_entry (V W : Matrix I J ℚ) (x z : I → ℚ) (c : J → ℚ)
    (i j : I) :
    ((V + Matrix.vecMulVec x c) * (W + Matrix.vecMulVec z c).transpose) i j =
      (V * W.transpose) i j + (V.mulVec c i)*z j +
        x i*(W.mulVec c j) + dotProduct c c*x i*z j := by
  change (∑ k, (V i k + x i*c k)*(W j k + z j*c k)) =
    (∑ k, V i k*W j k) + (∑ k, V i k*c k)*z j +
      x i*(∑ k, W j k*c k) + (∑ k, c k*c k)*x i*z j
  calc
    _ = ∑ k, (V i k*W j k + (V i k*c k)*z j +
        (W j k*c k)*x i + (c k*c k)*(x i*z j)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      ring

theorem cross_schur (C : Matrix I I ℚ) (V W : Matrix I J ℚ)
    (y z : I → ℚ) (c : J → ℚ) (b : ℚ) (hb : b ≠ 0) :
    (crossBorder C V W y z c b).det =
      -(b^2) * (C + family V y c b * (family W z c b).transpose).det := by
  let r := V.mulVec c
  let t := W.mulVec c
  let s := dotProduct c c
  let B := borderColumns V y c
  let E := borderColumns W z c
  let D := borderCorner c b
  let K' : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1/b; 1/b, s/b^2]
  have hKD : K' * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [K', D, borderCorner, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hb]
    ring
  let : Invertible D := invertibleOfLeftInverse D K' hKD
  have hinv : ⅟D = K' := invOf_eq_left_inv hKD
  have hDdet : D.det = -(b^2) := by
    simp [D, borderCorner, Matrix.det_fin_two, pow_two]
  have hprod (i j : I) :
      (B * K' * (-E.transpose)) i j =
        -(r i*(z j/b) + (y i/b)*t j + s*(y i/b)*(z j/b)) := by
    simp [B, E, borderColumns, K', Matrix.mul_apply, Fin.sum_univ_two, r, t, s]
    field_simp [hb]
    ring
  have hcomp : (C + V * W.transpose) - B * K' * (-E.transpose) =
      C + family V y c b * (family W z c b).transpose := by
    ext i j
    change C i j + (V * W.transpose) i j - (B * K' * (-E.transpose)) i j =
      C i j + ((V + Matrix.vecMulVec (fun i => y i/b) c) *
        (W + Matrix.vecMulVec (fun i => z i/b) c).transpose) i j
    rw [hprod, cross_entry]
    dsimp only [r, t, s]
    ring
  have h := Matrix.det_fromBlocks₂₂ (C + V * W.transpose) B (-E.transpose) D
  rw [hinv, hcomp, hDdet] at h
  exact h

omit [Fintype I] [DecidableEq I] in
theorem map_crossBorder (C : Matrix I I ℤ) (V W : Matrix I J ℤ)
    (y z : I → ℤ) (c : J → ℤ) (b : ℤ) :
    (crossBorder C V W y z c b).map (Int.castRingHom ℚ) =
      crossBorder (C.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ))
        (W.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
        (fun i => (z i : ℚ)) (fun j => (c j : ℚ)) (b : ℚ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [crossBorder, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
    | inr j =>
      fin_cases j <;>
        simp [crossBorder, borderColumns, Matrix.map_apply, Matrix.mulVec, dotProduct]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;>
        simp [crossBorder, borderColumns, Matrix.map_apply, Matrix.mulVec, dotProduct]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [crossBorder, borderCorner, Matrix.map_apply, dotProduct]

theorem cross_integral (C : Matrix I I ℤ) (V W : Matrix I J ℤ)
    (y z : I → ℤ) (c : J → ℤ) (b : ℕ) (hb : 0 < b) :
    ((b^2 : ℕ) : ℚ) *
      (C.map (Int.castRingHom ℚ) +
        family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b *
          (family (W.map (Int.castRingHom ℚ)) (fun i => (z i : ℚ))
            (fun j => (c j : ℚ)) b).transpose).det =
      ((-(crossBorder C V W y z c (b : ℤ)).det : ℤ) : ℚ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcast :
      (((crossBorder C V W y z c (b : ℤ)).det : ℤ) : ℚ) =
        -((b : ℚ)^2) * (C.map f +
          family (V.map f) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b *
            (family (W.map f) (fun i => (z i : ℚ))
              (fun j => (c j : ℚ)) b).transpose).det := by
    calc
      _ = ((crossBorder C V W y z c (b : ℤ)).map f).det := f.map_det _
      _ = _ := by
        rw [map_crossBorder]
        simpa only [Int.cast_natCast] using
          cross_schur (C.map f) (V.map f) (W.map f)
            (fun i => (y i : ℚ)) (fun i => (z i : ℚ)) (fun j => (c j : ℚ)) b hbq
  simp only [Nat.cast_pow, Int.cast_neg]
  linear_combination hcast

theorem cross_den_dvd (C : Matrix I I ℤ) (V W : Matrix I J ℤ)
    (y z : I → ℤ) (c : J → ℤ) (b : ℕ) (hb : 0 < b) :
    ((C.map (Int.castRingHom ℚ) +
        family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b *
          (family (W.map (Int.castRingHom ℚ)) (fun i => (z i : ℚ))
            (fun j => (c j : ℚ)) b).transpose).det).den ∣ b^2 :=
  ForcingGram.den_dvd_of_nat_mul_eq_int (cross_integral C V W y z c b hb)

omit [Fintype I] [DecidableEq I] in
theorem gram_minor_den_dvd (C : Matrix I I ℤ) (V : Matrix I J ℤ)
    (y : I → ℤ) (c : J → ℤ) (b : ℕ) (hb : 0 < b)
    (a d : K → I) :
    (((C.map (Int.castRingHom ℚ) +
        family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b *
          (family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
            (fun j => (c j : ℚ)) b).transpose).submatrix a d).det).den ∣ b^2 := by
  exact cross_den_dvd (C.submatrix a d) (V.submatrix a id) (V.submatrix d id)
    (fun i => y (a i)) (fun i => y (d i)) c b hb

#print axioms one_integral
#print axioms minor_den_dvd
#print axioms cross_integral
#print axioms gram_minor_den_dvd

end CollatzConjecture.SharedFractionMinors
