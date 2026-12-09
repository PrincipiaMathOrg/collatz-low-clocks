import Collatz.Community.Ledger.ForcingGramDenominators

/-!
# A joint Gram determinant cleared by one denominator squared
All fractional columns share one vector. An explicit integer border with only
two extra rows supplies the clearing witness, independently of the column count.
-/

namespace CollatzConjecture.SharedFractionGram

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def family (V : Matrix I J ℚ) (y : I → ℚ) (c : J → ℚ) (b : ℚ) : Matrix I J ℚ :=
  V + Matrix.vecMulVec (fun i => y i / b) c

def borderColumns {R : Type*} [CommRing R]
    (V : Matrix I J R) (y : I → R) (c : J → R) : Matrix I (Fin 2) R :=
  fun i => ![V.mulVec c i, y i]

def borderCorner {R : Type*} [CommRing R] (c : J → R) (b : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![-dotProduct c c, b; b, 0]

def bordered {R : Type*} [CommRing R]
    (V : Matrix I J R) (y : I → R) (c : J → R) (b : R) :
    Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) R :=
  Matrix.fromBlocks (1 + V * V.transpose) (borderColumns V y c)
    (-(borderColumns V y c).transpose) (borderCorner c b)

omit [Fintype I] [DecidableEq I] in
theorem gram_entry (V : Matrix I J ℚ) (x : I → ℚ) (c : J → ℚ) (i j : I) :
    ((V + Matrix.vecMulVec x c) * (V + Matrix.vecMulVec x c).transpose) i j =
      (V * V.transpose) i j + (V.mulVec c i) * x j +
        x i * (V.mulVec c j) + dotProduct c c * x i * x j := by
  change (∑ k, (V i k + x i * c k) * (V j k + x j * c k)) =
    (∑ k, V i k * V j k) + (∑ k, V i k * c k) * x j +
      x i * (∑ k, V j k * c k) + (∑ k, c k * c k) * x i * x j
  calc
    _ = ∑ k, (V i k * V j k + (V i k * c k) * x j +
        (V j k * c k) * x i + (c k * c k) * (x i * x j)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      ring

theorem schur_determinant (V : Matrix I J ℚ) (y : I → ℚ) (c : J → ℚ)
    (b : ℚ) (hb : b ≠ 0) :
    (bordered V y c b).det =
      -(b^2) * (1 + family V y c b * (family V y c b).transpose).det := by
  let r := V.mulVec c
  let s := dotProduct c c
  let C := borderColumns V y c
  let D := borderCorner c b
  let K : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1/b; 1/b, s/b^2]
  have hKD : K * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [K, D, borderCorner, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hb]
    ring
  let : Invertible D := invertibleOfLeftInverse D K hKD
  have hinv : ⅟D = K := invOf_eq_left_inv hKD
  have hDdet : D.det = -(b^2) := by
    simp [D, borderCorner, Matrix.det_fin_two, pow_two]
  have hprod (i j : I) :
      (C * K * (-C.transpose)) i j =
        -(r i * (y j/b) + (y i/b) * r j + s * (y i/b) * (y j/b)) := by
    simp [C, borderColumns, K, Matrix.mul_apply, Fin.sum_univ_two, r, s]
    field_simp [hb]
    ring
  have hcomp : (1 + V * V.transpose) - C * K * (-C.transpose) =
      1 + family V y c b * (family V y c b).transpose := by
    ext i j
    change (1 : Matrix I I ℚ) i j + (V * V.transpose) i j -
        (C * K * (-C.transpose)) i j =
      (1 : Matrix I I ℚ) i j +
        ((V + Matrix.vecMulVec (fun i => y i/b) c) *
          (V + Matrix.vecMulVec (fun i => y i/b) c).transpose) i j
    rw [hprod, gram_entry]
    dsimp only [r, s]
    ring
  have h := Matrix.det_fromBlocks₂₂ (1 + V * V.transpose) C (-C.transpose) D
  rw [hinv, hcomp, hDdet] at h
  simpa only [bordered, C, D] using h

omit [Fintype I] in
theorem map_bordered (V : Matrix I J ℤ) (y : I → ℤ) (c : J → ℤ) (b : ℤ) :
    (bordered V y c b).map (Int.castRingHom ℚ) =
      bordered (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
        (fun j => (c j : ℚ)) (b : ℚ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j <;>
        simp [bordered, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, hij]
    | inr j =>
      fin_cases j <;>
        simp [bordered, borderColumns, Matrix.map_apply, Matrix.mulVec, dotProduct]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;>
        simp [bordered, borderColumns, Matrix.map_apply, Matrix.mulVec, dotProduct]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [bordered, borderCorner, Matrix.map_apply, dotProduct]

/-- The clearing witness is the determinant of an explicit integer matrix. -/
theorem gram_integral (V : Matrix I J ℤ) (y : I → ℤ) (c : J → ℤ)
    (b : ℕ) (hb : 0 < b) :
    ((b^2 : ℕ) : ℚ) *
        (1 + family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
          (fun j => (c j : ℚ)) b *
          (family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
            (fun j => (c j : ℚ)) b).transpose).det =
      ((-(bordered V y c (b : ℤ)).det : ℤ) : ℚ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcast :
      (((bordered V y c (b : ℤ)).det : ℤ) : ℚ) =
        -((b : ℚ)^2) *
          (1 + family (V.map f) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b *
            (family (V.map f) (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) b).transpose).det := by
    calc
      _ = ((bordered V y c (b : ℤ)).map f).det := f.map_det _
      _ = _ := by
        rw [map_bordered]
        exact schur_determinant _ _ _ _ hbq
  simp only [Nat.cast_pow, Int.cast_neg]
  linear_combination hcast

/-- One shared fractional vector costs only b squared in the joint Gram,
regardless of the row or forcing-column dimensions. -/
theorem gram_den_dvd (V : Matrix I J ℤ) (y : I → ℤ) (c : J → ℤ)
    (b : ℕ) (hb : 0 < b) :
    ((1 + family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
      (fun j => (c j : ℚ)) b *
      (family (V.map (Int.castRingHom ℚ)) (fun i => (y i : ℚ))
        (fun j => (c j : ℚ)) b).transpose).det).den ∣ b^2 :=
  ForcingGram.den_dvd_of_nat_mul_eq_int (gram_integral V y c b hb)

#print axioms schur_determinant
#print axioms gram_integral
#print axioms gram_den_dvd

end CollatzConjecture.SharedFractionGram
