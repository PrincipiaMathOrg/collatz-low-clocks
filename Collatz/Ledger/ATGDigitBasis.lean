import Collatz.Ledger.ATGCopiedParity

/-!
# Integer interpolation ordered by the frequency of digit sums

The indices of the three nodes are 0 for sum 1, 1 for sum 0 and 2 for
sum 2. Truncation uses these indices. A digit sum zero costs one.
-/

namespace CollatzConjecture.ATGDigitBasis
noncomputable section

open Finset

abbrev Bits (m : ℕ) := Fin m → Fin 2
abbrev Word (m : ℕ) := Fin m → Fin 3

variable {m : ℕ}

def node (a b : Fin 2) : Fin 3 := if a = b then if a = 0 then 1 else 2 else 0

def digit (s : Fin 3) : ℕ := ![1, 0, 2] s

theorem digit_node (a b : Fin 2) : digit (node a b) = a.val + b.val := by
  fin_cases a <;> fin_cases b <;> decide

/-- Columns are 1, 1-s, s(s-1)/2 in that order. -/
def entry (s k : Fin 3) : ℤ := ![![1,0,0], ![1,1,0], ![1,-1,1]] s k

def inverse (k s : Fin 3) : ℤ := ![![1,0,0], ![-1,1,0], ![-2,1,1]] k s

theorem triangular (s k : Fin 3) : entry s k ≠ 0 → k.val ≤ s.val := by
  fin_cases s <;> fin_cases k <;> decide

theorem delta (s u : Fin 3) :
    (∑ k, entry s k * inverse k u) = if s = u then 1 else 0 := by
  fin_cases s <;> fin_cases u <;> norm_num [Fin.sum_univ_succ, entry, inverse]

def address (a j : Bits m) : Word m := fun i => node (a i) (j i)

def price (s : Word m) : ℕ := ∑ i, (s i).val
def degree (u : Bits m) : ℕ := ∑ i, (u i).val

def basis (s k : Word m) : ℤ := ∏ i, entry (s i) (k i)
def weight (k u : Word m) : ℤ := ∏ i, inverse (k i) (u i)

theorem supported {s k : Word m} (h : basis s k ≠ 0) : price k ≤ price s := by
  apply sum_le_sum
  intro i hi
  apply triangular
  exact fun he => h (prod_eq_zero hi he)

theorem delta_product (s u : Word m) :
    (∑ k, basis s k * weight k u) = if s = u then 1 else 0 := by
  calc
    _ = ∏ i, ∑ j, entry (s i) j * inverse j (u i) := by
      rw [Fintype.prod_sum]
      simp only [basis, weight, prod_mul_distrib]
    _ = _ := by
      simp_rw [delta]
      split
      · subst u
        simp
      · rename_i h
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def coeff (F : Word m → ℤ) (k : Word m) : ℤ := ∑ u, weight k u * F u

theorem interpolate (F : Word m → ℤ) (s : Word m) :
    (∑ k, basis s k * coeff F k) = F s := by
  simp only [coeff, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, delta_product]
  simp

def cut (F : Word m → ℤ) (D : ℕ) (k : Word m) : ℤ :=
  if price k ≤ D then coeff F k else 0

def approx (F : Word m → ℤ) (D : ℕ) (a j : Bits m) : ℤ :=
  ∑ k, basis (address a j) k * cut F D k

/-- Exact even over the integers, independent of any modulus. -/
theorem exact_at (F : Word m → ℤ) (D : ℕ) (a j : Bits m)
    (h : price (address a j) ≤ D) : approx F D a j = F (address a j) := by
  refine Eq.trans ?_ (interpolate F (address a j))
  apply sum_congr rfl
  intro k _
  by_cases hk : basis (address a j) k = 0
  · simp [hk]
  rw [cut, ite_eq_left ((supported hk).trans h)]

/-- Exponents u and v of the two bits in the k-th one-digit polynomial. -/
def scalar (k : Fin 3) (u v : Fin 2) : ℤ :=
  if k = 0 then if u = 0 ∧ v = 0 then 1 else 0
  else if k = 1 then if u = 0 ∧ v = 0 then 1 else if u = v then 0 else -1
  else if u = 1 ∧ v = 1 then 1 else 0

theorem scalar_degree (k : Fin 3) (u v : Fin 2) :
    scalar k u v ≠ 0 → u.val + v.val ≤ k.val := by
  fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

theorem expand_digit (a b : Fin 2) (k : Fin 3) :
    entry (node a b) k =
      ∑ u : Fin 2, ∑ v : Fin 2,
        scalar k u v * (a.val : ℤ)^u.val * (b.val : ℤ)^v.val := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp only [Fin.sum_univ_two] <;> decide

def mono (u a : Bits m) : ℤ := ∏ i, ((a i).val : ℤ)^(u i).val
def factor (k : Word m) (u v : Bits m) : ℤ := ∏ i, scalar (k i) (u i) (v i)

theorem factor_degree {k : Word m} {u v : Bits m}
    (h : factor k u v ≠ 0) : degree u + degree v ≤ price k := by
  unfold degree
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  apply scalar_degree
  exact fun he => h (prod_eq_zero hi he)

theorem expand_basis (k : Word m) (a j : Bits m) :
    basis (address a j) k =
      ∑ u : Bits m, ∑ v : Bits m, factor k u v * mono u a * mono v j := by
  simp only [basis, address, expand_digit]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib, factor, mono]

def poly (F : Word m → ℤ) (D : ℕ) (u v : Bits m) : ℤ :=
  ∑ k, factor k u v * cut F D k

theorem poly_support (F : Word m → ℤ) (D : ℕ) (u v : Bits m)
    (h : D < degree u + degree v) : poly F D u v = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases hk : factor k u v = 0
  · simp [hk]
  simp [cut, not_le.mpr (h.trans_le (factor_degree hk))]

theorem expand (F : Word m → ℤ) (D : ℕ) (a j : Bits m) :
    approx F D a j = ∑ u : Bits m, ∑ v : Bits m, poly F D u v * mono u a * mono v j := by
  simp only [approx, expand_basis, poly, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring

end
end CollatzConjecture.ATGDigitBasis

#print axioms CollatzConjecture.ATGDigitBasis.digit_node
#print axioms CollatzConjecture.ATGDigitBasis.triangular
#print axioms CollatzConjecture.ATGDigitBasis.delta
#print axioms CollatzConjecture.ATGDigitBasis.supported
#print axioms CollatzConjecture.ATGDigitBasis.delta_product
#print axioms CollatzConjecture.ATGDigitBasis.interpolate
#print axioms CollatzConjecture.ATGDigitBasis.exact_at
#print axioms CollatzConjecture.ATGDigitBasis.scalar_degree
#print axioms CollatzConjecture.ATGDigitBasis.expand_digit
#print axioms CollatzConjecture.ATGDigitBasis.factor_degree
#print axioms CollatzConjecture.ATGDigitBasis.expand_basis
#print axioms CollatzConjecture.ATGDigitBasis.poly_support
#print axioms CollatzConjecture.ATGDigitBasis.expand
