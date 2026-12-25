import Collatz.Ledger.ATGDigitRank

/-!
# The actual Hankel rectangle, including the two end triangles

Every row and every column occurs once in the generating function.
Different cells on a common anti-diagonal may have different prices.
-/

namespace CollatzConjecture.ATGDigitCells
noncomputable section

open Finset ATGDigitBasis ATGDigitRank ATGCopiedParity

abbrev Row (m : ℕ) := Fin (32 * 2^m)
abbrev Col (m : ℕ) := Fin (2^m)
abbrev Table (m : ℕ) := Row m → Col m → ℤ

variable {m : ℕ}

def bits (m : ℕ) : Col m ≃ Bits m := finFunctionFinEquiv.symm
def rows (m : ℕ) : Row m ≃ Fin 32 × Bits m :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (bits m))

theorem value (j : Col m) : (∑ i, ((bits m j i).val) * 2^i.val) = j.val := by
  rw [← finFunctionFinEquiv_apply]
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply j)

theorem row_value (r : Row m) :
    (∑ i, (((rows m r).2 i).val) * 2^i.val) + 2^m * (rows m r).1.val = r.val := by
  let p : Fin 32 × Col m := finProdFinEquiv.symm r
  change (∑ i, (bits m p.2 i).val * 2^i.val) + 2^m * p.1.val = r.val
  rw [value]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply r)

def lookup (F : ℕ → ℤ) (b : Fin 32) (w : Word m) : ℤ :=
  F (2^m * b.val + ∑ i, digit (w i) * 2^i.val)

def site (i : Row m) (j : Col m) : Word m := address (rows m i).2 (bits m j)

def H (F : ℕ → ℤ) : Table m := fun i j => F (i.val + j.val)

theorem lookup_site (F : ℕ → ℤ) (i : Row m) (j : Col m) :
    lookup F (rows m i).1 (site i j) = H F i j := by
  unfold lookup H
  congr 1
  simp only [site, address, digit_node, add_mul, sum_add_distrib, value]
  have hr := row_value i
  omega

def Z (F : ℕ → ℤ) (D : ℕ) : Table m := fun i j =>
  approx (lookup F (rows m i).1) D (rows m i).2 (bits m j)

theorem exact (F : ℕ → ℤ) (D : ℕ) (i : Row m) (j : Col m)
    (h : price (site i j) ≤ D) : Z F D i j = H F i j := by
  rw [Z, exact_at _ _ _ _ h]
  exact lookup_site F i j

theorem rank_bound (m D : ℕ) (F : ℕ → ℤ) :
    (rational (Z F D : Table m)).rank ≤ 33 * Fintype.card (Low m D) := by
  simpa only [Fintype.card_fin] using! ATGDigitRank.rank
    (lookup F) D (fun i : Row m => (rows m i).1) (fun i => (rows m i).2) (bits m)

theorem rank_budget (F : ℕ → ℤ) {D : ℕ} (hm : 0 < m)
    (h : (D : ℝ) + 4 * Real.sqrt m ≤ m) :
    16 * (rational (Z F D : Table m)).rank ≤ 2^m :=
  (Nat.mul_le_mul_left 16 (rank_bound m D F)).trans (budget hm h)

variable {R : Type} [CommSemiring R]

theorem pair_weight (z : R) :
    (∑ a : Fin 2, ∑ b : Fin 2, z^(node a b).val) = 2 + z + z^2 := by
  simp only [Fin.sum_univ_two]
  change z^1 + z^0 + (z^0 + z^2) = 2 + z + z^2
  ring

theorem word_weight (m : ℕ) (z : R) :
    (∑ a : Bits m, ∑ j : Bits m, z^price (address a j)) = (2 + z + z^2)^m := by
  have he (a j : Bits m) :
      z^price (address a j) = ∏ i, z^(node (a i) (j i)).val := by
    simp only [price, address, prod_pow_eq_pow_sum]
  simp_rw [he]
  have inner (a : Bits m) :
      (∑ j : Bits m, ∏ i, z^(node (a i) (j i)).val) =
        ∏ i, ∑ b : Fin 2, z^(node (a i) b).val := by
    rw [Fintype.prod_sum]
  simp_rw [inner]
  rw [← pair_weight, Fintype.sum_pow]

/-- Specialize to a polynomial variable for the exact histogram, or to
a positive real for the tail estimate. -/
theorem cell_weight (m : ℕ) (z : R) :
    (∑ i : Row m, ∑ j : Col m, z^price (site i j)) = 32 * (2 + z + z^2)^m := by
  calc
    _ = ∑ p : Fin 32 × Bits m, ∑ b : Bits m, z^price (address p.2 b) := by
      refine Fintype.sum_equiv (rows m) _ _ (fun i => ?_)
      exact Fintype.sum_equiv (bits m) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [word_weight]

end
end CollatzConjecture.ATGDigitCells

#print axioms CollatzConjecture.ATGDigitCells.value
#print axioms CollatzConjecture.ATGDigitCells.row_value
#print axioms CollatzConjecture.ATGDigitCells.lookup_site
#print axioms CollatzConjecture.ATGDigitCells.exact
#print axioms CollatzConjecture.ATGDigitCells.rank_bound
#print axioms CollatzConjecture.ATGDigitCells.rank_budget
#print axioms CollatzConjecture.ATGDigitCells.pair_weight
#print axioms CollatzConjecture.ATGDigitCells.word_weight
#print axioms CollatzConjecture.ATGDigitCells.cell_weight
