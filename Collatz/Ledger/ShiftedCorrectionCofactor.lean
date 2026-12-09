import Collatz.Ledger.ShiftedRunAffine

/-! # Local products for shifted affine corrections -/

namespace CollatzConjecture

/-- The local absolute value of a positive integer at a prime. -/
noncomputable def correctionPrimeAbs (p n : ℕ) : ℝ :=
  ((p : ℝ) ^ n.factorization p)⁻¹

/-- The part of a positive integer outside a finite set of primes. -/
noncomputable def correctionCofactor (S : Finset ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * ∏ p ∈ S, correctionPrimeAbs p n

/-- The two-coordinate product takes the first local form to be the sum at two. -/
noncomputable def correctionLocalProduct (S : Finset ℕ) (A E : ℕ) : ℝ :=
  (A : ℝ) * correctionPrimeAbs 2 (A + E) *
    (∏ p ∈ S.erase 2, correctionPrimeAbs p A) * correctionCofactor S E

private theorem correctionPrimeAbs_mul (p : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    correctionPrimeAbs p (a * b) = correctionPrimeAbs p a * correctionPrimeAbs p b := by
  simp [correctionPrimeAbs, Nat.factorization_mul ha hb, pow_add]
  exact mul_comm _ _

private theorem correctionPrimeAbs_pow_self {p : ℕ} (hp : p.Prime) (k : ℕ) :
    correctionPrimeAbs p (p ^ k) = ((p : ℝ) ^ k)⁻¹ := by
  rw [correctionPrimeAbs, Nat.factorization_pow_self hp]

private theorem correctionPrimeAbs_pow_other {p q : ℕ} (hq : q.Prime) (hne : p ≠ q) (k : ℕ) :
    correctionPrimeAbs p (q ^ k) = 1 := by
  simp [correctionPrimeAbs, hq.factorization_pow, hne]

/-- The integer identity isolates the initial height, final binary valuation,
and prime-to-`S` part of the correction in the local product. -/
theorem correctionLocalProduct_eq {S : Finset ℕ} (h3 : 3 ∈ S) {h K X Y E : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (ha : 3 ^ K * X + E = 2 ^ h * Y) :
    correctionLocalProduct S (3 ^ K * X) E =
      (X : ℝ) * ((2 : ℝ) ^ h)⁻¹ * correctionPrimeAbs 2 Y *
        (∏ p ∈ S.erase 2, correctionPrimeAbs p X) * correctionCofactor S E := by
  have h3' : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3⟩
  have ht : ∏ p ∈ S.erase 2, correctionPrimeAbs p (3 ^ K) = ((3 : ℝ) ^ K)⁻¹ := by
    calc
      _ = correctionPrimeAbs 3 (3 ^ K) *
          ∏ p ∈ (S.erase 2).erase 3, correctionPrimeAbs p (3 ^ K) :=
        (Finset.mul_prod_erase _ _ h3').symm
      _ = _ := by
        rw [correctionPrimeAbs_pow_self (by decide : Nat.Prime 3)]
        have hrest : ∏ p ∈ (S.erase 2).erase 3, correctionPrimeAbs p (3 ^ K) = 1 := by
          apply Finset.prod_eq_one
          intro p hp
          exact correctionPrimeAbs_pow_other (by decide) (Finset.mem_erase.mp hp).1 K
        rw [hrest, mul_one]
        norm_num
  unfold correctionLocalProduct
  rw [ha, correctionPrimeAbs_mul 2 (by positivity) hY.ne',
    correctionPrimeAbs_pow_self (by decide : Nat.Prime 2)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    correctionPrimeAbs_mul _ (by positivity : (3 : ℕ) ^ K ≠ 0) hX.ne',
    Finset.prod_mul_distrib, ht]
  have hpow : (3 : ℝ) ^ K * ((3 : ℝ) ^ K)⁻¹ = 1 := by
    exact mul_inv_cancel₀ (by positivity)
  rw [show (3 : ℝ) ^ K * (X : ℝ) * (((2 : ℝ) ^ h)⁻¹ * correctionPrimeAbs 2 Y) *
          (((3 : ℝ) ^ K)⁻¹ * ∏ p ∈ S.erase 2, correctionPrimeAbs p X) =
        ((3 : ℝ) ^ K * ((3 : ℝ) ^ K)⁻¹) *
          ((X : ℝ) * ((2 : ℝ) ^ h)⁻¹ * correctionPrimeAbs 2 Y *
            (∏ p ∈ S.erase 2, correctionPrimeAbs p X)) by ring, hpow, one_mul]

/-- Scaling both coordinates multiplies the local product by the square of
the part of the scale factor outside `S`. -/
theorem correctionLocalProduct_mul {S : Finset ℕ} (h2 : 2 ∈ S) {g A E : ℕ}
    (hg : 0 < g) (hA : 0 < A) (hE : 0 < E) :
    correctionLocalProduct S (g * A) (g * E) =
      correctionCofactor S g ^ 2 * correctionLocalProduct S A E := by
  have hsum : A + E ≠ 0 := by omega
  unfold correctionLocalProduct correctionCofactor
  rw [← Nat.mul_add]
  simp only [Nat.cast_mul, correctionPrimeAbs_mul _ hg.ne' hsum,
    correctionPrimeAbs_mul _ hg.ne' hA.ne', correctionPrimeAbs_mul _ hg.ne' hE.ne',
    Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase S (fun p => correctionPrimeAbs p g) h2]
  ring

/-- The two-coordinate Subspace Theorem enters through its finite exceptional slopes. -/
def CorrectionFiniteSlopeCover (S : Finset ℕ) (ε : ℝ) : Prop :=
  ∃ R : Finset ℝ, ∀ A E : ℕ, 0 < A → 0 < E → E ≤ A →
    correctionLocalProduct S A E < (A : ℝ) ^ (-ε) → (E : ℝ) / (A : ℝ) ∈ R

/-- A finite exceptional-slope cover gives a lower local-product bound
uniformly for positive pairs of sufficiently small slope. -/
theorem correctionLocalProduct_ge_of_small_ratio {S : Finset ℕ} {ε : ℝ}
    (hcover : CorrectionFiniteSlopeCover S ε) :
    ∃ η > 0, ∀ A E : ℕ, 0 < A → 0 < E → (E : ℝ) / (A : ℝ) < η →
      (A : ℝ) ^ (-ε) ≤ correctionLocalProduct S A E := by
  obtain ⟨R, hR⟩ := hcover
  have hbelow (C : Finset ℝ) : ∃ η > 0, η ≤ 1 ∧ ∀ r ∈ C, 0 < r → η ≤ r := by
    classical
    induction C using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨b, hb, hb1, hbs⟩ := ih
      by_cases h : 0 < a
      · refine ⟨min a b, lt_min h hb, (min_le_right _ _).trans hb1, ?_⟩
        intro r hr hp
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hbs r hr hp)
      · refine ⟨b, hb, hb1, ?_⟩
        intro r hr hp
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact False.elim (h hp)
        · exact hbs r hr hp
  obtain ⟨η, hη, hη1, hbelowR⟩ := hbelow R
  refine ⟨η, hη, ?_⟩
  intro A E hA hE hratio
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA
  have he : 0 < (E : ℝ) := by exact_mod_cast hE
  have hEA : E ≤ A := by
    have hlt := (div_lt_iff₀ ha).mp (hratio.trans_le hη1)
    exact_mod_cast (by linarith : (E : ℝ) ≤ (A : ℝ))
  by_contra! hbad
  exact (not_le_of_gt hratio) (hbelowR _ (hR A E hA hE hEA hbad) (div_pos he ha))

/-- Applying the exceptional-slope bound after removing a common factor
retains its squared prime-to-`S` part in the original product. -/
theorem correctionLocalProduct_ge_commonFactor_of_small_ratio {S : Finset ℕ} {ε : ℝ}
    (h2 : 2 ∈ S) (hcover : CorrectionFiniteSlopeCover S ε) :
    ∃ η > 0, ∀ g A E : ℕ, 0 < g → 0 < A → 0 < E → (E : ℝ) / (A : ℝ) < η →
      correctionCofactor S g ^ 2 * (A : ℝ) ^ (-ε) ≤
        correctionLocalProduct S (g * A) (g * E) := by
  obtain ⟨η, hη, hbound⟩ := correctionLocalProduct_ge_of_small_ratio hcover
  refine ⟨η, hη, ?_⟩
  intro g A E hg hA hE hratio
  rw [correctionLocalProduct_mul h2 hg hA hE]
  exact mul_le_mul_of_nonneg_left (hbound A E hA hE hratio) (sq_nonneg _)

#print axioms correctionLocalProduct_eq
#print axioms correctionLocalProduct_mul
#print axioms correctionLocalProduct_ge_of_small_ratio
#print axioms correctionLocalProduct_ge_commonFactor_of_small_ratio

end CollatzConjecture
