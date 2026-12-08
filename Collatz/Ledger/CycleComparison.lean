import Collatz.Ledger.CycleFormula

/-!
# Comparing matched affine words and adjacent transfers

Equal affine blocks force congruences at their two endpoints. An adjacent
transfer of divisions changes just one prefix contribution to the cycle
numerator, so a denominator common to the two words divides its odd factor.
-/

namespace CollatzConjecture

private theorem coprime_two_three_int : IsCoprime (2 : ℤ) 3 := by
  exact ⟨-1, 1, by norm_num⟩

/-- The additive part cancels when the same word is applied to two starts. -/
theorem affineWord_difference {w : List ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (h₁ : AffineWord w x₁ y₁) (h₂ : AffineWord w x₂ y₂) :
    (2 : ℤ) ^ w.sum * ((y₁ : ℤ) - y₂) = (3 : ℤ) ^ w.length * ((x₁ : ℤ) - x₂) := by
  have h₁' : (2 : ℤ) ^ w.sum * (y₁ : ℤ) =
      (3 : ℤ) ^ w.length * (x₁ : ℤ) + (wordNumerator w : ℤ) := by
    exact_mod_cast affineWord_formula h₁
  have h₂' : (2 : ℤ) ^ w.sum * (y₂ : ℤ) =
      (3 : ℤ) ^ w.length * (x₂ : ℤ) + (wordNumerator w : ℤ) := by
    exact_mod_cast affineWord_formula h₂
  linear_combination h₁' - h₂'

theorem affineWord_start_difference_dvd {w : List ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (h₁ : AffineWord w x₁ y₁) (h₂ : AffineWord w x₂ y₂) :
    (2 : ℤ) ^ w.sum ∣ (x₁ : ℤ) - x₂ := by
  have hc : IsCoprime ((2 : ℤ) ^ w.sum) ((3 : ℤ) ^ w.length) :=
    coprime_two_three_int.pow_left.pow_right
  refine hc.dvd_of_dvd_mul_left ?_
  rw [← affineWord_difference h₁ h₂]
  exact dvd_mul_right _ _

theorem affineWord_end_difference_dvd {w : List ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (h₁ : AffineWord w x₁ y₁) (h₂ : AffineWord w x₂ y₂) :
    (3 : ℤ) ^ w.length ∣ (y₁ : ℤ) - y₂ := by
  have hc : IsCoprime ((3 : ℤ) ^ w.length) ((2 : ℤ) ^ w.sum) :=
    coprime_two_three_int.symm.pow_left.pow_right
  refine hc.dvd_of_dvd_mul_left ?_
  rw [affineWord_difference h₁ h₂]
  exact dvd_mul_right _ _

/-- Identical past and future words give a product divisibility at their centers. -/
theorem affineWord_window_difference_dvd {u v : List ℕ} {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ}
    (hp₁ : AffineWord u x₁ y₁) (hp₂ : AffineWord u x₂ y₂)
    (hf₁ : AffineWord v y₁ z₁) (hf₂ : AffineWord v y₂ z₂) :
    (2 : ℤ) ^ v.sum * (3 : ℤ) ^ u.length ∣ (y₁ : ℤ) - y₂ :=
  (coprime_two_three_int.pow_left.pow_right).mul_dvd
    (affineWord_start_difference_dvd hf₁ hf₂) (affineWord_end_difference_dvd hp₁ hp₂)

/-- Transferring divisions across one adjacent pair changes a single prefix term. -/
theorem wordNumerator_adjacent_transfer (p q : List ℕ) (a b t : ℕ) :
    wordNumerator (p ++ ((a + t) :: b :: q)) =
      wordNumerator (p ++ (a :: (b + t) :: q)) +
        2 ^ (p.sum + a) * 3 ^ q.length * (2 ^ t - 1) := by
  rw [wordNumerator_append, wordNumerator_append]
  simp only [List.length_cons, wordNumerator, pow_add]
  have ht : (2 : ℕ) ^ t = 1 + (2 ^ t - 1) := by
    have ht₀ : 0 < (2 : ℕ) ^ t := by positivity
    omega
  rw [ht]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- If both roots are integral, the common denominator divides the Mersenne factor. -/
theorem cycleDenominatorNat_dvd_adjacent_transfer {p q : List ℕ} {a b t : ℕ}
    (hd : 0 < cycleDenominator (p ++ ((a + t) :: b :: q)))
    (hleft : (cycleRoot (p ++ ((a + t) :: b :: q))).den = 1)
    (hright : (cycleRoot (p ++ (a :: (b + t) :: q))).den = 1) :
    cycleDenominatorNat (p ++ ((a + t) :: b :: q)) ∣ (2 : ℕ) ^ t - 1 := by
  let u := p ++ ((a + t) :: b :: q)
  let v := p ++ (a :: (b + t) :: q)
  have hs : u.sum = v.sum := by simp [u, v, Nat.add_assoc, Nat.add_left_comm]
  have hl : u.length = v.length := by simp [u, v]
  have hden : cycleDenominator u = cycleDenominator v := by simp [cycleDenominator, hs, hl]
  have hdenNat : cycleDenominatorNat u = cycleDenominatorNat v := by
    simp [cycleDenominatorNat, hs, hl]
  have hv : 0 < cycleDenominator v := hden ▸ hd
  have hdu := (cycleRoot_den_eq_one_iff_dvd u hd).mp hleft
  have hdv : cycleDenominatorNat u ∣ wordNumerator v :=
    hdenNat ▸ (cycleRoot_den_eq_one_iff_dvd v hv).mp hright
  have hfactor : cycleDenominatorNat u ∣
      (2 : ℕ) ^ (p.sum + a) * 3 ^ q.length * (2 ^ t - 1) := by
    apply (Nat.dvd_add_iff_right hdv).mpr
    rw [← wordNumerator_adjacent_transfer p q a b t]
    exact hdu
  have hc : Nat.Coprime (cycleDenominatorNat u) ((2 : ℕ) ^ (p.sum + a) * 3 ^ q.length) :=
    ((cycleDenominatorNat_coprime_two u hd).pow_left _).symm.mul_right
      ((cycleDenominatorNat_coprime_three u hd).pow_left _).symm
  exact hc.dvd_of_dvd_mul_left hfactor

private theorem three_pow_mod_eight (k : ℕ) : (3 : ℕ) ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- A positive cycle denominator equal to one can occur only with length one. -/
theorem cycleDenominatorNat_eq_one_length {w : List ℕ}
    (hd : 0 < cycleDenominator w) (h : cycleDenominatorNat w = 1) : w.length = 1 := by
  have hsum := cycleDenominatorNat_add w hd
  rw [h, add_comm] at hsum
  have hsmall : w.sum < 3 := by
    by_contra! hlarge
    have he : (2 : ℕ) ^ w.sum % 8 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hlarge)
    rw [← hsum, Nat.add_mod] at he
    rcases three_pow_mod_eight w.length with h₃ | h₃ <;> rw [h₃] at he <;> norm_num at he
  have hpos : 0 < w.length := by
    by_contra! hzero
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [cycleDenominator, hw] at hd
  by_contra! hne
  have h₃ : (9 : ℕ) ≤ 3 ^ w.length := Nat.pow_le_pow_right
    (by decide : 0 < (3 : ℕ)) (show 2 ≤ w.length by omega)
  have h₂ : (2 : ℕ) ^ w.sum ≤ 4 := Nat.pow_le_pow_right
    (by decide : 0 < (2 : ℕ)) (show w.sum ≤ 2 by omega)
  omega

/-- Two words related by a unit adjacent transfer cannot both have integral roots. -/
theorem not_both_integral_of_adjacent_unit_transfer {p q : List ℕ} {a b : ℕ}
    (hd : 0 < cycleDenominator (p ++ ((a + 1) :: b :: q)))
    (hleft : (cycleRoot (p ++ ((a + 1) :: b :: q))).den = 1)
    (hright : (cycleRoot (p ++ (a :: (b + 1) :: q))).den = 1) : False := by
  have h₁ : cycleDenominatorNat (p ++ ((a + 1) :: b :: q)) = 1 :=
    Nat.dvd_one.mp (by simpa using cycleDenominatorNat_dvd_adjacent_transfer hd hleft hright)
  have hl := cycleDenominatorNat_eq_one_length hd h₁
  simp at hl
  omega

theorem cycleDenominator_list_rotate (w : List ℕ) (i : ℕ) :
    cycleDenominator (w.rotate i) = cycleDenominator w := by
  let u := w.take (i % w.length)
  let v := w.drop (i % w.length)
  have h : u ++ v = w := List.take_append_drop _ _
  calc
    cycleDenominator (w.rotate i) = cycleDenominator (v ++ u) := by
      rw [List.rotate_eq_drop_append_take_mod]
    _ = cycleDenominator (u ++ v) := by
      simp only [cycleDenominator, List.sum_append, List.length_append]
      rw [Nat.add_comm v.sum u.sum, Nat.add_comm v.length u.length]
    _ = cycleDenominator w := congrArg _ h

theorem cycleRoot_den_list_rotate (w : List ℕ) (i : ℕ) (hd : 0 < cycleDenominator w) :
    (cycleRoot (w.rotate i)).den = (cycleRoot w).den := by
  let u := w.take (i % w.length)
  let v := w.drop (i % w.length)
  have h : u ++ v = w := List.take_append_drop _ _
  have hp : 0 < cycleDenominator (u ++ v) := by simpa only [h] using hd
  calc
    (cycleRoot (w.rotate i)).den = (cycleRoot (v ++ u)).den := by
      rw [List.rotate_eq_drop_append_take_mod]
    _ = (cycleRoot (u ++ v)).den := (cycleRoot_den_append_comm _ _ hp).symm
    _ = (cycleRoot w).den := congrArg (fun w => (cycleRoot w).den) h

/-- A word with two rotations differing by an adjacent unit transfer has no integral root. -/
theorem not_integral_of_adjacent_unit_transfer_rotations {w p q : List ℕ} {a b i j : ℕ}
    (hd : 0 < cycleDenominator w)
    (hleft : w.rotate i = p ++ ((a + 1) :: b :: q))
    (hright : w.rotate j = p ++ (a :: (b + 1) :: q)) : (cycleRoot w).den ≠ 1 := by
  intro h
  have hd' : 0 < cycleDenominator (w.rotate i) := cycleDenominator_list_rotate w i ▸ hd
  have hu := (cycleRoot_den_list_rotate w i hd).trans h
  have hv := (cycleRoot_den_list_rotate w j hd).trans h
  rw [hleft] at hd' hu
  rw [hright] at hv
  exact not_both_integral_of_adjacent_unit_transfer hd' hu hv

#print axioms affineWord_difference
#print axioms affineWord_start_difference_dvd
#print axioms affineWord_end_difference_dvd
#print axioms affineWord_window_difference_dvd
#print axioms wordNumerator_adjacent_transfer
#print axioms cycleDenominatorNat_dvd_adjacent_transfer
#print axioms cycleDenominatorNat_eq_one_length
#print axioms not_both_integral_of_adjacent_unit_transfer
#print axioms cycleDenominator_list_rotate
#print axioms cycleRoot_den_list_rotate
#print axioms not_integral_of_adjacent_unit_transfer_rotations

end CollatzConjecture
