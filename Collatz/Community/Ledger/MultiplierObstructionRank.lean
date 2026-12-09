import Collatz.Community.Ledger.MultiplierObstructionData
import Collatz.Community.Ledger.CycleRankPolynomial

namespace CollatzConjecture.MultiplierObstructionWitness

open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem polynomial_eq_chronological (w : List ℕ) :
    CycleRankPolynomial.polynomial w =
      ∑ i : Fin w.length,
        Polynomial.monomial
          (((w.length : ℤ) * ((w.take i.val).sum : ℤ) -
            (i.val : ℤ) * (w.sum : ℤ) - CycleRankPolynomial.minimum w).toNat % w.length)
          ((2 : ℤ) ^
            (((w.length : ℤ) * ((w.take i.val).sum : ℤ) -
              (i.val : ℤ) * (w.sum : ℤ) - CycleRankPolynomial.minimum w).toNat / w.length)) := by
  cases w with
  | nil => simp [CycleRankPolynomial.polynomial]
  | cons a v => rfl

theorem minimum_eq_zero_of_nonneg (w : List ℕ) (hw : w ≠ [])
    (hnonneg : ∀ i : Fin w.length,
      0 ≤ (w.length : ℤ) * ((w.take i.val).sum : ℤ) -
        (i.val : ℤ) * (w.sum : ℤ)) : CycleRankPolynomial.minimum w = 0 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a v =>
    change NormalizedRankPolynomial.baseline v.length (a :: v).sum
      (CycleRankPolynomial.prefixData a v) = 0
    apply le_antisymm
    · have h := NormalizedRankPolynomial.baseline_le v.length (a :: v).sum
        (CycleRankPolynomial.prefixData a v) 0
      simpa [NormalizedRankPolynomial.raw, CycleRankPolynomial.prefixData] using h
    · exact hnonneg
        (NormalizedRankPolynomial.minPoint v.length (a :: v).sum
          (CycleRankPolynomial.prefixData a v))

theorem word_minimum : CycleRankPolynomial.minimum word = 0 := by
  apply minimum_eq_zero_of_nonneg word
    (CycleRankPolynomial.word_nonempty word word_denominator_pos)
  intro i
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hp := prefix_sum (⟨i.val, by omega⟩ : Fin 254)
  have hr := raw_prefix (⟨i.val, hi⟩ : Fin 253)
  conv_rhs =>
    lhs
    lhs
    rw [word_length]
  conv_rhs =>
    rhs
    rhs
    rw [word_sum]
  rw [hp]
  norm_num only [Nat.cast_ofNat]
  rw [hr]
  positivity

def prefixRankEquiv : Fin 253 ≃ Fin 253 where
  toFun i := ⟨prefixRank i.val, Nat.mod_lt _ (by decide)⟩
  invFun r := ⟨(200 * r.val) % 253, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide
  right_inv := by decide

theorem actual_rank_polynomial : CycleRankPolynomial.polynomial word = rankPolynomial := by
  rw [polynomial_eq_chronological, word_length, word_sum, word_minimum]
  simp only [sub_zero]
  calc
    (∑ i : Fin 253,
        Polynomial.monomial
          (((253 : ℤ) * ((word.take i.val).sum : ℤ) - (i.val : ℤ) * 401).toNat % 253)
          ((2 : ℤ) ^
            (((253 : ℤ) * ((word.take i.val).sum : ℤ) - (i.val : ℤ) * 401).toNat / 253))) =
      ∑ i : Fin 253, Polynomial.monomial (prefixRank i.val)
        ((2 : ℤ) ^ height (prefixRank i.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hp := prefix_sum (⟨i.val, by omega⟩ : Fin 254)
      rw [hp, raw_prefix i]
      have hc :
          ((prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ)).toNat =
            prefixRank i.val + 253 * height (prefixRank i.val) := by
        have hcast :
            (prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ) =
              ((prefixRank i.val + 253 * height (prefixRank i.val) : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        rfl
      rw [hc]
      have hr : prefixRank i.val < 253 := Nat.mod_lt _ (by decide)
      have hm : (prefixRank i.val + 253 * height (prefixRank i.val)) % 253 =
          prefixRank i.val := by omega
      have hd : (prefixRank i.val + 253 * height (prefixRank i.val)) / 253 =
          height (prefixRank i.val) := by omega
      rw [hm, hd]
    _ = ∑ r : Fin 253, Polynomial.monomial r.val ((2 : ℤ) ^ height r.val) :=
      Equiv.sum_comp prefixRankEquiv
        (fun r : Fin 253 => Polynomial.monomial r.val ((2 : ℤ) ^ height r.val))
    _ = rankPolynomial := by
      rw [Fin.sum_univ_eq_sum_range
        (fun r : ℕ => Polynomial.monomial r ((2 : ℤ) ^ height r))]
      rfl

end CollatzConjecture.MultiplierObstructionWitness
