import Mathlib
import Collatz.Community.Ledger.DriftDescentEmber10

namespace CollatzConjecture.AffineWordIdentityEmber10

open CollatzConjecture.DriftDescentEmber10

/-- Odd-step count of the length-`J` shortcut orbit starting at `n`:
the number of odd letters in the orbit parity word, recursed step by
step from the front. -/
def orbOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | J + 1, n => (if n % 2 = 1 then 1 else 0) + orbOdds J (T n)

/-- Offset of the length-`J` shortcut orbit starting at `n`, recursed
step by step from the front: an odd first step contributes
`3 ^ (odd count of the tail)`, every step doubles the tail offset. -/
def orbOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | J + 1, n =>
      (if n % 2 = 1 then 3 ^ (orbOdds J (T n)) else 0) + 2 * orbOffset J (T n)

/-- The odd count of a length-`J` orbit word is at most `J`. -/
theorem orbOdds_le (J n : ℕ) : orbOdds J n ≤ J := by
  induction J generalizing n with
  | zero => simp [orbOdds]
  | succ J ih =>
    have hih := ih (T n)
    simp only [orbOdds]
    split_ifs <;> omega

/-- Affine word identity for shortcut iterates: for every `J` and `n`,
`2 ^ J * T^[J] n = 3 ^ (orbOdds J n) * n + orbOffset J n`, where
`orbOdds` is the odd count and `orbOffset` the offset of the orbit
parity word of length `J` starting at `n`. This supplies hypothesis
`haff` of `DriftDescentEmber10.drift_descent_iterate` unconditionally. -/
theorem affine_identity (J n : ℕ) :
    2 ^ J * T^[J] n = 3 ^ (orbOdds J n) * n + orbOffset J n := by
  induction J generalizing n with
  | zero => simp [orbOdds, orbOffset]
  | succ J ih =>
    have hih := ih (T n)
    rw [Function.iterate_succ_apply]
    by_cases hodd : n % 2 = 1
    · have hTn : T n = (3 * n + 1) / 2 := by
        simp only [T, if_neg (show ¬ n % 2 = 0 by omega)]
      have h2Tn : 2 * T n = 3 * n + 1 := by rw [hTn]; omega
      simp only [orbOdds, orbOffset, if_pos hodd]
      calc 2 ^ (J + 1) * T^[J] (T n)
          = 2 * (3 ^ (orbOdds J (T n)) * T n + orbOffset J (T n)) := by
            have e : 2 ^ (J + 1) * T^[J] (T n) = 2 * (2 ^ J * T^[J] (T n)) := by
              rw [pow_succ]; ring
            rw [e, hih]
        _ = 3 ^ (orbOdds J (T n)) * (2 * T n) + 2 * orbOffset J (T n) := by ring
        _ = 3 ^ (orbOdds J (T n)) * (3 * n + 1) + 2 * orbOffset J (T n) := by
            rw [h2Tn]
        _ = 3 ^ (1 + orbOdds J (T n)) * n
            + (3 ^ (orbOdds J (T n)) + 2 * orbOffset J (T n)) := by
            rw [pow_add]; ring
    · have heven : n % 2 = 0 := by omega
      have hTn : T n = n / 2 := by
        simp only [T, if_pos heven]
      have h2Tn : 2 * T n = n := by rw [hTn]; omega
      simp only [orbOdds, orbOffset, if_neg hodd, zero_add]
      calc 2 ^ (J + 1) * T^[J] (T n)
          = 2 * (3 ^ (orbOdds J (T n)) * T n + orbOffset J (T n)) := by
            have e : 2 ^ (J + 1) * T^[J] (T n) = 2 * (2 ^ J * T^[J] (T n)) := by
              rw [pow_succ]; ring
            rw [e, hih]
        _ = 3 ^ (orbOdds J (T n)) * (2 * T n) + 2 * orbOffset J (T n) := by ring
        _ = 3 ^ (orbOdds J (T n)) * n + 2 * orbOffset J (T n) := by rw [h2Tn]

/-- Offset bound for orbit words: the offset of a length-`J` orbit
word with `D = orbOdds J n` odd letters satisfies
`orbOffset J n ≤ 2 ^ (J - D) * 3 ^ D`. This supplies hypothesis `hs`
of `DriftDescentEmber10.drift_descent_iterate` unconditionally. -/
theorem orbOffset_le (J n : ℕ) :
    orbOffset J n ≤ 2 ^ (J - orbOdds J n) * 3 ^ (orbOdds J n) := by
  induction J generalizing n with
  | zero => simp [orbOdds, orbOffset]
  | succ J ih =>
    have hle := ih (T n)
    have hDJ : orbOdds J (T n) ≤ J := orbOdds_le J (T n)
    by_cases hodd : n % 2 = 1
    · have hD : orbOdds (J + 1) n = 1 + orbOdds J (T n) := by
        simp only [orbOdds, if_pos hodd]
      have hs : orbOffset (J + 1) n
          = 3 ^ (orbOdds J (T n)) + 2 * orbOffset J (T n) := by
        simp only [orbOffset, if_pos hodd]
      have hexp : J + 1 - (1 + orbOdds J (T n)) = J - orbOdds J (T n) := by omega
      have hB : (1 : ℕ) ≤ 2 ^ (J - orbOdds J (T n)) :=
        Nat.one_le_pow _ _ (by norm_num)
      have hA : 3 ^ (orbOdds J (T n))
          ≤ 2 ^ (J - orbOdds J (T n)) * 3 ^ (orbOdds J (T n)) := by
        calc 3 ^ (orbOdds J (T n)) = 1 * 3 ^ (orbOdds J (T n)) := (one_mul _).symm
          _ ≤ 2 ^ (J - orbOdds J (T n)) * 3 ^ (orbOdds J (T n)) :=
              Nat.mul_le_mul_right _ hB
      rw [hs, hD, hexp, pow_add]
      have h3 : 2 ^ (J - orbOdds J (T n)) * (3 ^ 1 * 3 ^ (orbOdds J (T n)))
          = 3 * (2 ^ (J - orbOdds J (T n)) * 3 ^ (orbOdds J (T n))) := by ring
      rw [h3]
      omega
    · have hD : orbOdds (J + 1) n = orbOdds J (T n) := by
        simp only [orbOdds, if_neg hodd, zero_add]
      have hs : orbOffset (J + 1) n = 2 * orbOffset J (T n) := by
        simp only [orbOffset, if_neg hodd, zero_add]
      have hexp : J + 1 - orbOdds J (T n) = (J - orbOdds J (T n)) + 1 := by omega
      rw [hs, hD, hexp, pow_succ]
      have h3 : 2 ^ (J - orbOdds J (T n)) * 2 * 3 ^ (orbOdds J (T n))
          = 2 * (2 ^ (J - orbOdds J (T n)) * 3 ^ (orbOdds J (T n))) := by ring
      rw [h3]
      omega

/-- Orbit descent from drift: under the drift hypothesis at the actual
orbit odd count `D = orbOdds J n` (with `J = 5 * k`) and the size bound
`2 ^ (J - D) < n`, the shortcut iterate descends, `T^[J] n < n`. The
affine identity and offset bound are supplied unconditionally by
`affine_identity` and `orbOffset_le`. -/
theorem orbit_descent_of_drift {k J n : ℕ} {δ : ℝ}
    (hJ : J = 5 * k)
    (hdrift : (orbOdds J n : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2
      ≤ -δ * (k : ℝ))
    (hδk : Real.log 2 ≤ δ * (k : ℝ))
    (hn : 2 ^ (J - orbOdds J n) < n) :
    T^[J] n < n :=
  CollatzConjecture.DriftDescentEmber10.drift_descent_iterate hJ (orbOdds_le J n)
    hdrift hδk (affine_identity J n) (orbOffset_le J n) hn

end CollatzConjecture.AffineWordIdentityEmber10
