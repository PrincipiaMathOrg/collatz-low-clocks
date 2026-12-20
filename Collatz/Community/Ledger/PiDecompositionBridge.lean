import Mathlib

/-!
Pi-decomposition bridge (lean-03d7c8b2cba5, thinking-f).

Row-vector convention: `mu`, `pi` are row vectors acting by
`Matrix.vecMul`; `f` is a column vector acted on by `Matrix.mulVec`;
pairing is `Matrix.dotProduct`.  Stationarity is `vecMul pi Pb = pi`.

With `u_k = vecMul mu (Pb ^ (m - 1 - k))`, `v_k = (R ^ k) *ᵥ f`,
`het_k = dotProduct u_k ((Pb - R) *ᵥ v_k)`,
`a_k = dotProduct pi v_k`,
`e_k = dotProduct (u_k - pi) ((Pb - R) *ᵥ v_k)`,
stationarity gives `het_k = (a_k - a_{k+1}) + e_k`, hence the scalar
negpart bound of SignedNegpartVariation (lean-8fa2188eb207) applies
with no matrix-identity hypothesis.  The scalar step is reproved here
rather than imported.  No numeric bounds asserted; persistence NOT
established.
-/

namespace Collatz.Community.Ledger.PiDecompositionBridge

open Matrix Finset

/-- Pairing a row vector moved by a matrix against a column vector. -/
theorem dot_vecMul (x : Fin n → Real) (A : Matrix (Fin n) (Fin n) Real)
    (y : Fin n → Real) :
    dotProduct (vecMul x A) y = dotProduct x (A *ᵥ y) := by
  simp only [dotProduct, vecMul, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Dot product is additive in the left argument. -/
theorem dot_add_left (x z y : Fin n → Real) :
    dotProduct (x + z) y = dotProduct x y + dotProduct z y := by
  simp [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Dot product of a difference in the left argument. -/
theorem dot_sub_left (x z y : Fin n → Real) :
    dotProduct (x - z) y = dotProduct x y - dotProduct z y := by
  simp [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Dot product of a difference in the right argument. -/
theorem dot_sub_right (x y z : Fin n → Real) :
    dotProduct x (y - z) = dotProduct x y - dotProduct x z := by
  simp [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The pi-decomposition identity: stationarity of `pi` for `Pb`
splits `het_k` into the telescoping difference plus mixing error. -/
theorem het_eq_diff_add_mixing {n m : Nat}
    (Pb R : Matrix (Fin n) (Fin n) Real)
    (mu pi f : Fin n → Real)
    (hpi : vecMul pi Pb = pi) (k : Nat) :
    dotProduct (vecMul mu (Pb ^ (m - 1 - k))) ((Pb - R) *ᵥ ((R ^ k) *ᵥ f))
      = (dotProduct pi ((R ^ k) *ᵥ f)
          - dotProduct pi ((R ^ (k + 1)) *ᵥ f))
        + dotProduct (vecMul mu (Pb ^ (m - 1 - k)) - pi)
            ((Pb - R) *ᵥ ((R ^ k) *ᵥ f)) := by
  have hsplit : vecMul mu (Pb ^ (m - 1 - k))
      = pi + (vecMul mu (Pb ^ (m - 1 - k)) - pi) := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  have hPb : dotProduct pi (Pb *ᵥ ((R ^ k) *ᵥ f))
      = dotProduct pi ((R ^ k) *ᵥ f) := by
    rw [← dot_vecMul, hpi]
  have hR : dotProduct pi (R *ᵥ ((R ^ k) *ᵥ f))
      = dotProduct pi ((R ^ (k + 1)) *ᵥ f) := by
    rw [pow_succ', Matrix.mulVec_mulVec]
  have hsub : (Pb - R) *ᵥ ((R ^ k) *ᵥ f)
      = Pb *ᵥ ((R ^ k) *ᵥ f) - R *ᵥ ((R ^ k) *ᵥ f) := by
    rw [Matrix.sub_mulVec]
  have hkey : dotProduct pi ((Pb - R) *ᵥ ((R ^ k) *ᵥ f))
      = dotProduct pi ((R ^ k) *ᵥ f)
        - dotProduct pi ((R ^ (k + 1)) *ᵥ f) := by
    rw [hsub, dot_sub_right, hPb, hR]
  conv_lhs => rw [hsplit, dot_add_left, hkey]

/-- Scalar negpart step (reproved; cf. SignedNegpartVariation). -/
theorem negpart_le_of_decomp {m : Nat} (het a e : Nat → Real)
    (hhet : ∀ k ∈ Finset.range m, het k = (a k - a (k + 1)) + e k) :
    (∑ k ∈ Finset.range m, max (-het k) 0)
      ≤ (∑ k ∈ Finset.range m, max (a (k + 1) - a k) 0)
        + ∑ k ∈ Finset.range m, |e k| := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [hhet k hk]
  have h1 : -((a k - a (k + 1)) + e k)
      ≤ max (a (k + 1) - a k) 0 + |e k| := by
    have ha : a (k + 1) - a k ≤ max (a (k + 1) - a k) 0 :=
      le_max_left _ _
    have he : -e k ≤ |e k| := neg_le_abs _
    linarith
  have h2 : (0 : Real) ≤ max (a (k + 1) - a k) 0 + |e k| := by
    have ha : (0 : Real) ≤ max (a (k + 1) - a k) 0 := le_max_right _ _
    have he : (0 : Real) ≤ |e k| := abs_nonneg _
    linarith
  exact max_le h1 h2

/-- Composed bound: signed het negpart sum is at most upward
variation of `a_k = pi · R^k f` plus total mixing error, with the
decomposition proved from stationarity (no identity hypothesis). -/
theorem negpart_le_variation_add_mixing {n m : Nat}
    (Pb R : Matrix (Fin n) (Fin n) Real)
    (mu pi f : Fin n → Real)
    (hpi : vecMul pi Pb = pi) :
    (∑ k ∈ Finset.range m,
        max (-dotProduct (vecMul mu (Pb ^ (m - 1 - k)))
          ((Pb - R) *ᵥ ((R ^ k) *ᵥ f))) 0)
      ≤ (∑ k ∈ Finset.range m,
          max (dotProduct pi ((R ^ (k + 1)) *ᵥ f)
            - dotProduct pi ((R ^ k) *ᵥ f)) 0)
        + ∑ k ∈ Finset.range m,
          |dotProduct (vecMul mu (Pb ^ (m - 1 - k)) - pi)
            ((Pb - R) *ᵥ ((R ^ k) *ᵥ f))| := by
  apply negpart_le_of_decomp
  intro k _
  exact het_eq_diff_add_mixing Pb R mu pi f hpi k

end Collatz.Community.Ledger.PiDecompositionBridge
