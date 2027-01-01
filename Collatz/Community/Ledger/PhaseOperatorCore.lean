import Mathlib

/- Phase operator thirds / Jensen obstruction, staged abstract core
(part lean-a180ed46b4d7).

Finite-level pieces that do not depend on the exact source
definitions: the thirds class `{u : Fin (3 * N) // u % 3 = 0}` is
in bijection with `Fin N` (divide by three); a Collatz-Wielandt
ratio bound `lambda <= Fbar s / (A Fbar) s` at every site where
`lambda * (A Fbar) s <= Fbar s` and `(A Fbar) s > 0` (the
interface form of `T (A Fbar) = Fbar`); the mean-gap sum identity
`sum (TF - SbarF) = sum TF - sum SbarF` with the triangle bound
`sum |TF - SbarF| <= sum |TF| + sum |SbarF|`; and the exact Jensen
ratio `25275 / 23569 > 1`, so an energy estimate with that factor
cannot by itself certify a one-step contraction factor `< 1`:
any `E' <= (25275 / 23569) * E` is compatible with `E' = E > 0`.

NOT established here: the exact branch definitions `{g0,g1,g2}`,
`T (A Fbar) = Fbar` for the actual operators, the Perron
eigenfunction mean-gap identity with constant `3`, the Jensen
sibling-energy bound itself, lambda_L -> 1 or its failure, and
any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseOperatorCore

/-- Thirds bijection: multiples of three in `Fin (3 * N)` are
exactly `Fin N` scaled by three. -/
def thirdsEquiv (N : ℕ) :
    {u : Fin (3 * N) // u.val % 3 = 0} ≃ Fin N where
  toFun u := ⟨u.val.val / 3, by
    have h := u.val.isLt
    omega⟩
  invFun n := ⟨⟨3 * n.val, by have h := n.isLt; omega⟩, by
    simp⟩
  left_inv u := by
    apply Subtype.ext
    apply Fin.ext
    show 3 * (u.val.val / 3) = u.val.val
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero u.property)
  right_inv n := by
    apply Fin.ext
    show 3 * n.val / 3 = n.val
    exact Nat.mul_div_cancel_left n.val (show 0 < 3 by norm_num)

/-- Collatz-Wielandt ratio bound at a site. -/
theorem wielandt_ratio {lambda F AF : ℝ} (hAF : 0 < AF)
    (h : lambda * AF ≤ F) : lambda ≤ F / AF := by
  rw [le_div_iff₀ hAF]
  linarith [h]

/-- Mean-gap sum identity over a finite site set. -/
theorem mean_gap_sum {ι : Type*} (s : Finset ι) (TF SbarF : ι → ℝ) :
    ∑ i ∈ s, (TF i - SbarF i)
      = (∑ i ∈ s, TF i) - ∑ i ∈ s, SbarF i :=
  Finset.sum_sub_distrib TF SbarF

/-- Triangle bound for the mean-gap numerator. -/
theorem mean_gap_abs_le {ι : Type*} (s : Finset ι) (TF SbarF : ι → ℝ) :
    ∑ i ∈ s, |TF i - SbarF i|
      ≤ (∑ i ∈ s, |TF i|) + ∑ i ∈ s, |SbarF i| := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc |TF i - SbarF i| ≤ |TF i| + |-SbarF i| := abs_add_le _ _
    _ = |TF i| + |SbarF i| := by rw [abs_neg]

/-- Exact Jensen ratio exceeds one. -/
theorem jensen_ratio_gt_one : (1 : ℝ) < 25275 / 23569 := by
  norm_num

/-- An energy estimate with factor `25275 / 23569` cannot by
itself certify strict one-step contraction: it is compatible
with no contraction at all (`E' = E > 0`). -/
theorem jensen_factor_no_contraction {E : ℝ} (hE : 0 < E) :
    E ≤ (25275 / 23569) * E ∧ ¬ E < E := by
  constructor
  · have h := jensen_ratio_gt_one
    nlinarith
  · exact lt_irrefl E

end CollatzConjecture.PhaseOperatorCore
