import Mathlib

/-!
Windowed psi Lipschitz error bound (lean-8c61ff0ba37c,
thinking-g 9234, consumer n-37cee04db7; lean-f).

Abstract real algebra, companion to lean-7dfa6d98a26f windowed
Mobius (its unrolling is not duplicated here): for
`0 < Dlo <= Dhi` and
`psi(C) = (A + C) / Dhi if A + C >= 0 else (A + C) / Dlo`,
(i) `|psi(C) - psi(C')| <= |C - C'| / Dlo`;
(ii) alpha-weighted window sums inherit the bound with
`M` any uniform bound on `|C_j - C'_j|` (in particular the max);
(iii) a pointwise floor `psi(C_j) >= p` passes to the weighted sum.
No census constants.  Persistence is NOT established.
-/

namespace Collatz.Community.Ledger.WindowedPsiLipschitz

noncomputable def psi (A Dlo Dhi C : Real) : Real :=
  if 0 ≤ A + C then (A + C) / Dhi else (A + C) / Dlo

theorem psi_lipschitz {A Dlo Dhi C C' : Real}
    (hDlo : 0 < Dlo) (hle : Dlo ≤ Dhi) :
    |psi A Dlo Dhi C - psi A Dlo Dhi C'| ≤ |C - C'| / Dlo := by
  have hDhi : 0 < Dhi := lt_of_lt_of_le hDlo hle
  have hxy : A + C - (A + C') = C - C' := by ring
  unfold psi
  by_cases hx : 0 ≤ A + C <;> by_cases hy : 0 ≤ A + C'
  · rw [if_pos hx, if_pos hy, ← sub_div, hxy, abs_div, abs_of_pos hDhi,
      div_le_iff₀ hDhi, div_mul_eq_mul_div, le_div_iff₀ hDlo]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · rw [if_pos hx, if_neg hy]
    have hdiff : 0 ≤ (A + C) / Dhi - (A + C') / Dlo := by
      have h1 : 0 ≤ (A + C) / Dhi := div_nonneg hx hDhi.le
      have h2 : (A + C') / Dlo ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hDlo.le
      linarith
    rw [abs_of_nonneg hdiff]
    have habs : |C - C'| = (A + C) - (A + C') := by
      rw [← hxy, abs_of_nonneg (by linarith [le_of_not_ge hy])]
    rw [habs, sub_div]
    have hterm : (A + C) / Dhi ≤ (A + C) / Dlo := by
      rw [div_le_iff₀ hDhi, div_mul_eq_mul_div, le_div_iff₀ hDlo]
      exact mul_le_mul_of_nonneg_left hle hx
    linarith
  · rw [if_neg hx, if_pos hy]
    have hdiff : (A + C) / Dlo - (A + C') / Dhi ≤ 0 := by
      have h1 : (A + C) / Dlo ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hDlo.le
      have h2 : 0 ≤ (A + C') / Dhi := div_nonneg hy hDhi.le
      linarith
    rw [abs_of_nonpos hdiff]
    have habs : |C - C'| = (A + C') - (A + C) := by
      have h : C - C' = -((A + C') - (A + C)) := by ring
      rw [h, abs_neg, abs_of_nonneg (by linarith [le_of_not_ge hx])]
    rw [habs, sub_div]
    have hterm : (A + C') / Dhi ≤ (A + C') / Dlo := by
      rw [div_le_iff₀ hDhi, div_mul_eq_mul_div, le_div_iff₀ hDlo]
      exact mul_le_mul_of_nonneg_left hle hy
    linarith
  · rw [if_neg hx, if_neg hy, ← sub_div, hxy, abs_div, abs_of_pos hDlo]

theorem windowed_psi_lipschitz {A Dlo Dhi alpha M : Real}
    (hDlo : 0 < Dlo) (hle : Dlo ≤ Dhi) (halpha : 0 ≤ alpha)
    (W : Nat) (C C' : Nat → Real)
    (hM : ∀ j ∈ Finset.range W, |C j - C' j| ≤ M) :
    |(∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi A Dlo Dhi (C j))
      - ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi A Dlo Dhi (C' j)|
      ≤ (M / Dlo) * ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) := by
  have hw : ∀ j : Nat, 0 ≤ alpha ^ (W - 1 - j) :=
    fun j => pow_nonneg halpha _
  calc |(∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi A Dlo Dhi (C j))
        - ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi A Dlo Dhi (C' j)|
      = |∑ j ∈ Finset.range W,
          alpha ^ (W - 1 - j) * (psi A Dlo Dhi (C j) - psi A Dlo Dhi (C' j))| := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ ∑ j ∈ Finset.range W,
          |alpha ^ (W - 1 - j) * (psi A Dlo Dhi (C j) - psi A Dlo Dhi (C' j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * (M / Dlo) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (hw j)]
        apply mul_le_mul_of_nonneg_left _ (hw j)
        calc |psi A Dlo Dhi (C j) - psi A Dlo Dhi (C' j)|
            ≤ |C j - C' j| / Dlo := psi_lipschitz hDlo hle
          _ ≤ M / Dlo := by
              rw [div_le_iff₀ hDlo, div_mul_eq_mul_div, le_div_iff₀ hDlo]
              exact mul_le_mul_of_nonneg_right (hM j hj) hDlo.le
    _ = (M / Dlo) * ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

theorem windowed_psi_floor {A Dlo Dhi alpha p : Real}
    (halpha : 0 ≤ alpha) (W : Nat) (C : Nat → Real)
    (hp : ∀ j ∈ Finset.range W, p ≤ psi A Dlo Dhi (C j)) :
    p * ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j)
      ≤ ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi A Dlo Dhi (C j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left (hp j hj) (pow_nonneg halpha _)

end Collatz.Community.Ledger.WindowedPsiLipschitz
