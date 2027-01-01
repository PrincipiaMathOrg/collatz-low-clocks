import Mathlib
import Collatz.Community.Ledger.CoarseLevelBound

/-!
# Parity-forced level bound for the subtree count difference

conj-H §2 (Lemma 2.1 / Cor 2.3), improving lean-72's `lev_D_le`:
`|Δ_k D_n (y)| ≤ (3/4)ⁿ C(⌊(n+k-1)/2⌋, k-1)` (against `½ (3/4)ⁿ C(n, k-1)`).

Proof: the branch `1[y ≡ 2]` of `𝓛` and the branch `1[2y ≡ 2]` of the second `𝓛` are mutually
exclusive (parity forcing: at most one of two consecutive steps can take the `(2y-1)/3` branch
with the doubling in between). Two applications of `lev_L` therefore give
`|Δ_k D_{n+2}| ≤ (9/16)|Δ_k D_n| + max((9/16)|Δ_{k-1} D_n|, (3/4)|Δ_{k-1} D_{n+1}|)`,
and Pascal's rule `C(m+1, k-1) = C(m, k-1) + C(m, k-2)` closes the two-step induction
(with base cases `n = 0, 1` from `lev_D_le`). All definitions are imported from
`Collatz.Community.Ledger.CoarseLevelBound` (lean-72).
-/

namespace CollatzConjecture
namespace ParityLevelBound

open Finset Function CoarseLevelBound BackwardChainEquidist

/-- The parity bound `a(n,k) = C(⌊(n+k-1)/2⌋, k-1)` as a rational. -/
def pb (n k : ℕ) : ℚ := (((n + k - 1) / 2).choose (k - 1) : ℕ)

theorem pb_nonneg (n k : ℕ) : 0 ≤ pb n k := by unfold pb; positivity

theorem lev_D_parity_aux (M : ℕ) : ∀ n, n + 2 ≤ M → ∀ k, 1 ≤ k → ∀ y,
    |lev M k (D n) y| ≤ (3 / 4) ^ n * pb n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hM k hk y
  match n, ih, hM with
  | 0, _, hM =>
    have h := lev_D_le (n := 0) (M := M) hk (by omega) y
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simp only [pb, pow_zero, one_mul] at h ⊢; norm_num at h ⊢; linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      simp only [Nat.cast_zero, mul_zero] at h
      exact h.trans (by simp only [pow_zero, one_mul]; exact pb_nonneg 0 k)
  | 1, _, hM =>
    have h := lev_D_le (n := 1) (M := M) hk (by omega) y
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · simp only [pb] at h ⊢; norm_num at h ⊢; linarith
    · simp only [pb] at h ⊢; norm_num at h ⊢; linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      simp only [Nat.cast_zero, mul_zero] at h
      exact h.trans (by have := pb_nonneg 1 k; positivity)
  | n + 2, ih, hM =>
    have ih0 := ih n (by omega) (by omega)
    have ih1 := ih (n + 1) (by omega) (by omega)
    have hp0 : Periodic (D n) (3 ^ (M - 1)) := periodic_mono (D_periodic n) (by omega)
    have hp1 : Periodic (D (n + 1)) (3 ^ (M - 1)) :=
      periodic_mono (D_periodic (n + 1)) (by omega)
    have h34 : (0 : ℚ) < 3 / 4 := by norm_num
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · -- level 1: a single step suffices
      rw [D_succ, lev_one_L (by omega) hp1 (D_mean (by omega)), abs_mul, abs_of_pos h34]
      have h1 := ih1 1 le_rfl (2 * y)
      have e1 : pb (n + 1) 1 = 1 := by simp [pb]
      have e2 : pb (n + 2) 1 = 1 := by simp [pb]
      rw [e1] at h1; rw [e2, pow_succ]
      nlinarith
    · rcases le_or_gt k M with hkM | hkM
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        set m := (n + j + 1) / 2 with hm
        -- the bound values
        have eA : pb n (j + 2) = (m.choose (j + 1) : ℚ) := by
          simp only [pb]; rw [show n + (j + 2) - 1 = n + j + 1 by omega]; rfl
        have eT : pb (n + 2) (j + 2) = ((m + 1).choose (j + 1) : ℚ) := by
          simp only [pb]
          rw [show n + 2 + (j + 2) - 1 = n + j + 1 + 2 by omega,
            show (n + j + 1 + 2) / 2 = m + 1 by omega]; rfl
        have eB1 : pb (n + 1) (j + 1) = (m.choose j : ℚ) := by
          simp only [pb]; rw [show n + 1 + (j + 1) - 1 = n + j + 1 by omega]; rfl
        have eB0 : pb n (j + 1) ≤ (m.choose j : ℚ) := by
          simp only [pb]
          exact_mod_cast Nat.choose_le_choose j (by omega)
        have hC : ((m + 1).choose (j + 1) : ℚ) = m.choose j + m.choose (j + 1) := by
          rw [Nat.choose_succ_succ]; push_cast; ring
        -- unfold two steps
        have inner : lev M (j + 2) (D (n + 1)) (2 * y) =
            3 / 4 * lev M (j + 2) (D n) (2 * (2 * y)) +
              3 / 4 * (if (2 * y) % 3 = 2 then lev M (j + 1) (D n) ((2 * (2 * y) - 1) / 3)
                else 0) := by
          rw [D_succ, lev_L hk2 hkM hp0, show j + 2 - 1 = j + 1 by omega]
        rw [D_succ (n + 1), lev_L hk2 hkM hp1]
        simp only [show j + 2 - 1 = j + 1 by omega]
        rw [inner]
        have a0 := ih0 (j + 2) hk (2 * (2 * y))
        have a1 := ih0 (j + 1) (by omega) ((2 * (2 * y) - 1) / 3)
        have b1 := ih1 (j + 1) (by omega) ((2 * y - 1) / 3)
        rw [eA] at a0; rw [eB1] at b1
        have a1' := a1.trans (mul_le_mul_of_nonneg_left eB0 (by positivity))
        have hc0 : (0 : ℚ) ≤ (m.choose j : ℚ) := by positivity
        have hcA : (0 : ℚ) ≤ (m.choose (j + 1) : ℚ) := by positivity
        have hpow : (0 : ℚ) ≤ (3 / 4) ^ n := by positivity
        rw [eT, hC]
        rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with hy | hy | hy
        · have h2y : (2 * y) % 3 ≠ 2 := by omega
          simp only [hy, h2y, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
          rw [abs_mul, abs_mul, abs_of_pos h34, pow_succ, pow_succ]
          nlinarith
        · have h2y : (2 * y) % 3 = 2 := by omega
          simp only [hy, h2y, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
          have ht := abs_add_le (3 / 4 * lev M (j + 2) (D n) (2 * (2 * y)))
            (3 / 4 * lev M (j + 1) (D n) ((2 * (2 * y) - 1) / 3))
          rw [abs_mul, abs_mul, abs_of_pos h34] at ht
          rw [abs_mul, abs_of_pos h34, pow_succ, pow_succ]
          nlinarith
        · have h2y : (2 * y) % 3 ≠ 2 := by omega
          simp only [hy, h2y, ↓reduceIte, mul_zero, add_zero]
          have ht := abs_add_le (3 / 4 * (3 / 4 * lev M (j + 2) (D n) (2 * (2 * y))))
            (3 / 4 * lev M (j + 1) (D (n + 1)) ((2 * y - 1) / 3))
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos h34] at ht
          rw [pow_succ] at b1
          rw [pow_succ, pow_succ]
          linarith
      · rw [lev_eq_zero_of_lt hkM, abs_zero]
        have := pb_nonneg (n + 2) k
        positivity

/-- **Parity-forced level bound** (conj-H Cor 2.3): for every `n`, level `k ≥ 1`, point `y`
and depth `M ≥ n + 1`, `|Δ_k (W_{n+1} - W_n)(y)| ≤ (3/4)ⁿ C(⌊(n+k-1)/2⌋, k-1)`. -/
theorem lev_D_le_parity {n k M : ℕ} (hk : 1 ≤ k) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M k (D n) y| ≤ (3 / 4) ^ n * ((((n + k - 1) / 2).choose (k - 1) : ℕ) : ℚ) := by
  have hp : Periodic (D n) (3 ^ M) := periodic_mono (D_periodic n) hM
  rw [← lev_depth hp (Nat.le_succ M)]
  exact lev_D_parity_aux (M + 1) n (by omega) k hk y

/-- B-language: `|Δ_k B_n (y)| ≤ 4 C(⌊(n+k-1)/2⌋, k-1)` (`B_n = 3 #₂ - N_n`). -/
theorem lev_B_le_parity {n k M : ℕ} (hk : 1 ≤ k) (hM : n + 1 ≤ M) (y : ℕ) :
    |lev M k (fun x => (B n x : ℚ)) y| ≤ 4 * ((((n + k - 1) / 2).choose (k - 1) : ℕ) : ℚ) := by
  rw [B_eq_D, lev_const_mul, abs_mul, abs_of_pos (by positivity)]
  have h := lev_D_le_parity (n := n) hk hM y
  have e : (4 / 3 : ℚ) ^ n * (3 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  set c := ((((n + k - 1) / 2).choose (k - 1) : ℕ) : ℚ)
  calc 4 * (4 / 3) ^ n * |lev M k (D n) y|
      ≤ 4 * (4 / 3) ^ n * ((3 / 4) ^ n * c) := by gcongr
    _ = 4 * c := by linear_combination 4 * c * e

/-- Comparison: the parity bound is never worse than lean-72's up to the factor 2:
`C(⌊(n+k-1)/2⌋, k-1) ≤ C(n, k-1)` whenever `k ≤ n + 1`. -/
theorem parity_le_binom {n k : ℕ} (hk : k ≤ n + 1) :
    ((n + k - 1) / 2).choose (k - 1) ≤ n.choose (k - 1) :=
  Nat.choose_le_choose _ (by omega)

end ParityLevelBound
end CollatzConjecture

#print axioms CollatzConjecture.ParityLevelBound.lev_D_le_parity
#print axioms CollatzConjecture.ParityLevelBound.lev_B_le_parity
