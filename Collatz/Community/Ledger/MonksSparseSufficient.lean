import Collatz.Community.Ledger.MonksSufficiency
import Collatz.Community.Ledger.SparseGateDensityZero

/-! Monks, Thm 2.1 and Cor 2.2 (arXiv 1204.3904): for any nonconstant arithmetic
progression A + B k and any exponent function f, the set {2^(f k) (A + B k)} is
sufficient for the Collatz conjecture, and for f k = k it has density zero. -/

namespace CollatzConjecture.MonksSparseSufficient
open Function Finset Monks

theorem collatz_iff_two_pow_progression (A B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) :
    (∀ n : ℕ, 0 < n → ∃ i : ℕ, collatzStep^[i] n = 1) ↔
    (∀ k : ℕ, 0 < A + B * k → ∃ j : ℕ, collatzStep^[j] (2 ^ f k * (A + B * k)) = 1) := by
  constructor
  · intro h k hk
    exact h _ (Nat.mul_pos (by positivity) hk)
  · intro h
    apply collatz_of_progression A B hB
    intro k hk
    obtain ⟨j0, hj0⟩ := two_power_precedes (A + B * k) (f k)
    have hmeet : collatzStep^[0] (A + B * k) = collatzStep^[j0] (2 ^ f k * (A + B * k)) := by
      rw [hj0]; rfl
    exact reaches_one_of_meeting hmeet (h k hk)

theorem sq_le_four_pow (t : ℕ) : (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> norm_num
    · have e : (2:ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
      rw [e]
      nlinarith [ih, Nat.mul_le_mul h h]

open Classical in
theorem two_pow_progression_zeroDensity (A B : ℕ) :
    SparseGateDensityZero.ZeroDensity
      (fun y => ∃ k, y = 2 ^ k * (A + B * k) ∧ 0 < A + B * k) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨N + 1, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by omega
  have hsub : (range X).filter (fun y => ∃ k, y = 2 ^ k * (A + B * k) ∧ 0 < A + B * k) ⊆
      (range (Nat.log 2 X + 1)).image (fun k => 2 ^ k * (A + B * k)) := by
    intro y hy
    simp only [mem_filter, mem_range] at hy
    obtain ⟨hyX, k, rfl, hk⟩ := hy
    simp only [mem_image, mem_range]
    refine ⟨k, ?_, rfl⟩
    have h1 : 2 ^ k ≤ 2 ^ k * (A + B * k) := Nat.le_mul_of_pos_right _ hk
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (h1.trans hyX.le)
    omega
  have hc : ((range X).filter (fun y => ∃ k, y = 2 ^ k * (A + B * k) ∧ 0 < A + B * k)).card
      ≤ Nat.log 2 X + 1 :=
    (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hsq : (Nat.log 2 X + 1) ^ 2 ≤ 4 * X :=
    (sq_le_four_pow _).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hX0))
  have hcR : (((range X).filter
      (fun y => ∃ k, y = 2 ^ k * (A + B * k) ∧ 0 < A + B * k)).card : ℝ)
      ≤ (Nat.log 2 X + 1 : ℕ) := by exact_mod_cast hc
  have hsqR : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by exact_mod_cast hsq
  have hXpos : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (by omega : N ≤ X)
  have h4 : 4 < ε ^ 2 * X := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp (hN.trans_le hNX)
    linarith
  set s : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hle : s ≤ ε * X := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ε * X := by positivity
    have hsq2 : (ε * X) ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < s + ε * X)]
    nlinarith [mul_lt_mul_of_pos_left h4 hXpos]
  have hfin := hcR.trans hle
  convert hfin

end CollatzConjecture.MonksSparseSufficient
