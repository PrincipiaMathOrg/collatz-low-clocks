import Mathlib

/-!
# Two-level cycles: one weak sign of `E` forces `E ≥ 0` and `D` monotone (part 29, §2)

Rank vector `Y : ℕ → ℤ` with the doubled wrap `Y (j + K) = 2 Y j` (`(AV)_{j+K} = 2 V_j` in
n-87a4d9ef0f) and `Y 0 > 0`. Put `D j = Y (j+1) - Y j` and `E j = D (j+1) - D j`. Then
`∑_{j<K} D j = Y 0` and `∑_{j<K} E j = D 0` (`sum_D`, `sum_E`). If `E` has one weak sign on a lap,
that sign is `≥ 0` (`E_nonneg`), and then `D 0 ≤ D j ≤ 2 D 0` for `j ≤ K` with `D 0 > 0`
(`D_bounds`): the convexity step of part 29 (checked in n-6e854c492b).
-/

namespace CollatzConjecture.TwoLevelConvex

open Finset

variable {K : ℕ} {Y : ℕ → ℤ}

def D (Y : ℕ → ℤ) (j : ℕ) : ℤ := Y (j + 1) - Y j

def E (Y : ℕ → ℤ) (j : ℕ) : ℤ := D Y (j + 1) - D Y j

theorem sum_D (hw : ∀ j, Y (j + K) = 2 * Y j) : ∑ j ∈ range K, D Y j = Y 0 := by
  have := Finset.sum_range_sub Y K
  have h0 := hw 0
  rw [zero_add] at h0
  simp only [D]
  rw [this, h0]; ring

theorem D_wrap (hw : ∀ j, Y (j + K) = 2 * Y j) : D Y K = 2 * D Y 0 := by
  have h0 := hw 0; have h1 := hw 1
  rw [zero_add] at h0
  simp only [D, zero_add]
  rw [show K + 1 = 1 + K by ring, h1, h0]; ring

theorem sum_E (hw : ∀ j, Y (j + K) = 2 * Y j) : ∑ j ∈ range K, E Y j = D Y 0 := by
  have := Finset.sum_range_sub (D Y) K
  simp only [E]
  rw [this, D_wrap hw]; ring

theorem D_le_of_E_nonpos (hE : ∀ j < K, E Y j ≤ 0) : ∀ j ≤ K, D Y j ≤ D Y 0
  | 0, _ => le_rfl
  | j + 1, hj => by
    have := D_le_of_E_nonpos hE j (by omega)
    have h := hE j (by omega)
    simp only [E] at h
    linarith

theorem E_nonneg (hK : 0 < K) (hw : ∀ j, Y (j + K) = 2 * Y j) (hY : 0 < Y 0)
    (hs : (∀ j < K, 0 ≤ E Y j) ∨ (∀ j < K, E Y j ≤ 0)) : ∀ j < K, 0 ≤ E Y j := by
  rcases hs with h | h
  · exact h
  · exfalso
    have hD0 : D Y 0 ≤ 0 := by
      rw [← sum_E hw]; exact Finset.sum_nonpos (fun j hj => h j (mem_range.mp hj))
    have hsum : ∑ j ∈ range K, D Y j ≤ (K : ℤ) * D Y 0 := by
      have := Finset.sum_le_card_nsmul (range K) (D Y) (D Y 0)
        (fun j hj => D_le_of_E_nonpos h j (le_of_lt (mem_range.mp hj)))
      simpa [nsmul_eq_mul] using this
    rw [sum_D hw] at hsum
    have : (K : ℤ) * D Y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD0
    linarith

theorem D_mono (hE : ∀ j < K, 0 ≤ E Y j) : ∀ i j, i ≤ j → j ≤ K → D Y i ≤ D Y j := by
  intro i j hij hjK
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have h1 := ih (by omega) (by omega)
      have h2 := hE j (by omega)
      simp only [E] at h2
      linarith
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem D_bounds (hK : 0 < K) (hw : ∀ j, Y (j + K) = 2 * Y j) (hY : 0 < Y 0)
    (hs : (∀ j < K, 0 ≤ E Y j) ∨ (∀ j < K, E Y j ≤ 0)) :
    0 < D Y 0 ∧ ∀ j ≤ K, D Y 0 ≤ D Y j ∧ D Y j ≤ 2 * D Y 0 := by
  have hE := E_nonneg hK hw hY hs
  have hD0 : 0 ≤ D Y 0 := by
    rw [← sum_E hw]; exact Finset.sum_nonneg (fun j hj => hE j (mem_range.mp hj))
  refine ⟨?_, fun j hj => ⟨D_mono hE 0 j (by omega) hj, ?_⟩⟩
  · rcases hD0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hle : ∀ j ∈ range K, D Y j ≤ D Y 0 := by
        intro j hj
        have := D_mono hE j K (le_of_lt (mem_range.mp hj)) le_rfl
        rw [D_wrap hw, ← h] at this
        rw [← h]; linarith
      have := Finset.sum_le_card_nsmul (range K) (D Y) (D Y 0) hle
      rw [sum_D hw, ← h] at this
      simp at this
      linarith
  · have := D_mono hE j K hj le_rfl
    rwa [D_wrap hw] at this

end CollatzConjecture.TwoLevelConvex
