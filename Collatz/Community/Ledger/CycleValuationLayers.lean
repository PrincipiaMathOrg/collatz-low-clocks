import Mathlib
import Collatz.Community.Ledger.CycleSlopeBelowTwo

/-!
# Valuation layers of a cycle

For `3x+1 = 2^e y` with `y` odd: `2^k ∣ 3x+1 → k ≤ e`, so
`#{k ∈ [1, L] : 2^k ∣ 3x+1} ≤ e`. Summing over a cycle `A` (`N_k = #{x ∈ A : 2^k ∣ 3x+1}`):
`Σ_{k=1}^{L} N_k ≤ S`. Since `N_1 = K` for odd states and `S < 2K` for a nontrivial cycle,
`Σ_{k=2}^{L} N_k < K` for every `L` (e.g. `N_2 + N_3 < K`, refining
`CycleResidueBalance`).
-/

namespace CollatzConjecture.CycleValuationLayers

open Finset

theorem le_of_dvd {k e y : ℕ} (hy : y % 2 = 1) (h : 2 ^ k ∣ 2 ^ e * y) : k ≤ e := by
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ (e + 1) ∣ 2 ^ e * y :=
    (Nat.pow_dvd_pow 2 (by omega : e + 1 ≤ k)).trans h
  rw [pow_succ] at h1
  have h2 : 2 ∣ y := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  omega

theorem layers_le {x y e : ℕ} (hy : y % 2 = 1) (h : 3 * x + 1 = 2 ^ e * y) (L : ℕ) :
    ((Icc 1 L).filter (fun k => 2 ^ k ∣ 3 * x + 1)).card ≤ e := by
  calc ((Icc 1 L).filter (fun k => 2 ^ k ∣ 3 * x + 1)).card ≤ (Icc 1 e).card := by
        apply card_le_card
        intro k hk
        rw [mem_filter, mem_Icc] at hk
        rw [mem_Icc]
        exact ⟨hk.1.1, le_of_dvd hy (h ▸ hk.2)⟩
    _ = e := by simp

theorem sum_layers_le {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (hodd : ∀ x ∈ A, x % 2 = 1) (L : ℕ) :
    ∑ k ∈ Icc 1 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card ≤ ∑ x ∈ A, e x := by
  have : ∑ k ∈ Icc 1 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card =
      ∑ x ∈ A, ((Icc 1 L).filter (fun k => 2 ^ k ∣ 3 * x + 1)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [this]
  exact sum_le_sum (fun x hx => layers_le (hodd _ (hA x hx)) (he x hx) L)

theorem upper_layers_lt {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hbig : ∃ x ∈ A, 1 < x) (L : ℕ) :
    ∑ k ∈ Icc 2 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card < A.card := by
  have hS := CycleSlopeBelowTwo.slope_lt_two hA injA he
    (fun x hx => by have := hodd x hx; omega) hbig
  have h1 := sum_layers_le hA he hodd (max L 1)
  have hN1 : (A.filter (fun x => 2 ^ 1 ∣ 3 * x + 1)).card = A.card := by
    congr 1
    apply filter_true_of_mem
    intro x hx
    have := hodd x hx
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hsplit : ∑ k ∈ Icc 1 (max L 1), (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card =
      (A.filter (fun x => 2 ^ 1 ∣ 3 * x + 1)).card +
      ∑ k ∈ Icc 2 (max L 1), (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card := by
    have : Icc 1 (max L 1) = insert 1 (Icc 2 (max L 1)) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [this, sum_insert (by simp)]
  have hsub : ∑ k ∈ Icc 2 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card ≤
      ∑ k ∈ Icc 2 (max L 1), (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card :=
    sum_le_sum_of_subset (fun k hk => by
      simp only [mem_Icc] at hk ⊢; omega)
  omega

end CollatzConjecture.CycleValuationLayers
