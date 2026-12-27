import Mathlib
import Collatz.Community.Ledger.CycleValuationLayers

/-!
# Exact layer decomposition of the halving total

For `3x+1 = 2^e y` with `y` odd and `e ≤ L`: `{k ∈ [1, L] : 2^k ∣ 3x+1} = [1, e]`.
Hence for a finite set `A` with all counts `≤ L`:
`S = Σ_{x∈A} e x = Σ_{k=1}^{L} N_k`, `N_k = #{x ∈ A : 2^k ∣ 3x+1}`.
-/

namespace CollatzConjecture.CycleValuationExact

open Finset

theorem layers_eq {x y e L : ℕ} (hy : y % 2 = 1) (h : 3 * x + 1 = 2 ^ e * y) (hL : e ≤ L) :
    ((Icc 1 L).filter (fun k => 2 ^ k ∣ 3 * x + 1)) = Icc 1 e := by
  ext k
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hd⟩
    exact ⟨h1, CycleValuationLayers.le_of_dvd hy (h ▸ hd)⟩
  · rintro ⟨h1, hk⟩
    refine ⟨⟨h1, hk.trans hL⟩, ?_⟩
    rw [h]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hk) _

theorem sum_layers_eq {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (hodd : ∀ x ∈ A, x % 2 = 1) {L : ℕ}
    (hL : ∀ x ∈ A, e x ≤ L) :
    ∑ k ∈ Icc 1 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card = ∑ x ∈ A, e x := by
  have : ∑ k ∈ Icc 1 L, (A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card =
      ∑ x ∈ A, ((Icc 1 L).filter (fun k => 2 ^ k ∣ 3 * x + 1)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [this]
  apply sum_congr rfl
  intro x hx
  rw [layers_eq (hodd _ (hA x hx)) (he x hx) (hL x hx)]
  simp

end CollatzConjecture.CycleValuationExact
