import Mathlib

/-!
# Suffix-gap grouping: monotonicity and the abstract countermodel (n-a48c892251)

`N = ∑_u (u+1) S(u)` and `U = ∑_{u even} S(u)`.
* `card_antitone`: if `x ↦ f x` injects each class `A (u+1)` into `A u` (the
  add-one-to-`g₃` map), then `u ↦ |A u|` is nonincreasing.
* `two_N_ge`: if `S = 1` on `[0, L]`, then `(L+2) U ≤ 2 N` over `[0, L]`.
* `ratio_unbounded`: for `S ≡ 1`, `M · U < N` on `[0, 2M]`, so `N/U` is unbounded.
  Monotonicity alone therefore gives no uniform bias bound; no bias ≥ 0.12 is claimed.
-/

namespace SuffixGroupingCountermodel

open Finset

theorem card_antitone {α : Type*} (A : ℕ → Finset α) (f : α → α)
    (hf : ∀ u, ∀ x ∈ A (u + 1), f x ∈ A u) (hinj : Function.Injective f) :
    Antitone fun u => (A u).card := by
  apply antitone_nat_of_succ_le
  intro u
  exact Finset.card_le_card_of_injOn f (by intro x hx; exact hf u x hx) hinj.injOn

/-- `N S K = ∑_{u<K} (u+1) S(u)`. -/
def N (S : ℕ → ℕ) (K : ℕ) : ℕ := ∑ u ∈ range K, (u + 1) * S u

/-- `U S K = ∑_{u<K, u even} S(u)`. -/
def U (S : ℕ → ℕ) (K : ℕ) : ℕ := ∑ u ∈ (range K).filter (fun u => u % 2 = 0), S u

theorem N_eq (L : ℕ) (S : ℕ → ℕ) (hS : ∀ u, u ≤ L → S u = 1) :
    2 * N S (L + 1) = (L + 2) * (L + 1) := by
  have h1 : N S (L + 1) = ∑ u ∈ range (L + 2), u := by
    unfold N
    rw [Finset.sum_range_succ' (fun u => u) (L + 1)]
    simp only [add_zero]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hS u (by have := Finset.mem_range.mp hu; omega), mul_one]
  rw [h1, mul_comm, Finset.sum_range_id_mul_two]
  rfl

theorem U_le (L : ℕ) (S : ℕ → ℕ) (hS : ∀ u, u ≤ L → S u = 1) : U S (L + 1) ≤ L + 1 := by
  unfold U
  calc ∑ u ∈ (range (L + 1)).filter (fun u => u % 2 = 0), S u
      = ∑ u ∈ (range (L + 1)).filter (fun u => u % 2 = 0), 1 := by
        apply Finset.sum_congr rfl
        intro u hu
        have := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        exact hS u (by omega)
    _ = ((range (L + 1)).filter (fun u => u % 2 = 0)).card := by simp
    _ ≤ (range (L + 1)).card := Finset.card_filter_le _ _
    _ = L + 1 := Finset.card_range _

theorem two_N_ge (L : ℕ) (S : ℕ → ℕ) (hS : ∀ u, u ≤ L → S u = 1) :
    (L + 2) * U S (L + 1) ≤ 2 * N S (L + 1) := by
  rw [N_eq L S hS]
  exact Nat.mul_le_mul_left _ (U_le L S hS)

theorem U_pos (K : ℕ) (hK : 0 < K) : 1 ≤ U (fun _ => 1) K := by
  unfold U
  have h0 : 0 ∈ (range K).filter (fun u => u % 2 = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, rfl⟩
  exact Finset.single_le_sum (f := fun _ => 1) (fun _ _ => Nat.zero_le _) h0

theorem ratio_unbounded (M : ℕ) :
    M * U (fun _ => 1) (2 * M + 1) < N (fun _ => 1) (2 * M + 1) := by
  have h := two_N_ge (2 * M) (fun _ => 1) (fun _ _ => rfl)
  have hU := U_pos (2 * M + 1) (by omega)
  nlinarith

end SuffixGroupingCountermodel
