import Collatz.Community.Ledger.SurvivorModFour

/-!
# Merging slopes are `2^u 3^m`; the `β`-average of `J_H(ρ, β)` is exact (n-a131af94fe)

* `merge_slope`: if two affine word maps `(3^o a + c)/2^s` and `(3^{o'}(ρ a + β) + c')/2^{s'}`
  agree at two distinct points `a₁ ≠ a₂`, then `ρ 3^{o'} 2^s = 3^o 2^{s'}`;
  `merge_slope_zpow`: `ρ = 3^(o - o') 2^(s' - s)`.
* `card_shift`: for `A ⊆ range M`, `#{β < M : (c + β) % M ∈ A} = |A|`.
* `sum_J_general`: `Σ_{β < M} #{a ∈ A : (ρ a + β) % M ∈ A} = |A|^2` (any `ρ`).
* `sum_J`: with `J_H(ρ, β) = #{a ∈ A_H : (ρ a + β) mod 2^H ∈ A_H}`,
  `Σ_{β < 2^H} J_H(ρ, β) = W_H^2`.
-/

namespace CollatzConjecture.SlopeMergeAverage

open Finset

theorem merge_slope (o o' s s' : ℕ) (ρ β c c' a₁ a₂ : ℚ) (hne : a₁ ≠ a₂)
    (h : ∀ a ∈ ({a₁, a₂} : Finset ℚ),
      (3 ^ o * a + c) / 2 ^ s = (3 ^ o' * (ρ * a + β) + c') / 2 ^ s') :
    ρ * 3 ^ o' * 2 ^ s = 3 ^ o * 2 ^ s' := by
  have e1 := h a₁ (by simp)
  have e2 := h a₂ (by simp)
  rw [div_eq_div_iff (by positivity) (by positivity)] at e1 e2
  have key : (3 ^ o * 2 ^ s' - ρ * 3 ^ o' * 2 ^ s) * (a₁ - a₂) = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.mp key with k | k
  · linarith
  · exact absurd (sub_eq_zero.mp k) hne

theorem merge_slope_zpow (o o' s s' : ℕ) (ρ β c c' a₁ a₂ : ℚ) (hne : a₁ ≠ a₂)
    (h : ∀ a ∈ ({a₁, a₂} : Finset ℚ),
      (3 ^ o * a + c) / 2 ^ s = (3 ^ o' * (ρ * a + β) + c') / 2 ^ s') :
    ρ = (3:ℚ) ^ ((o:ℤ) - o') * (2:ℚ) ^ ((s':ℤ) - s) := by
  have key := merge_slope o o' s s' ρ β c c' a₁ a₂ hne h
  rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, div_mul_div_comm, eq_div_iff (by positivity)]
  linear_combination key

theorem card_shift (A : Finset ℕ) (M c : ℕ) (hA : A ⊆ range M) :
    ((range M).filter (fun β => (c + β) % M ∈ A)).card = A.card := by
  refine Finset.card_bij (fun β _ => (c + β) % M) ?_ ?_ ?_
  · intro β hβ
    exact (Finset.mem_filter.mp hβ).2
  · intro β₁ h₁ β₂ h₂ h
    have l₁ := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have l₂ := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have e : β₁ % M = β₂ % M := Nat.ModEq.add_left_cancel' c h
    rwa [Nat.mod_eq_of_lt l₁, Nat.mod_eq_of_lt l₂] at e
  · intro x hx
    have hxM := Finset.mem_range.mp (hA hx)
    have hM : 0 < M := by omega
    have key : (c + (x + (M - c % M)) % M) % M = x := by
      first
        | rw [Nat.add_mod_mod]
        | rw [Nat.add_mod c, Nat.mod_mod, ← Nat.add_mod]
      have this : c + (x + (M - c % M)) = x + M * (c / M + 1) := by
        have hdm := Nat.div_add_mod c M
        have hlt := Nat.mod_lt c hM
        rw [Nat.mul_add, Nat.mul_one]
        generalize c % M = r at hdm hlt ⊢
        generalize c / M = q at hdm ⊢
        generalize M * q = p at hdm ⊢
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxM]
    refine ⟨(x + (M - c % M)) % M,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩, key⟩
    show (c + (x + (M - c % M)) % M) % M ∈ A
    rw [key]
    exact hx

theorem sum_J_general (A : Finset ℕ) (M ρ : ℕ) (hA : A ⊆ range M) :
    ∑ β ∈ range M, (A.filter (fun a => (ρ * a + β) % M ∈ A)).card = A.card ^ 2 := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hc : ∀ a ∈ A, (∑ β ∈ range M, if (ρ * a + β) % M ∈ A then 1 else 0) = A.card := by
    intro a _
    rw [← Finset.card_filter]
    exact card_shift A M (ρ * a) hA
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, sq]

/-- `J_H(ρ, β) = #{a ∈ A_H : (ρ a + β) mod 2^H ∈ A_H}`. -/
def Jρ (H ρ β : ℕ) : ℕ :=
  ((SurvivorModFour.A H).filter (fun a => (ρ * a + β) % 2 ^ H ∈ SurvivorModFour.A H)).card

theorem sum_J (H ρ : ℕ) :
    ∑ β ∈ range (2 ^ H), Jρ H ρ β = SurvivorModFour.W H ^ 2 :=
  sum_J_general _ _ ρ (Finset.filter_subset _ _)

end CollatzConjecture.SlopeMergeAverage
