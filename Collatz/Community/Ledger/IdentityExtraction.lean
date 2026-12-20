import Mathlib.Tactic

namespace CollatzConjecture.IdentityExtraction

/-- Finite-menu extraction: if finitely many menu items cover every
    tail index `z ≥ Z`, some single item covers arbitrarily large
    indices. -/
theorem exists_unbounded_of_finite_cover {n : ℕ}
    (P : Fin n → ℕ → Prop) (Z : ℕ)
    (hcover : ∀ z, Z ≤ z → ∃ i, P i z) :
    ∃ i, ∀ N, ∃ z, N ≤ z ∧ P i z := by
  by_contra h
  push_neg at h
  choose B hB using h
  set M := Z + ∑ i, B i with hM
  obtain ⟨i, hi⟩ := hcover M (by omega)
  have hle : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (B j)) (Finset.mem_univ i)
  exact hB i M (by omega) hi

/-- Identity-tuple interface: the extracted unbounded menu item yields
    the identity tuple conclusions, under the explicit cylinder/wallet
    interface hypothesis `hident`. Conclusions: `b ≥ 0`, `delta = 0`,
    `D = 0`, `Q = x`, `s_r ≤ e`, `Delta_r ≥ E`. The identification of
    the menu item with cylinder/wallet data is NOT proved here. -/
theorem identity_of_covering {n : ℕ}
    (P : Fin n → ℕ → Prop) (Z : ℕ)
    (hcover : ∀ z, Z ≤ z → ∃ i, P i z)
    (b delta D Q x s_r e Delta_r E : ℤ)
    (hident : (∃ i, ∀ N, ∃ z, N ≤ z ∧ P i z) →
      0 ≤ b ∧ delta = 0 ∧ D = 0 ∧ Q = x ∧ s_r ≤ e ∧ E ≤ Delta_r) :
    0 ≤ b ∧ delta = 0 ∧ D = 0 ∧ Q = x ∧ s_r ≤ e ∧ E ≤ Delta_r :=
  hident (exists_unbounded_of_finite_cover P Z hcover)

/-- Budget arithmetic from the covering bound `J + K + L`: if the tail
    starts at `J + K + L` and each of `J, K, L` is nonnegative, every
    covered index is at least each summand. -/
theorem summand_le_of_cover {J K L z : ℕ} (hz : J + K + L ≤ z) :
    J ≤ z ∧ K ≤ z ∧ L ≤ z := by omega

end CollatzConjecture.IdentityExtraction
