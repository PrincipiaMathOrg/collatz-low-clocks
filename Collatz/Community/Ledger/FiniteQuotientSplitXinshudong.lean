import Mathlib

namespace CollatzConjecture.Community.FiniteQuotientSplit

/-- The carry at a `5a+4` prefix has one of five values. -/
theorem prefix_carry (M a b : ℕ) (hM : 0 < M) (ha : a < M) (hb : b < M)
    (hmod : (5 * a + 4) % M = b) :
    ∃ q : ℕ, q ≤ 4 ∧ 5 * a + 4 = b + M * q := by
  let q := (5 * a + 4) / M
  have hlt : 5 * a + 4 < 5 * M := by omega
  have hq : q < 5 := (Nat.div_lt_iff_lt_mul hM).2 hlt
  refine ⟨q, by omega, ?_⟩
  have h := Nat.mod_add_div (5 * a + 4) M
  dsimp [q]
  omega

/-- Reduction modulo a product separates a low digit and a high digit. -/
theorem split_mod (M L b y : ℕ) (hM : 0 < M) (hL : 0 < L) (hb : b < M) :
    (b + M * y) % (M * L) = b + M * (y % L) := by
  have hd := Nat.mod_add_div y L
  have heq : b + M * y = (b + M * (y % L)) + (M * L) * (y / L) := by
    nlinarith [hd]
  have hlt : b + M * (y % L) < M * L := by
    have hy0 := Nat.mod_lt y hL
    have hy : y % L + 1 ≤ L := by omega
    nlinarith
  rw [heq]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

/-- The full modulus relation is exactly the quotient relation once the prefix carry is fixed. -/
theorem extension_mod_iff (M L a₀ b₀ x y q : ℕ)
    (hM : 0 < M) (hL : 0 < L) (ha : a₀ < M) (hb : b₀ < M)
    (hc : 5 * a₀ + 4 = b₀ + M * q) :
    (b₀ + M * y) % (M * L) = (5 * (a₀ + M * x) + 4) % (M * L) ↔
      y % L = (5 * x + q) % L := by
  have hr : 5 * (a₀ + M * x) + 4 = b₀ + M * (5 * x + q) := by
    nlinarith [hc]
  rw [hr, split_mod M L b₀ y hM hL hb,
    split_mod M L b₀ (5 * x + q) hM hL hb]
  constructor
  · intro h
    have hm : M * (y % L) = M * ((5 * x + q) % L) := by omega
    exact (mul_left_cancel₀ (Nat.ne_of_gt hM) hm)
  · intro h
    rw [h]

/-- A legal prefix pair has exactly one of five carries, and its full congruence
    is the corresponding high-digit congruence. -/
theorem finite_quotient_decomposition (M L a₀ b₀ x y : ℕ)
    (hM : 0 < M) (hL : 0 < L) (ha : a₀ < M) (hb : b₀ < M)
    (hprefix : (5 * a₀ + 4) % M = b₀) :
    ∃ q : ℕ, q ≤ 4 ∧ 5 * a₀ + 4 = b₀ + M * q ∧
      ((b₀ + M * y) % (M * L) = (5 * (a₀ + M * x) + 4) % (M * L) ↔
        y % L = (5 * x + q) % L) := by
  obtain ⟨q, hq, hc⟩ := prefix_carry M a₀ b₀ hM ha hb hprefix
  exact ⟨q, hq, hc, extension_mod_iff M L a₀ b₀ x y q hM hL ha hb hc⟩

end CollatzConjecture.Community.FiniteQuotientSplit
