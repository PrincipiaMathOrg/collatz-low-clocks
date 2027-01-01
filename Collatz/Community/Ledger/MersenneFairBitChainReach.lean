import Collatz.Community.Ledger.MersenneFairBitChain

/-!
# Global accessibility of the fair-bit affine chain (n-c1d3deb826)

`reach_all`: from every state `(d, z)` of `MersenneFairBitChain.step` some finite bit string
leads to equality `(0,0)`. This is the "no finite trap avoids equality" paragraph of the note.
-/

namespace CollatzConjecture
namespace MersenneFairBitChain

/-- The `d = 0` phase. -/
theorem reach_d_zero : ∀ n : ℕ, ∀ z : ℤ, -(n : ℤ) < z → z < n → Reach (0, z) := by
  intro n
  induction n with
  | zero => intro z h1 h2; omega
  | succ n ih =>
    intro z h1 h2
    have hrec : ∀ v : ℤ, -(n : ℤ) < v → v < n → Reach (0, |v|) := by
      intro v hv1 hv2
      rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ih _ (by omega) (by omega)
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
    · subst hk
      by_cases hk0 : k = 0
      · subst hk0; simpa using reach_zero
      · apply reach_of_step false
        have h0 : (2 * k) % 2 = 0 := by omega
        have hq : (2 * k) / 2 = k := by omega
        simp only [step, h0, ite_true, hq, norm_zero]
        exact hrec k (by omega) (by omega)
    · subst hk
      have h1' : (2 * k + 1) % 2 ≠ 0 := by omega
      by_cases hk0 : k = 0
      · subst hk0; simpa using reach_one
      by_cases hkm : k = -1
      · subst hkm; simpa using reach_neg_one
      rcases Int.even_or_odd' (3 * k + 2) with ⟨m, hm | hm⟩
      · -- a = 3k+2 even: bit 1 to (1, -1-3k) (odd), then bit 1 to (0, |m|)
        apply reach_of_step true
        have hq : (1 - 3 * (2 * k + 1)) / 2 = -1 - 3 * k := by omega
        simp only [step, h1', ite_false, hq, zero_add]
        apply reach_of_step true
        have h2 : (-1 - 3 * k) % 2 ≠ 0 := by omega
        have hq2 : (-1 - 3 * k - 1) / 2 = -m := by omega
        simp only [step, h2, ite_false, pow_zero, zero_add, hq2, norm_zero]
        exact hrec _ (by omega) (by omega)
      · -- a = 3k+2 odd: bit 0 to (1, a), then bit 1 to (0, |m|)
        apply reach_of_step false
        have hq : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by omega
        simp only [step, h1', ite_false, hq, zero_add]
        apply reach_of_step true
        have h2 : (3 * k + 2) % 2 ≠ 0 := by omega
        have hq2 : (3 * k + 2 - 1) / 2 = m := by omega
        simp only [step, h2, ite_false, pow_zero, zero_add, hq2, norm_zero]
        exact hrec _ (by omega) (by omega)

/-- Global accessibility: every state has a finite bit string to equality `(0,0)`. -/
theorem reach_all : ∀ d : ℕ, ∀ z : ℤ, Reach (d, z) := by
  intro d
  induction d with
  | zero => intro z; rcases Int.natAbs_eq z with h | h <;>
      exact reach_d_zero (z.natAbs + 1) z (by omega) (by omega)
  | succ d ih =>
    have ihn : ∀ v : ℤ, Reach (norm d v) := fun v => by rw [norm_eq]; exact ih _
    have nz : ∀ n : ℕ, ∀ z : ℤ, -(n : ℤ) < z → z < n → z ≠ 0 → Reach (d + 1, z) := by
      intro n
      induction n with
      | zero => intro z h1 h2; omega
      | succ n ihz =>
        intro z h1 h2 hz
        by_cases he : z % 2 = 0
        · apply reach_of_step false
          simp only [step, he, ite_true, norm_succ]
          exact ihz _ (by omega) (by omega) (by omega)
        · apply reach_of_step true
          simp only [step, he, ite_false]
          exact ihn _
    intro z
    by_cases hz : z = 0
    · subst hz
      apply reach_of_step true
      obtain ⟨t, ht⟩ := odd_pow_three (d + 1)
      have h3 : (3 : ℤ) ≤ 3 ^ (d + 1) := by
        calc (3 : ℤ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (3 * 0 + 1 - 3 ^ (d + 1)) / 2 = -t := by rw [ht]; omega
      simp only [step, Int.zero_emod, ite_true, hq, norm_succ]
      have ht1 : 1 ≤ t := by omega
      rcases Int.natAbs_eq t with h | h <;>
        exact nz (t.natAbs + 1) (-t) (by omega) (by omega) (by omega)
    · rcases Int.natAbs_eq z with h | h <;>
        exact nz (z.natAbs + 1) z (by omega) (by omega) hz

end MersenneFairBitChain
end CollatzConjecture
