import Mathlib

/-!
# Distinctness of the signed resonance numerators `A_ε`

For `t ≥ 0` and a sign vector `ε` with `ε j ∈ {-1, 0, 1}` for `j < t`, put
`A_ε = ∑_{j<t} ε_j 3^j 4^(t-1-j)`. Then `ε ↦ A_ε` is injective on `{-1,0,1}^t`
(item (1) of lean-113800ec664b).

Proof: `A_{t+1}(ε) = ε₀ 4^t + 3 A_t(ε ∘ succ)` and `4^t ≡ 1 (mod 3)`, so `A` determines
`ε₀` modulo `3`, hence exactly, and then `A_t` of the tail; induct.
-/

namespace CollatzConjecture.SignedResonanceNumerator


/-- `A t ε = ∑_{j<t} ε j · 3^j · 4^(t-1-j)`. -/
def A (t : ℕ) (ε : ℕ → ℤ) : ℤ := ∑ j ∈ Finset.range t, ε j * 3 ^ j * 4 ^ (t - 1 - j)

theorem A_succ (t : ℕ) (ε : ℕ → ℤ) :
    A (t + 1) ε = ε 0 * 4 ^ t + 3 * A t (fun j => ε (j + 1)) := by
  unfold A
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show t + 1 - 1 - (i + 1) = t - 1 - i by omega, pow_succ]
    ring

/-- `A_ε` determines `ε` on `{-1,0,1}^t`. -/
theorem A_injective : ∀ (t : ℕ) (ε ε' : ℕ → ℤ),
    (∀ j < t, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → (∀ j < t, ε' j = -1 ∨ ε' j = 0 ∨ ε' j = 1) →
    A t ε = A t ε' → ∀ j < t, ε j = ε' j := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ t ih =>
    intro ε ε' hε hε' h j hj
    rw [A_succ, A_succ] at h
    have hx : (4 : ℤ) ^ t % 3 = 1 := by
      have := (show (4 : ℤ) ≡ 1 [ZMOD 3] by decide).pow t
      rw [one_pow] at this
      exact this
    have h0 : ε 0 = ε' 0 ∧ A t (fun j => ε (j + 1)) = A t (fun j => ε' (j + 1)) := by
      rcases hε 0 (by omega) with a | a | a <;> rcases hε' 0 (by omega) with b | b | b <;>
        rw [a, b] at h ⊢ <;> omega
    rcases j with _ | j
    · exact h0.1
    · exact ih _ _ (fun i hi => hε (i + 1) (by omega)) (fun i hi => hε' (i + 1) (by omega))
        h0.2 j (by omega)

end CollatzConjecture.SignedResonanceNumerator
