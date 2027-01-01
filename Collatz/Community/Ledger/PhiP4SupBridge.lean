import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples
import Collatz.Community.Ledger.PhiP4PairBridge
import Collatz.Community.Ledger.PhiP4AbsBridge

/-! Uniform-sup dispatch for the Phi P4 pair expansions (part
lean-e20611497402, source note n-a2ae299392).

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the sample-class derivation, and the
bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20, a_0 <= 21/50 are NOT
proved here. What is proved: two-level (distinct level-(k+1) and
level-k sup bounds) forms of every PhiP4AbsBridge pair expansion,
the all-coprime-residue dispatch |Phi (k+1) beta| <= (21/16) M from a
uniform bound M at levels k and k+1 (21/16 is the largest exact
coefficient sum, residues 2 and 8; no contraction is claimed), the
contracting sub-dispatch for residues 5 and 7 (<= (27/32) M), and
the plain-iteration sup bound <= (3/4)^n M. Residues 0, 3, 6 mod 9
are NOT covered: PhiRecursion has no field for them. -/

namespace PhiP4SupBridge

open PhiP4Reduction

/-- Two-level form, residues 1 and 4: coefficients 9/16, 9/16. -/
theorem beta14_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M N : ℝ} (hβ : β % 9 = 1 ∨ β % 9 = 4) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (4 * β)| ≤ M)
    (hcarry : |Phi k ((4 * β - 1) / 3)| ≤ N) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * M + (9 / 16 : ℝ) * N := by
  have habs : |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| := by
    rcases hβ with h1 | h4
    · exact PhiP4AbsBridge.beta1_pair_abs_le h1 h
    · exact PhiP4AbsBridge.beta4_pair_abs_le h4 h
  linarith [habs, hmul, hcarry]

/-- Two-level form, residues 2 and 8: coefficients 9/16, 3/4. -/
theorem beta28_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M N : ℝ} (hβ : β % 9 = 2 ∨ β % 9 = 8) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (4 * β)| ≤ M)
    (hcarry : |Phi k ((2 * β - 1) / 3)| ≤ N) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * M + (3 / 4 : ℝ) * N := by
  have habs : |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (3 / 4 : ℝ) * |Phi k ((2 * β - 1) / 3)| := by
    rcases hβ with h2 | h8
    · exact PhiP4AbsBridge.beta2_pair_abs_le h2 h
    · exact PhiP4AbsBridge.beta8_pair_abs_le h8 h
  linarith [habs, hmul, hcarry]

/-- Two-level form, residue 5: coefficients 27/64, 27/64. -/
theorem beta5_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M N : ℝ} (hβ : β % 9 = 5) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (8 * β)| ≤ M)
    (hcarry : |Phi k ((8 * β - 1) / 3)| ≤ N) :
    |Phi (k + 1) β| ≤ (27 / 64 : ℝ) * M + (27 / 64 : ℝ) * N := by
  have habs : |Phi (k + 1) β| ≤ (27 / 64 : ℝ) * |Phi (k + 1) (8 * β)|
      + (27 / 64 : ℝ) * |Phi k ((8 * β - 1) / 3)| :=
    PhiP4AbsBridge.beta5_pair_abs_le hβ h
  linarith [habs, hmul, hcarry]

/-- Two-level form, residue 7: coefficients 81/256, 81/256. -/
theorem beta7_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M N : ℝ} (hβ : β % 9 = 7) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (16 * β)| ≤ M)
    (hcarry : |Phi k ((16 * β - 1) / 3)| ≤ N) :
    |Phi (k + 1) β| ≤ (81 / 256 : ℝ) * M + (81 / 256 : ℝ) * N := by
  have habs : |Phi (k + 1) β| ≤ (81 / 256 : ℝ) * |Phi (k + 1) (16 * β)|
      + (81 / 256 : ℝ) * |Phi k ((16 * β - 1) / 3)| :=
    PhiP4AbsBridge.beta7_pair_abs_le hβ h
  linarith [habs, hmul, hcarry]

/-- All-coprime-residue dispatch: a uniform bound M at levels k and
k+1 gives |Phi (k+1) beta| <= (21/16) M for every residue coprime
to 9. The constant is the largest exact coefficient sum (residues
2, 8); no contraction is claimed. -/
theorem coprime_residue_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β : ℤ} {M : ℝ}
    (hβ : β % 9 = 1 ∨ β % 9 = 2 ∨ β % 9 = 4 ∨ β % 9 = 5
      ∨ β % 9 = 7 ∨ β % 9 = 8)
    (h : PhiRecursion Phi)
    (hM : ∀ (j : ℕ) (γ : ℤ), j = k ∨ j = k + 1 → |Phi j γ| ≤ M) :
    |Phi (k + 1) β| ≤ (21 / 16 : ℝ) * M := by
  have hM0 : (0 : ℝ) ≤ M :=
    le_trans (abs_nonneg _) (hM k β (Or.inl rfl))
  rcases hβ with h1 | h2 | h4 | h5 | h7 | h8
  · have := PhiP4AbsBridge.beta14_abs_le_of_sup (Or.inl h1) h
      (hM (k + 1) (4 * β) (Or.inr rfl))
      (hM k ((4 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]
  · have := PhiP4AbsBridge.beta28_abs_le_of_sup (Or.inl h2) h
      (hM (k + 1) (4 * β) (Or.inr rfl))
      (hM k ((2 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]
  · have := PhiP4AbsBridge.beta14_abs_le_of_sup (Or.inr h4) h
      (hM (k + 1) (4 * β) (Or.inr rfl))
      (hM k ((4 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]
  · have := PhiP4AbsBridge.beta5_abs_le_of_sup h5 h
      (hM (k + 1) (8 * β) (Or.inr rfl))
      (hM k ((8 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]
  · have := PhiP4AbsBridge.beta7_abs_le_of_sup h7 h
      (hM (k + 1) (16 * β) (Or.inr rfl))
      (hM k ((16 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]
  · have := PhiP4AbsBridge.beta28_abs_le_of_sup (Or.inr h8) h
      (hM (k + 1) (4 * β) (Or.inr rfl))
      (hM k ((2 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]

/-- Contracting sub-dispatch, residues 5 and 7: <= (27/32) M. -/
theorem beta57_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M : ℝ} (hβ : β % 9 = 5 ∨ β % 9 = 7) (h : PhiRecursion Phi)
    (hM : ∀ (j : ℕ) (γ : ℤ), j = k ∨ j = k + 1 → |Phi j γ| ≤ M) :
    |Phi (k + 1) β| ≤ (27 / 32 : ℝ) * M := by
  have hM0 : (0 : ℝ) ≤ M :=
    le_trans (abs_nonneg _) (hM k β (Or.inl rfl))
  rcases hβ with h5 | h7
  · exact PhiP4AbsBridge.beta5_abs_le_of_sup h5 h
      (hM (k + 1) (8 * β) (Or.inr rfl))
      (hM k ((8 * β - 1) / 3) (Or.inl rfl))
  · have := PhiP4AbsBridge.beta7_abs_le_of_sup h7 h
      (hM (k + 1) (16 * β) (Or.inr rfl))
      (hM k ((16 * β - 1) / 3) (Or.inl rfl))
    linarith [this, hM0]

/-- Plain-iteration sup bound: n plain steps contract a uniform
bound M to (3/4)^n M. -/
theorem plain_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {M : ℝ}
    (h : PhiRecursion Phi) (n : ℕ) (β : ℤ)
    (hres : ∀ i : ℕ, i < n → (2 ^ i * β) % 9 = 1
      ∨ (2 ^ i * β) % 9 = 4 ∨ (2 ^ i * β) % 9 = 5
      ∨ (2 ^ i * β) % 9 = 7)
    (hM : |Phi k (2 ^ n * β)| ≤ M) :
    |Phi k β| ≤ (3 / 4 : ℝ) ^ n * M := by
  rw [PhiP4AbsBridge.plain_abs_iter h n β hres]
  have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
  exact mul_le_mul_of_nonneg_left hM hpow

end PhiP4SupBridge
