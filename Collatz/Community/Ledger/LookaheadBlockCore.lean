import Mathlib

namespace LookaheadBlock

/-- Affine word map `m ↦ (3^A * m + c) / 2^S` over the rationals. -/
def wordMap (A S : ℕ) (c m : ℚ) : ℚ := (3 ^ A * m + c) / 2 ^ S

/-- Lifting: shifting the input by a multiple of `2^S` shifts the output
by `3^A` times the same multiple. Hence a word verified on a residue
class mod `2^S` lifts to every member of the class. -/
theorem wordMap_lift (A S : ℕ) (c r t : ℚ) :
    wordMap A S c (r + 2 ^ S * t) = wordMap A S c r + 3 ^ A * t := by
  unfold wordMap
  field_simp
  ring

/-- The lookahead range `8 ≤ S ≤ 25` with `4A + 1 ≤ S` forces `A ≤ 6`. -/
theorem A_le_six {A S : ℕ} (hS : S ≤ 25) (h : 4 * A + 1 ≤ S) : A ≤ 6 := by
  omega

/-- Contraction factor: `4A + 1 ≤ S` implies `3^A / 2^S ≤ 1 / 2`.
Indeed `3^A ≤ 4^A = 2^(2A)` and `2A ≤ S - 1`. -/
theorem contraction_le_half {A S : ℕ} (h : 4 * A + 1 ≤ S) :
    (3 : ℚ) ^ A / 2 ^ S ≤ 1 / 2 := by
  have h1 : (3 : ℚ) ^ A ≤ 2 ^ (S - 1) := by
    have e1 : (3 : ℚ) ^ A ≤ 4 ^ A :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) A
    have e2 : (4 : ℚ) ^ A = 2 ^ (2 * A) := by
      have : (4 : ℚ) ^ A = (2 ^ 2) ^ A := by norm_num
      rw [this, ← pow_mul]
    have e3 : (2 : ℚ) ^ (2 * A) ≤ 2 ^ (S - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [e1, e2.le, e3]
  have h2 : (0 : ℚ) < 2 ^ S := by positivity
  rw [div_le_iff₀ h2]
  have e4 : (2 : ℚ) ^ S = 2 * 2 ^ (S - 1) := by
    conv_lhs => rw [show S = (S - 1) + 1 by omega]
    rw [pow_succ]
    ring
  linarith [h1, e4.le]

/-- Stronger numeric contraction in the stated range: the factor is at
most `3 / 32`, attained at the boundary case `A = 1`, `S = 5` of the
inequality `4A + 1 ≤ S` (the actual range `S ≥ 8` is even smaller). -/
theorem contraction_le {A S : ℕ} (hA : 1 ≤ A) (h : 4 * A + 1 ≤ S) :
    (3 : ℚ) ^ A / 2 ^ S ≤ 3 / 32 := by
  have h1 : (3 : ℚ) ^ A / 2 ^ S ≤ 3 ^ A / 2 ^ (4 * A + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) h
  have h2 : (3 : ℚ) ^ A / 2 ^ (4 * A + 1) = (1 / 2) * (3 / 16) ^ A := by
    have e16 : (16 : ℚ) ^ A = 2 ^ (4 * A) := by
      have : (16 : ℚ) ^ A = (2 ^ 4) ^ A := by norm_num
      rw [this, ← pow_mul]
    rw [div_pow, e16, pow_add]
    field_simp
  have h3 : (3 / 16 : ℚ) ^ A ≤ 3 / 16 := by
    calc (3 / 16 : ℚ) ^ A ≤ (3 / 16) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hA
      _ = 3 / 16 := by norm_num
  linarith [h1, h2.le, h3]

/-- Block package: the per-residue extraction (for every odd residue
mod `2^26` a word with `8 ≤ S ≤ 25` and `4A + 1 ≤ S`) is kept as an
explicit hypothesis; combined with lifting it gives, for every odd `m`
in the class, an affine word with contraction factor at most `1 / 2`.
The extraction itself, the drift bound `|k - 2|`, the explicit constant
in `L(m) ≤ 1.62 log2 |m| + C'`, and the Gamma identification remain
explicit remaining inputs, not proved here. -/
theorem block_package {m : ℕ} (hm : m % 2 = 1)
    (hextract : ∃ A S : ℕ, ∃ c r t : ℚ,
      8 ≤ S ∧ S ≤ 25 ∧ 4 * A + 1 ≤ S ∧ (m : ℚ) = r + 2 ^ S * t) :
    ∃ A S : ℕ, ∃ c r t : ℚ,
      8 ≤ S ∧ S ≤ 25 ∧ A ≤ 6 ∧ (3 : ℚ) ^ A / 2 ^ S ≤ 1 / 2 ∧
      wordMap A S c (m : ℚ) = wordMap A S c r + 3 ^ A * t := by
  obtain ⟨A, S, c, r, t, hS1, hS2, hAS, hm'⟩ := hextract
  refine ⟨A, S, c, r, t, hS1, hS2, A_le_six hS2 hAS,
    contraction_le_half hAS, ?_⟩
  rw [hm']
  exact wordMap_lift A S c r t

end LookaheadBlock
