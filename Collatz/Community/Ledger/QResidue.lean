import Mathlib.Tactic

namespace CollatzConjecture.QResidue

/-- Affine stage form: `V_i = (2^D / 3^Qi) * V0 - Beta`. -/
def stage (D Qi : ℕ) (Beta V0 : ℚ) : ℚ :=
  (2 : ℚ) ^ D / 3 ^ Qi * V0 - Beta

/-- Scaled perturbation identity: clearing the denominator `3^Qi`
    turns the stage difference into `2^D` times the initial
    difference. The `Beta` terms cancel. -/
theorem stage_scaled_diff (D Qi : ℕ) (Beta x y : ℚ) :
    (3 : ℚ) ^ Qi * (stage D Qi Beta x - stage D Qi Beta y)
      = (2 : ℚ) ^ D * (x - y) := by
  unfold stage
  field_simp
  ring

/-- Residue determination core: if the initial values differ by a
    multiple of `3^(Q+1)` (as integers) and the accumulated
    exponent `Qi` is at most `Q`, then the stage values differ by
    an integer multiple of `3`. Hence any stage choice depending
    only on the stage value modulo `3` agrees for the two starts.
    Identification of `stage` with the actual V-map iterates and
    of the choice function with the option/q sequence is an
    explicit unproved input, not asserted here. -/
theorem stage_diff_dvd_three (D Qi Q : ℕ) (hQi : Qi ≤ Q)
    (Beta : ℚ) (x y : ℤ) (m : ℤ)
    (hxy : x - y = 3 ^ (Q + 1) * m) :
    ∃ k : ℤ, stage D Qi Beta x - stage D Qi Beta y = 3 * k := by
  refine ⟨(2 : ℤ) ^ D * 3 ^ (Q - Qi) * m, ?_⟩
  have hpow : (3 : ℚ) ^ (Q + 1) = (3 : ℚ) ^ Qi * (3 * 3 ^ (Q - Qi)) := by
    have hexp : Q + 1 = Qi + (1 + (Q - Qi)) := by omega
    rw [hexp, pow_add, pow_add]
    ring
  have hdiff : ((x : ℚ) - y) = (3 : ℚ) ^ (Q + 1) * m := by
    exact_mod_cast hxy
  have hstage : stage D Qi Beta x - stage D Qi Beta y
      = (2 : ℚ) ^ D / 3 ^ Qi * ((x : ℚ) - y) := by
    unfold stage
    ring
  rw [hstage, hdiff, hpow]
  field_simp
  push_cast
  ring

/-- Choice determination: a choice function factoring through the
    residue modulo `3` (explicit hypothesis `hchoice`) takes the
    same value at stage values differing by a multiple of `3`. -/
theorem choice_eq_of_diff_dvd_three {α : Type*} (choice : ℤ → α)
    (f : ZMod 3 → α) (hchoice : ∀ v : ℤ, choice v = f v)
    (v w : ℤ) (k : ℤ) (h : v - w = 3 * k) :
    choice v = choice w := by
  rw [hchoice, hchoice]
  congr 1
  have : (v : ZMod 3) = w := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    have := congrArg (fun z : ℤ => (z : ZMod 3)) h
    push_cast at this
    rw [h3, zero_mul] at this
    exact sub_eq_zero.mp this
  exact this

end CollatzConjecture.QResidue
