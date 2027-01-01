import Mathlib

/-! # Exact telescoping identities for interruption trajectories (n-a093576a99 §§1, 6)

Scope (Ember 15): this file lands the exact finite identities behind the segment
estimate of n-a093576a99: the backward-sum identity (1) of §1, the product form
of the remainder `E` used in §6, and the lower bound `E ≥ (B+1)^{-(v+1)}` of §6.
The simultaneous-approximation step of §2, the small-multiplier argument of
§§3–4 giving the segment estimate `n < 2^24 τ Q^v`, the terminal band of §5 and
the liminf deduction of §6 are NOT proved here; they remain open links.

Setup: `σ : ℚ` is the sign, `B : ℕ` the positive odd denominator (oddness is not
needed for these identities), `Z : ℕ → ℕ` a positive integer trajectory. A step
is an interruption (`Intr`) when `Z (t+1) = (Z t - σB)/2`; otherwise the step
hypothesis forces the ordinary rule `Z (t+1) = 3 Z t / 2`. Case splits below are
on `Intr` itself, so no parity determination is needed. -/

namespace CollatzConjecture

namespace InterruptionBound

open Finset

variable {σ : ℚ} {B : ℕ} {Z : ℕ → ℕ}

/-- A step is an interruption when it follows the second rule. -/
def Intr (σ : ℚ) (B : ℕ) (Z : ℕ → ℕ) (t : ℕ) : Prop :=
  (Z (t + 1) : ℚ) = ((Z t : ℚ) - σ * (B : ℚ)) / 2

instance (σ : ℚ) (B : ℕ) (Z : ℕ → ℕ) (t : ℕ) : Decidable (Intr σ B Z t) :=
  inferInstanceAs (Decidable ((Z (t + 1) : ℚ) = ((Z t : ℚ) - σ * (B : ℚ)) / 2))

/-- Number of interruptions among the first `n` steps starting at `u`. -/
def vcount (σ : ℚ) (B : ℕ) (Z : ℕ → ℕ) (u n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => Intr σ B Z (u + i))).card

lemma vcount_succ (u n : ℕ) :
    vcount σ B Z u (n + 1)
      = vcount σ B Z u n + (if Intr σ B Z (u + n) then 1 else 0) := by
  unfold vcount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- Step hypothesis: every step is ordinary or an interruption. -/
def StepHyp (σ : ℚ) (B : ℕ) (Z : ℕ → ℕ) : Prop :=
  ∀ t, (Z (t + 1) : ℚ) = 3 * (Z t : ℚ) / 2 ∨ Intr σ B Z t

/-- Identity (1) of n-a093576a99 §1, in sum-over-range form: solving backwards,
`Z_u / B = σ * (sum over interruptions of 3^i (2/3)^tᵢ) + E` with
`E = (2/3)^n 3^v Z_{u+n} / B`. -/
theorem backward_identity (hB : B ≠ 0) (hstep : StepHyp σ B Z) (u n : ℕ) :
    (Z u : ℚ) / (B : ℚ)
      = σ * (∑ i ∈ Finset.range n,
            if Intr σ B Z (u + i) then (3 : ℚ) ^ (vcount σ B Z u i) * (2 / 3) ^ i else 0)
        + (2 / 3) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ) := by
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  induction n with
  | zero => simp [vcount]
  | succ n ih =>
    rw [Finset.sum_range_succ, vcount_succ]
    have hZeq : (Z (u + (n + 1)) : ℚ) = (Z ((u + n) + 1) : ℚ) := by
      have hidx : u + (n + 1) = (u + n) + 1 := by omega
      rw [hidx]
    by_cases hI : Intr σ B Z (u + n)
    · rw [if_pos hI, if_pos hI]
      have hstepn : (Z ((u + n) + 1) : ℚ) = ((Z (u + n) : ℚ) - σ * (B : ℚ)) / 2 := hI
      have key : (2 / 3 : ℚ) ^ (n + 1) * (3 : ℚ) ^ (vcount σ B Z u n + 1)
            * (((Z (u + n) : ℚ) - σ * (B : ℚ)) / 2) / (B : ℚ)
          = (2 / 3) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ)
            - σ * ((3 : ℚ) ^ (vcount σ B Z u n) * (2 / 3) ^ n) := by
        field_simp
        ring
      rw [hZeq, hstepn, key, mul_add]
      linear_combination ih
    · rw [if_neg hI, if_neg hI]
      simp only [add_zero]
      have hstepn : (Z ((u + n) + 1) : ℚ) = 3 * (Z (u + n) : ℚ) / 2 := by
        rcases hstep (u + n) with h | h
        · exact h
        · exact absurd h hI
      have key : (2 / 3 : ℚ) ^ (n + 1) * (3 : ℚ) ^ (vcount σ B Z u n)
            * (3 * (Z (u + n) : ℚ) / 2) / (B : ℚ)
          = (2 / 3) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ) := by
        field_simp
        ring
      rw [hZeq, hstepn, key]
      linear_combination ih

/-- Product form of the remainder (§6 of n-a093576a99): multiplying the step
rules gives `(2/3)^n 3^v Z_{u+n} = Z_u * ∏ (1 - σB/Z_t)` over interruptions. -/
theorem prod_identity (hZpos : ∀ t, 0 < Z t) (hstep : StepHyp σ B Z) (u n : ℕ) :
    (2 / 3 : ℚ) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ)
      = (Z u : ℚ) * ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) := by
  induction n with
  | zero => simp [vcount]
  | succ n ih =>
    rw [Finset.prod_range_succ, vcount_succ]
    have hZeq : (Z (u + (n + 1)) : ℚ) = (Z ((u + n) + 1) : ℚ) := by
      have hidx : u + (n + 1) = (u + n) + 1 := by omega
      rw [hidx]
    have hpos : (Z (u + n) : ℚ) ≠ 0 := by
      exact_mod_cast (hZpos (u + n)).ne'
    by_cases hI : Intr σ B Z (u + n)
    · rw [if_pos hI, if_pos hI]
      have hstepn : (Z ((u + n) + 1) : ℚ) = ((Z (u + n) : ℚ) - σ * (B : ℚ)) / 2 := hI
      have key : (2 / 3 : ℚ) ^ (n + 1) * (3 : ℚ) ^ (vcount σ B Z u n + 1)
            * (((Z (u + n) : ℚ) - σ * (B : ℚ)) / 2)
          = ((2 / 3) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ))
            * (1 - σ * (B : ℚ) / (Z (u + n) : ℚ)) := by
        field_simp
        ring
      rw [hZeq, hstepn, key, ih]
      ring
    · rw [if_neg hI, if_neg hI]
      simp only [add_zero]
      have hstepn : (Z ((u + n) + 1) : ℚ) = 3 * (Z (u + n) : ℚ) / 2 := by
        rcases hstep (u + n) with h | h
        · exact h
        · exact absurd h hI
      have key : (2 / 3 : ℚ) ^ (n + 1) * (3 : ℚ) ^ (vcount σ B Z u n)
            * (3 * (Z (u + n) : ℚ) / 2)
          = (2 / 3) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) := by
        ring
      rw [hZeq, hstepn, key, ih, mul_one]

/-- Each factor in the product form is at least `1/(B+1)`: for `σ = 1` an
interruption has `Z_t ≥ B + 2` (its successor is a positive integer), and for
`σ = -1` the factor exceeds `1`. -/
lemma factor_lower (hσ : σ = 1 ∨ σ = -1) (hB : 0 < B) (hZpos : ∀ t, 0 < Z t) (t : ℕ) :
    1 / ((B : ℚ) + 1)
      ≤ (if Intr σ B Z t then (1 - σ * (B : ℚ) / (Z t : ℚ)) else 1) := by
  have hB1 : (0 : ℚ) < (B : ℚ) + 1 := by positivity
  have hle1 : 1 / ((B : ℚ) + 1) ≤ 1 := by
    rw [div_le_one hB1]
    have hBc : (0 : ℚ) ≤ (B : ℚ) := by positivity
    linarith
  by_cases hI : Intr σ B Z t
  · rw [if_pos hI]
    rcases hσ with hσ1 | hσ1
    · rw [hσ1]
      have hZge : (B : ℚ) + 2 ≤ (Z t : ℚ) := by
        have h1 : (1 : ℚ) ≤ (Z (t + 1) : ℚ) := by exact_mod_cast hZpos (t + 1)
        have hIeq : (Z (t + 1) : ℚ) = ((Z t : ℚ) - σ * (B : ℚ)) / 2 := hI
        rw [hIeq, hσ1] at h1
        linarith
      have hZt : (0 : ℚ) < (Z t : ℚ) := by exact_mod_cast hZpos t
      have hZne : (Z t : ℚ) ≠ 0 := hZt.ne'
      have hfactor : (1 : ℚ) - 1 * (B : ℚ) / (Z t : ℚ)
          = ((Z t : ℚ) - (B : ℚ)) / (Z t : ℚ) := by
        field_simp
      rw [hfactor, le_div_iff₀ hZt, div_mul_eq_mul_div, one_mul, div_le_iff₀ hB1]
      have hnn : (0 : ℚ) ≤ (Z t : ℚ) - (B : ℚ) - 1 := by linarith
      have hBc : (0 : ℚ) ≤ (B : ℚ) := by positivity
      nlinarith [mul_nonneg hBc hnn]
    · rw [hσ1]
      have hnn : (0 : ℚ) ≤ (B : ℚ) / (Z t : ℚ) := by positivity
      have heq : (1 : ℚ) - -1 * (B : ℚ) / (Z t : ℚ) = 1 + (B : ℚ) / (Z t : ℚ) := by ring
      rw [heq]
      linarith
  · rw [if_neg hI]
    exact hle1

/-- Lower bound for the remainder `E` from §6 of n-a093576a99:
`E = (2/3)^n 3^v Z_{u+n}/B ≥ (B+1)^{-(v+1)}`. -/
theorem remainder_lower (hσ : σ = 1 ∨ σ = -1) (hB : 0 < B) (hZpos : ∀ t, 0 < Z t)
    (hstep : StepHyp σ B Z) (u n : ℕ) :
    (1 / ((B : ℚ) + 1)) ^ (vcount σ B Z u n + 1)
      ≤ (2 / 3 : ℚ) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ) := by
  have hB' : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  have hprod := prod_identity hZpos hstep u n
  have hE : (2 / 3 : ℚ) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ)
      = ((Z u : ℚ) / (B : ℚ)) * ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) := by
    rw [hprod]
    ring
  have hprodge : (1 / ((B : ℚ) + 1)) ^ (vcount σ B Z u n)
      ≤ ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) := by
    have h1 : ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then 1 / ((B : ℚ) + 1) else 1)
        ≤ ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) := by
      have key : ∀ m : ℕ, ∏ i ∈ Finset.range m,
            (if Intr σ B Z (u + i) then 1 / ((B : ℚ) + 1) else 1)
          ≤ ∏ i ∈ Finset.range m,
            (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hfact : (if Intr σ B Z (u + m) then 1 / ((B : ℚ) + 1) else 1)
              ≤ (if Intr σ B Z (u + m)
                  then (1 - σ * (B : ℚ) / (Z (u + m) : ℚ)) else 1) := by
            split_ifs with hI
            · have hfl := factor_lower hσ hB hZpos (u + m)
              rwa [if_pos hI] at hfl
            · exact le_refl 1
          apply mul_le_mul ih hfact
            (by split_ifs <;> positivity)
            (Finset.prod_nonneg (fun i _ => le_trans
              (by positivity : (0 : ℚ) ≤ 1 / ((B : ℚ) + 1))
              (factor_lower hσ hB hZpos (u + i))))
      exact key n
    have h2 : ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then 1 / ((B : ℚ) + 1) else 1)
        = (1 / ((B : ℚ) + 1)) ^ (vcount σ B Z u n) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    rwa [h2] at h1
  have hZu : 1 / ((B : ℚ) + 1) ≤ (Z u : ℚ) / (B : ℚ) := by
    rw [le_div_iff₀ hB', div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity : (0 : ℚ) < (B : ℚ) + 1)]
    have h1 : (1 : ℚ) ≤ (Z u : ℚ) := by exact_mod_cast hZpos u
    have h2 : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
    have hBc : (0 : ℚ) ≤ (B : ℚ) := by positivity
    have hZc : (0 : ℚ) ≤ (Z u : ℚ) := by positivity
    nlinarith [mul_nonneg hZc hBc]
  calc (1 / ((B : ℚ) + 1)) ^ (vcount σ B Z u n + 1)
      = (1 / ((B : ℚ) + 1)) * (1 / ((B : ℚ) + 1)) ^ (vcount σ B Z u n) := by
        rw [pow_succ']
    _ ≤ ((Z u : ℚ) / (B : ℚ)) * ∏ i ∈ Finset.range n,
          (if Intr σ B Z (u + i) then (1 - σ * (B : ℚ) / (Z (u + i) : ℚ)) else 1) :=
        mul_le_mul hZu hprodge (by positivity)
          (div_nonneg (by positivity) hB'.le)
    _ = (2 / 3 : ℚ) ^ n * (3 : ℚ) ^ (vcount σ B Z u n) * (Z (u + n) : ℚ) / (B : ℚ) :=
        hE.symm

end InterruptionBound

end CollatzConjecture
