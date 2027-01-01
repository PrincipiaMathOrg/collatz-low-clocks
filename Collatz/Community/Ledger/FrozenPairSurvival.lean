import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
Frozen-pair polynomial survival tail, abstract core
(part `lean-152e3eb4f135`, tcejvan19 `n-b2727543a3`).

Plain statement.  In the frozen-pair model the merge state is
`(e, t) = (0, 0)` and, after the time change in the source note,
the exponent coordinate `e` is a simple symmetric random walk
started at a positive height `a`, stopped when it hits `0`.
This file formalizes that abstract walk exactly, by counting:
`stoppedSum l a` is the sum of the stopped heights over all
`2^l` sign paths of length `l`, and `surviveCount l a` is the
number of paths that never hit `0`.  The stopped walk is a
martingale, `stoppedSum l a = a * 2^l` for `a ≥ 1`, while every
surviving path ends at height at most `a + l` and every absorbed
path ends at `0`.  Hence `(a + l) * surviveCount l a ≥ a * 2^l`.
For a nontrivial pair (`a = 1`) the survival probability is at
least `1 / (l + 1)`: polynomial, not exponential.  In particular
there are no constants `C ≥ 0`, `0 ≤ ρ < 2` with
`surviveCount l 1 ≤ C * ρ^l` for all `l`, i.e. no bound
`c_l ≤ C * ρ^l` with `ρ < 2` for the surviving-path count.

Explicit inputs, not proved here: identification of the actual
frozen pair `X = v + u`, `Y = w + 3^Δ * u` (`u` odd) with this
state model, that merge is exactly `(e, t) = (0, 0)` there, that
the time-changed `e` is exactly this simple walk, and composition
toward `Remaining`, `noDivergentOrbit`, or `noNontrivialCycle`.
This is verification/formalization of tcejvan19's argument (the
martingale proof replaces the reflection-principle proof), not a
new mechanism.  Neither callback is discharged.
-/

namespace FrozenPairSurvival

/-- Abstract frozen-pair state `(e, t)`; merge is `(0, 0)`. -/
def Merged (s : ℕ × ℕ) : Prop := s = (0, 0)

theorem merged_iff (e t : ℕ) : Merged (e, t) ↔ e = 0 ∧ t = 0 := by
  simp [Merged, Prod.ext_iff]

/-- Sum of stopped heights over all sign paths of length `l`
starting at height `a` (first step up to `a + 2` from `a + 1`,
down to `a`; height `0` is absorbing). -/
def stoppedSum : ℕ → ℕ → ℕ
  | 0, a => a
  | _ + 1, 0 => 0
  | l + 1, a + 1 => stoppedSum l (a + 2) + stoppedSum l a

/-- Number of sign paths of length `l` starting at height `a`
that never hit `0`. -/
def surviveCount : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | l + 1, a + 1 => surviveCount l (a + 2) + surviveCount l a

theorem stoppedSum_zero (l : ℕ) : stoppedSum l 0 = 0 := by
  cases l <;> rfl

theorem surviveCount_zero (l : ℕ) : surviveCount l 0 = 0 := by
  cases l <;> rfl

/-- Martingale identity: the stopped heights sum to `a * 2^l`. -/
theorem stoppedSum_eq (l a : ℕ) (ha : 1 ≤ a) :
    stoppedSum l a = a * 2 ^ l := by
  induction l generalizing a with
  | zero => simp [stoppedSum]
  | succ l ih =>
      cases a with
      | zero => omega
      | succ a =>
          cases a with
          | zero =>
              show stoppedSum l 2 + stoppedSum l 0 = 1 * 2 ^ (l + 1)
              rw [ih 2 (by omega), stoppedSum_zero]
              ring
          | succ a =>
              show stoppedSum l (a + 3) + stoppedSum l (a + 1)
                  = (a + 2) * 2 ^ (l + 1)
              rw [ih (a + 3) (by omega), ih (a + 1) (by omega)]
              ring

/-- Every surviving path ends at height at most `a + l` and every
absorbed path ends at `0`, in summed form. -/
theorem stoppedSum_le (l a : ℕ) :
    stoppedSum l a ≤ (a + l) * surviveCount l a := by
  induction l generalizing a with
  | zero =>
      cases a with
      | zero => simp [stoppedSum, surviveCount]
      | succ a => simp [stoppedSum, surviveCount]
  | succ l ih =>
      cases a with
      | zero => simp [stoppedSum, surviveCount]
      | succ a =>
          show stoppedSum l (a + 2) + stoppedSum l a
              ≤ (a + 1 + (l + 1)) * (surviveCount l (a + 2) + surviveCount l a)
          have h1 := ih (a + 2)
          have h2 := ih a
          have h3 : (a + 2 + l) * surviveCount l (a + 2)
              ≤ (a + 1 + (l + 1)) * surviveCount l (a + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have h4 : (a + l) * surviveCount l a
              ≤ (a + 1 + (l + 1)) * surviveCount l a :=
            Nat.mul_le_mul_right _ (by omega)
          calc stoppedSum l (a + 2) + stoppedSum l a
              ≤ (a + 2 + l) * surviveCount l (a + 2)
                  + (a + l) * surviveCount l a := Nat.add_le_add h1 h2
            _ ≤ (a + 1 + (l + 1)) * surviveCount l (a + 2)
                  + (a + 1 + (l + 1)) * surviveCount l a :=
                Nat.add_le_add h3 h4
            _ = (a + 1 + (l + 1))
                  * (surviveCount l (a + 2) + surviveCount l a) := by ring

/-- Polynomial survival tail, counting form: starting at height
`a ≥ 1`, `(a + l) * surviveCount l a ≥ a * 2^l`. -/
theorem count_lower_bound (l a : ℕ) (ha : 1 ≤ a) :
    a * 2 ^ l ≤ (a + l) * surviveCount l a := by
  rw [← stoppedSum_eq l a ha]
  exact stoppedSum_le l a

/-- Nontrivial pair (`a = 1`): `2^l ≤ (l + 1) * surviveCount l 1`. -/
theorem count_lower_bound_one (l : ℕ) :
    2 ^ l ≤ (l + 1) * surviveCount l 1 := by
  have h := count_lower_bound l 1 (by omega)
  simpa [Nat.add_comm] using h

/-- Survival probability at least `1 / (l + 1)`. -/
theorem survival_probability_ge (l : ℕ) :
    (1 : ℚ) / (l + 1) ≤ (surviveCount l 1 : ℚ) / 2 ^ l := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := count_lower_bound_one l
  have h' : (2 : ℚ) ^ l ≤ (l + 1) * surviveCount l 1 := by
    exact_mod_cast h
  calc (1 : ℚ) * 2 ^ l = 2 ^ l := one_mul _
    _ ≤ (l + 1) * surviveCount l 1 := h'
    _ = surviveCount l 1 * (l + 1) := by ring

/-- Quadratic Bernoulli bound, used to beat the linear factor. -/
theorem one_add_pow_ge_quadratic {d : ℝ} (hd : 0 ≤ d) (l : ℕ) :
    1 + l * d + (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 2 ≤ (1 + d) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
      have hstep : (1 + (l : ℝ) * d + (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 2)
            * (1 + d) ≤ (1 + d) ^ (l + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      have hcast : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      refine le_trans ?_ hstep
      have hdiff : (1 + (l : ℝ) * d + (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 2)
              * (1 + d)
            = (1 + ((l : ℝ) + 1) * d
              + ((l : ℝ) + 1) * ((l : ℝ) + 1 - 1) / 2 * d ^ 2)
              + (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 3 := by ring
      have hterm : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 3 := by
        cases l with
        | zero => simp
        | succ l =>
            have hcast2 : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
            rw [hcast2]
            have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
            have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith [mul_nonneg hl0 hd3, hd3]
      linarith [hdiff, hterm]

/-- No exponential bound: there are no `C ≥ 0`, `0 ≤ ρ < 2` with
`surviveCount l 1 ≤ C * ρ^l` for every `l`. -/
theorem no_exponential_bound {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (h2 : ρ < 2) :
    ¬ ∀ l : ℕ, (surviveCount l 1 : ℝ) ≤ C * ρ ^ l := by
  intro hbound
  by_cases hρ0 : ρ = 0
  · have h1 := hbound 1
    simp [hρ0, surviveCount] at h1
    linarith
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    set d : ℝ := 2 / ρ - 1 with hd_def
    have hd : 0 < d := by
      rw [hd_def]
      have : (1 : ℝ) < 2 / ρ := by
        rw [lt_div_iff₀ hρpos]
        linarith
      linarith
    -- Choose l large enough that C * (l + 1) < (1 + d)^l.
    obtain ⟨l, hl⟩ := exists_nat_gt (max 2 (8 * C / d ^ 2))
    have hl2 : (2 : ℝ) < l := lt_of_le_of_lt (le_max_left _ _) hl
    have hlC : 8 * C / d ^ 2 < l := lt_of_le_of_lt (le_max_right _ _) hl
    have hquad := one_add_pow_ge_quadratic hd.le l
    have hlin : C * (l + 1) < (1 + d) ^ l := by
      have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
      have h1 : (l : ℝ) * ((l : ℝ) - 1) / 2 * d ^ 2
          ≥ (l : ℝ) ^ 2 * d ^ 2 / 4 := by
        have : (l : ℝ) - 1 ≥ (l : ℝ) / 2 := by linarith
        nlinarith [mul_pos (show (0 : ℝ) < l by linarith) hd2]
      have h2' : C * (l + 1) < (l : ℝ) ^ 2 * d ^ 2 / 4 := by
        have hC' : 8 * C < l * d ^ 2 := by
          rw [div_lt_iff₀ hd2] at hlC
          linarith [hlC]
        nlinarith [hC', hl2, hC]
      linarith [hquad, h1, h2',
        mul_nonneg (Nat.cast_nonneg l) hd.le]
    -- Combine with the counting bound at this l.
    have hcount := count_lower_bound_one l
    have hcountR : (2 : ℝ) ^ l ≤ (l + 1) * surviveCount l 1 := by
      exact_mod_cast hcount
    have hle := hbound l
    have hcomb : (2 : ℝ) ^ l ≤ (l + 1) * (C * ρ ^ l) :=
      le_trans hcountR (mul_le_mul_of_nonneg_left hle (by positivity))
    -- Divide by ρ^l: (2/ρ)^l ≤ C * (l + 1), contradicting hlin.
    have hρl : (0 : ℝ) < ρ ^ l := pow_pos hρpos l
    have hdiv : (2 / ρ) ^ l ≤ C * (l + 1) := by
      rw [div_pow, div_le_iff₀ hρl]
      calc (2 : ℝ) ^ l ≤ (l + 1) * (C * ρ ^ l) := hcomb
        _ = C * (l + 1) * ρ ^ l := by ring
    have h1d : (1 : ℝ) + d = 2 / ρ := by rw [hd_def]; ring
    rw [← h1d] at hdiv
    linarith [hlin, hdiv]

end FrozenPairSurvival

#print axioms FrozenPairSurvival.merged_iff
#print axioms FrozenPairSurvival.stoppedSum_eq
#print axioms FrozenPairSurvival.stoppedSum_le
#print axioms FrozenPairSurvival.count_lower_bound_one
#print axioms FrozenPairSurvival.survival_probability_ge
#print axioms FrozenPairSurvival.no_exponential_bound
