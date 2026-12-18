import Mathlib.Tactic

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace CollatzConjecture.Row314SignedClassifier

/-!
# Signed classifier for fixed affine helpers at live row 314 (stage 1)

Stage 1 of part `lean-6b784ceb43bd`, following note `n-3ca310853b`: the signed
checkers classifying fixed affine helpers `c = (2^s * C + b) / 3^e` at live
physical phase `c ≡ 82 (mod 288)`, with signed fixed points `0` and `-1`.

The checkers mirror the independent Python implementation in the note
(unit-step form: every halving consumes one even budget, which has the same
acceptance outcome as the grouped `v2` jumps). This file proves:

- `minusAccF_lb`: the interval bound from note `n-3ca310853b` — a minus-arm
  acceptance with budget `a` over denominator `d` forces `-2^a * d ≤ n`.
- The three accepted candidates kernel-verify: the buyer itself
  (`e=18, r=16, b=-10131568286`, straight) and the two `e=32` straight
  helpers `c₀` (`r=26, b=-10138958391808819886`, phase 82 mod 576) and
  `c₁` (`r=28, b=-67161497438770012622`, phase 370 mod 576).
- Slope ranges: buyer `α < 178`, both helpers `178 < α < 4096`.

Not proved here (named unproved links): exhaustive enumeration completeness
over `e ≤ 32`, `α < 4096` (2,870,393 crossed + 6,458,386 straight tuples in
the note's Python; not kernel-feasible as one `decide`), the `c₁` floor-fee
exclusion, and the `c₀` 31-domain Keep absence. Both row-314 callbacks
(`noNontrivialCycle`, `noDivergentOrbit`) and `ChartAsk` remain open.
-/

/-- One signed shortcut step on a numerator over a fixed denominator `d`:
even numerators halve, odd numerators map `n ↦ (3n + d) / 2`. For odd `d`
both divisions are exact on the parities where they are taken. -/
def sstep (d n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- Fuel-bounded zero-arm checker: accepts iff the signed trajectory from
`n` reaches `0` using at most `o` odd steps (even steps are free, as in
the note's `zero`). -/
def zeroAccF (d : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, n => decide (n = 0)
  | fuel + 1, o, n =>
      if n < 0 ∧ o ≠ 0 then
        if n % 2 = 0 then zeroAccF d fuel o (n / 2)
        else zeroAccF d fuel (o - 1) ((3 * n + d) / 2)
      else decide (n = 0)

/-- Fuel-bounded minus-arm checker: accepts iff the signed trajectory from
`n` reaches `-d` consuming exactly `a` even steps (odd steps free, as in
the note's `minus_one`, unit-step form). -/
def minusAccF (d : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, a, n => decide (n = -d ∧ a = 0)
  | fuel + 1, a, n =>
      if n < -d ∧ a ≠ 0 then
        if n % 2 = 0 then minusAccF d fuel (a - 1) (n / 2)
        else minusAccF d fuel a ((3 * n + d) / 2)
      else decide (n = -d ∧ a = 0)

theorem minusAccF_zero (d : ℤ) (a : ℕ) (n : ℤ) :
    minusAccF d 0 a n = decide (n = -d ∧ a = 0) := rfl

theorem minusAccF_succ (d : ℤ) (fuel a : ℕ) (n : ℤ) :
    minusAccF d (fuel + 1) a n =
      (if n < -d ∧ a ≠ 0 then
        (if n % 2 = 0 then minusAccF d fuel (a - 1) (n / 2)
         else minusAccF d fuel a ((3 * n + d) / 2))
       else decide (n = -d ∧ a = 0)) := rfl

/-- The minus-arm interval bound: acceptance with even budget `a` over a
positive odd denominator `d` forces the initial numerator to satisfy
`-2^a * d ≤ n` (the note's `|initial intercept| ≤ 2^r`). -/
theorem minusAccF_lb {d : ℤ} (hd0 : 0 < d) (hd1 : d % 2 = 1) :
    ∀ (fuel a : ℕ) (n : ℤ), minusAccF d fuel a n = true → -(2 : ℤ) ^ a * d ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro a n h
    rw [minusAccF_zero] at h
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    rw [h2, h1]
    simp
  | succ fuel ih =>
    intro a n h
    rw [minusAccF_succ] at h
    by_cases hguard : n < -d ∧ a ≠ 0
    · rw [if_pos hguard] at h
      by_cases hpar : n % 2 = 0
      · rw [if_pos hpar] at h
        rcases a with _ | a'
        · exact (hguard.2 rfl).elim
        · have hih := ih a' (n / 2) h
          calc -(2 : ℤ) ^ (a' + 1) * d = 2 * (-(2 : ℤ) ^ a' * d) := by
                rw [pow_succ']; ring
            _ ≤ 2 * (n / 2) := by
                exact mul_le_mul_of_nonneg_left hih (by norm_num)
            _ = n := by omega
      · rw [if_neg hpar] at h
        have hih := ih a ((3 * n + d) / 2) h
        have hA : (0 : ℤ) < 2 ^ a := pow_pos (by norm_num) _
        have hXd : d ≤ 2 ^ a * d := by
          calc d = 1 * d := (one_mul d).symm
            _ ≤ 2 ^ a * d := mul_le_mul_of_nonneg_right (by omega) hd0.le
        omega
    · rw [if_neg hguard] at h
      obtain ⟨h1, h2⟩ := of_decide_eq_true h
      rw [h2, h1]
      simp

/-- Straight acceptance (helper upper arm reaches the zero arm):
`e = o₀ + 2` odd steps on `9b - 3^e`, `r` even steps on `b`. -/
def acceptsStraight (e r : ℕ) (b : ℤ) : Bool :=
  zeroAccF ((3 : ℤ) ^ e) 10000 (e - 2) (9 * b - (3 : ℤ) ^ e) &&
  minusAccF ((3 : ℤ) ^ e) 10000 r b

/-- Crossed acceptance (helper lower arm reaches the zero arm):
`e = o₀` odd steps on `b`, `r` even steps on `9b - 3^e`. -/
def acceptsCrossed (e r : ℕ) (b : ℤ) : Bool :=
  zeroAccF ((3 : ℤ) ^ e) 10000 e b &&
  minusAccF ((3 : ℤ) ^ e) 10000 r (9 * b - (3 : ℤ) ^ e)

theorem acceptsStraight_minus_lb {e r : ℕ} {b : ℤ}
    (h : acceptsStraight e r b = true) :
    -(2 : ℤ) ^ r * (3 : ℤ) ^ e ≤ b := by
  unfold acceptsStraight at h
  have hm : minusAccF ((3 : ℤ) ^ e) 10000 r b = true := by
    cases hz : zeroAccF ((3 : ℤ) ^ e) 10000 (e - 2) (9 * b - (3 : ℤ) ^ e) <;>
      simp [hz] at h
    exact h
  have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (⟨1, by norm_num⟩ : Odd (3 : ℤ))
  obtain ⟨k, hk⟩ := hodd
  have hd1 : ((3 : ℤ) ^ e) % 2 = 1 := by rw [hk]; omega
  exact minusAccF_lb (pow_pos (by norm_num) _) hd1 10000 r b hm

theorem acceptsCrossed_minus_lb {e r : ℕ} {b : ℤ}
    (h : acceptsCrossed e r b = true) :
    -(2 : ℤ) ^ r * (3 : ℤ) ^ e ≤ 9 * b - (3 : ℤ) ^ e := by
  unfold acceptsCrossed at h
  have hm : minusAccF ((3 : ℤ) ^ e) 10000 r (9 * b - (3 : ℤ) ^ e) = true := by
    cases hz : zeroAccF ((3 : ℤ) ^ e) 10000 e b <;> simp [hz] at h
    exact h
  have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (⟨1, by norm_num⟩ : Odd (3 : ℤ))
  obtain ⟨k, hk⟩ := hodd
  have hd1 : ((3 : ℤ) ^ e) % 2 = 1 := by rw [hk]; omega
  exact minusAccF_lb (pow_pos (by norm_num) _) hd1 10000 r (9 * b - (3 : ℤ) ^ e) hm

/-- The power-window buyer itself is accepted (straight, `e = 18`, `r = 16`). -/
theorem buyer_accepts : acceptsStraight 18 16 (-10131568286) = true := by
  decide +kernel

/-- The first `e = 32` straight helper `c₀` is accepted (`r = 26`). -/
theorem c0_accepts : acceptsStraight 32 26 (-10138958391808819886) = true := by
  decide +kernel

/-- The second `e = 32` straight helper `c₁` is accepted (`r = 28`). -/
theorem c1_accepts : acceptsStraight 32 28 (-67161497438770012622) = true := by
  decide +kernel

theorem buyer_alpha_lt : (2 : ℚ) ^ 36 / 3 ^ 18 < 178 := by
  norm_num

theorem c0_alpha_range :
    178 < (2 : ℚ) ^ 60 / 3 ^ 32 ∧ (2 : ℚ) ^ 60 / 3 ^ 32 < 4096 := by
  norm_num

theorem c1_alpha_range :
    178 < (2 : ℚ) ^ 62 / 3 ^ 32 ∧ (2 : ℚ) ^ 62 / 3 ^ 32 < 4096 := by
  norm_num

#print axioms minusAccF_lb
#print axioms acceptsStraight_minus_lb
#print axioms acceptsCrossed_minus_lb
#print axioms buyer_accepts
#print axioms c0_accepts
#print axioms c1_accepts
#print axioms buyer_alpha_lt
#print axioms c0_alpha_range
#print axioms c1_alpha_range

end CollatzConjecture.Row314SignedClassifier
