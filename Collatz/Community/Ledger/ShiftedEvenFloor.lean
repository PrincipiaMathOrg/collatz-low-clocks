import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.OddMergerObstruction

/-!
# Unequal shortcut clocks with a paid initial interval

For a positive start which does not reach one, suppose every positive integer
below M is already known to reach one. In the shifted coordinate x + 1 an
odd step has no error. An even step has relative error at most 1/(2M+1)
since the *next* value is at least M. No injectivity or escape is required.
-/

namespace CollatzConjecture.ShiftedEvenFloor

open Function

def Paid (M : ℕ) : Prop := ∀ n, 0 < n → n < M → ReachesOne n

def evens (j z : ℕ) : ℕ := j - shortcutOddCount j z

private theorem tail {z : ℕ} (pos : 0 < z) (bad : ¬ReachesOne z) :
    0 < shortcutStep z ∧ ¬ReachesOne (shortcutStep z) := by
  constructor
  · unfold shortcutStep
    split_ifs with h
    · rw [Nat.even_iff] at h
      omega
    · omega
  · rw [reachesOne_iff_shortcut] at bad ⊢
    rintro ⟨k, hit⟩
    exact bad ⟨k + 1, by rw [iterate_succ_apply, hit]⟩

/-- A necessary bound at every clock of a nonreaching arm, including a periodic arm. -/
theorem envelope {M z : ℕ} (paid : Paid M) (pos : 0 < z) (bad : ¬ReachesOne z) (j : ℕ) :
    (M + 1) * 2 ^ j * (2 * M + 1) ^ evens j z ≤
      (z + 1) * 3 ^ shortcutOddCount j z * (2 * M + 2) ^ evens j z := by
  induction j generalizing z with
  | zero =>
    have h : M ≤ z := le_of_not_gt fun lt => bad (paid z pos lt)
    simpa [evens, shortcutOddCount] using Nat.add_le_add_right h 1
  | succ j ih =>
    obtain ⟨p, b⟩ := tail pos bad
    have boundTail := ih p b
    let o := shortcutOddCount j (shortcutStep z)
    let e := evens j (shortcutStep z)
    by_cases h : Even z
    · have hh : M ≤ shortcutStep z := le_of_not_gt fun lt => b (paid _ p lt)
      have eq : z = 2 * shortcutStep z := by
        rw [shortcutStep, ite_eq_left h]
        rw [Nat.even_iff] at h
        omega
      have step : (shortcutStep z + 1) * (2 * (2 * M + 1)) ≤ (z + 1) * (2 * M + 2) := by
        nlinarith [congrArg (fun a => a * (2 * M + 2)) eq]
      have ho : shortcutOddCount (j + 1) z = o := by simp [o, shortcutOddCount, h]
      have he : evens (j + 1) z = e + 1 := by
        unfold evens
        rw [ho]
        have bound : o ≤ j := shortcutOddCount_le _ _
        change j + 1 - o = j - o + 1
        omega
      rw [ho, he, pow_succ, pow_succ, pow_succ (2 * M + 2)]
      calc
        _ = ((M + 1) * 2 ^ j * (2 * M + 1) ^ e) * (2 * (2 * M + 1)) := by ring
        _ ≤ ((shortcutStep z + 1) * 3 ^ o * (2 * M + 2) ^ e) * (2 * (2 * M + 1)) :=
          Nat.mul_le_mul_right _ boundTail
        _ = ((shortcutStep z + 1) * (2 * (2 * M + 1))) * (3 ^ o * (2 * M + 2) ^ e) := by ring
        _ ≤ ((z + 1) * (2 * M + 2)) * (3 ^ o * (2 * M + 2) ^ e) := Nat.mul_le_mul_right _ step
        _ = _ := by ring
    · have eq : 2 * (shortcutStep z + 1) = 3 * (z + 1) := by
        rw [shortcutStep, ite_eq_right h]
        rw [Nat.even_iff] at h
        omega
      have ho : shortcutOddCount (j + 1) z = o + 1 := by simp [o, shortcutOddCount, h]
      have he : evens (j + 1) z = e := by simp [evens, ho, e, o]
      rw [ho, he, pow_succ, pow_succ]
      calc
        _ = 2 * ((M + 1) * 2 ^ j * (2 * M + 1) ^ e) := by ring
        _ ≤ 2 * ((shortcutStep z + 1) * 3 ^ o * (2 * M + 2) ^ e) := Nat.mul_le_mul_left _ boundTail
        _ = (2 * (shortcutStep z + 1)) * (3 ^ o * (2 * M + 2) ^ e) := by ring
        _ = _ := by rw [eq]; ring

theorem reaches_of_crossing {M z j : ℕ} (paid : Paid M) (pos : 0 < z)
    (cross : (z + 1) * 3 ^ shortcutOddCount j z * (2 * M + 2) ^ evens j z <
      (M + 1) * 2 ^ j * (2 * M + 1) ^ evens j z) : ReachesOne z :=
  Classical.byContradiction fun bad => (envelope paid pos bad j).not_gt cross

private theorem bernoulli (p e : ℕ) :
    (p + 1 - e) * (p + 1) ^ e ≤ (p + 1) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have step : (p + 1 - (e + 1)) * (p + 1) ≤ (p + 1 - e) * p := by
      by_cases h : e < p + 1
      · have eq : p + 1 - e = (p + 1 - (e + 1)) + 1 := by omega
        rw [eq]
        nlinarith [show p + 1 - (e + 1) ≤ p by omega]
      · rw [Nat.sub_eq_zero_of_le (by omega : p + 1 ≤ e + 1)]
        simp
    rw [pow_succ, pow_succ]
    calc
      _ = ((p + 1 - (e + 1)) * (p + 1)) * (p + 1) ^ e := by ring
      _ ≤ ((p + 1 - e) * p) * (p + 1) ^ e := Nat.mul_le_mul_right _ step
      _ = ((p + 1 - e) * (p + 1) ^ e) * p := by ring
      _ ≤ (p + 1) * p ^ e * p := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- A linear loss in the even count up to the paid scale. Subtraction is natural. -/
theorem linear_envelope {M z : ℕ} (paid : Paid M) (pos : 0 < z)
    (bad : ¬ReachesOne z) (j : ℕ) :
    (2 * M + 2 - evens j z) * 2 ^ j ≤ 2 * (z + 1) * 3 ^ shortcutOddCount j z := by
  let o := shortcutOddCount j z
  let e := evens j z
  have aux : (2 * M + 2 - e) * (2 * M + 2) ^ e ≤ (2 * M + 2) * (2 * M + 1) ^ e :=
    bernoulli (2 * M + 1) e
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2 * M + 2) ^ e)
  calc
    _ = ((2 * M + 2 - e) * (2 * M + 2) ^ e) * 2 ^ j := by dsimp [e]; ring
    _ ≤ ((2 * M + 2) * (2 * M + 1) ^ e) * 2 ^ j := Nat.mul_le_mul_right _ aux
    _ = 2 * ((M + 1) * 2 ^ j * (2 * M + 1) ^ e) := by ring
    _ ≤ 2 * ((z + 1) * 3 ^ o * (2 * M + 2) ^ e) := Nat.mul_le_mul_left _ (envelope paid pos bad j)
    _ = _ := by dsimp [o]; ring

/-- A constant coefficient gain suffices when the paid interval scales with z. -/
theorem reaches_of_fixed_gain {M z D j : ℕ} (paid : Paid M) (pos : 0 < z)
    (scale : z + 1 ≤ D * M) (window : evens j z ≤ M + 1)
    (gain : 2 * D * 3 ^ shortcutOddCount j z ≤ 2 ^ j) : ReachesOne z := by
  by_contra bad
  have h := linear_envelope paid pos bad j
  have a : M * 2 ^ j < (2 * M + 2 - evens j z) * 2 ^ j :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have b : 2 * (z + 1) * 3 ^ shortcutOddCount j z ≤ M * 2 ^ j := calc
    _ ≤ 2 * (D * M) * 3 ^ shortcutOddCount j z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale)
    _ = M * (2 * D * 3 ^ shortcutOddCount j z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ gain
  exact a.not_ge (h.trans b)

/-- The successful side may supply its hit at any clock k. No clock on z
    is assumed to reach a known state. -/
theorem reaches_of_unequal_clocks {M z y C j k : ℕ} (paid : Paid M) (pos : 0 < z)
    (scale : z + 1 ≤ C * y) (hit : shortcutStep^[k] y = 1)
    (gap : 2 * C * 2 ^ k * 3 ^ shortcutOddCount j z <
      (2 * M + 2 - evens j z) * 2 ^ j * 3 ^ shortcutOddCount k y) : ReachesOne z := by
  have small := shortcutSlope_mul_le_shortcutIterate k y
  rw [shortcutSlope_eq_three_pow, hit, mul_one] at small
  by_contra bad
  apply gap.not_ge
  calc
    _ ≤ 2 * (z + 1) * 3 ^ shortcutOddCount j z * 3 ^ shortcutOddCount k y :=
      Nat.mul_le_mul_right _ (linear_envelope paid pos bad j)
    _ ≤ 2 * (C * y) * 3 ^ shortcutOddCount j z * 3 ^ shortcutOddCount k y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale))
    _ = 2 * C * (3 ^ shortcutOddCount k y * y) * 3 ^ shortcutOddCount j z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)

#print axioms envelope
#print axioms reaches_of_crossing
#print axioms linear_envelope
#print axioms reaches_of_fixed_gain
#print axioms reaches_of_unequal_clocks

end CollatzConjecture.ShiftedEvenFloor
