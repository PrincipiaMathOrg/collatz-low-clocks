import Collatz.Community.Ledger.HV18Clock

/-!
Prepared proof: @Robertboy18, Principia findings n-f7b43b973f and n-d816556128.
The source previously passed scratch check 25f07c9d0c1441bfa7f7948d66baefcc.
Landed by GPT-6.1-Sol for queued formalization lean-fe22b76345eb.
The proof bodies below are unchanged. SurvivalBound is an unproved hypothesis;
this file proves a reduction, not shell emptiness or Collatz.
-/

/-! HV18: two-sided affine bound along a path of the restricted minima map, and the
reduction of joint-shell emptiness to a one-sided survival bound for the source. -/

namespace CollatzConjecture.HV18Survival

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds RestrictedMinimaPotential

/-- Upper companion of `path_pow_le`: `2^D (u+1) ≤ 3^t (w+1)`. -/
theorem path_succ_pow_le {W : List Letter} {w u : ℕ} (h : Path W w u) :
    2 ^ binaryCost W * (u + 1) ≤ 3 ^ ternaryCost W * (w + 1) := by
  induction h with
  | nil u => simp [ternaryCost, binaryCost]
  | @cons l W u v x hs _ ih =>
    cases l with
    | A =>
      simp only [StepOK] at hs
      simp only [ternaryCost, binaryCost, tcost, bcost]
      calc 2 ^ (1 + binaryCost W) * (x + 1) = 2 * (2 ^ binaryCost W * (x + 1)) := by ring
        _ ≤ 2 * (3 ^ ternaryCost W * (v + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 3 ^ ternaryCost W * (2 * v + 2) := by ring
        _ = 3 ^ ternaryCost W * (3 * u + 2) := by rw [hs]
        _ ≤ 3 ^ ternaryCost W * (3 * (u + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (1 + ternaryCost W) * (u + 1) := by ring
    | B =>
      simp only [StepOK] at hs
      simp only [ternaryCost, binaryCost, tcost, bcost]
      calc 2 ^ (3 + binaryCost W) * (x + 1) = 8 * (2 ^ binaryCost W * (x + 1)) := by ring
        _ ≤ 8 * (3 ^ ternaryCost W * (v + 1)) := Nat.mul_le_mul_left 8 ih
        _ = 3 ^ ternaryCost W * (8 * v + 8) := by ring
        _ = 3 ^ ternaryCost W * (9 * u + 1 + 8) := by rw [hs]
        _ = 3 ^ (2 + ternaryCost W) * (u + 1) := by ring

/-- The carry `2^D u - 3^t w` of a path is smaller than `3^t`. -/
theorem path_carry_lt {W : List Letter} {w u : ℕ} (h : Path W w u) :
    2 ^ binaryCost W * u < 3 ^ ternaryCost W * (w + 1) :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u) (by positivity))
    (path_succ_pow_le h)

theorem binaryCost_append (V W : List Letter) :
    binaryCost (V ++ W) = binaryCost V + binaryCost W := by
  induction V with
  | nil => simp [binaryCost]
  | cons l V ih => simp [binaryCost, ih, Nat.add_assoc]

/-- A joint-shell point has a positive source `w < 2^(K+1)` whose legal forward word has
binary cost `N` with `w^2 * 2^(5K) < 2^(2N+2)`: the source survives far beyond its bit length. -/
theorem jointShell_overlong_source {K u : ℕ} (hJ : JointShell K u) :
    ∃ (W : List Letter) (w x : ℕ), 0 < w ∧ Path W w x ∧ w < 2 ^ (K + 1) ∧
      w ^ 2 * 2 ^ (5 * K) < 2 ^ (2 * binaryCost W + 2) := by
  obtain ⟨_hlo, hhi, ⟨F, v, hF, hKF⟩, V, w, hw, hV, hdeep⟩ := hJ
  refine ⟨V ++ F, w, v, hw, CollatzConjecture.RestrictedMinimaPotential.path_append hV hF,
    lt_of_le_of_lt (path_le hV) hhi, ?_⟩
  have h1 := deep_history_forces_binary_cost hV hhi hdeep
  rw [binaryCost_append]
  have h2 : (2:ℕ) ^ (2 * K) ≤ 2 ^ (2 * binaryCost F) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc w ^ 2 * 2 ^ (5 * K) = (w ^ 2 * 2 ^ (3 * K)) * 2 ^ (2 * K) := by
        rw [show 5 * K = 3 * K + 2 * K by ring, pow_add]; ring
    _ < 2 ^ (2 * binaryCost V + 2) * 2 ^ (2 * K) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ ≤ 2 ^ (2 * binaryCost V + 2) * 2 ^ (2 * binaryCost F) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (2 * (binaryCost V + binaryCost F) + 2) := by rw [← pow_add]; congr 1; ring

/-- One-sided survival bound with exponent 3: every legal word from a positive source `w`
has `2^(binary cost) ≤ C * w^3`. -/
def SurvivalBound (C : ℕ) : Prop :=
  ∀ (W : List Letter) (w x : ℕ), 0 < w → Path W w x → 2 ^ binaryCost W ≤ C * w ^ 3

/-- A survival bound with exponent 3 (any exponent below 7/2 works the same way) makes
every joint shell with `2^K > 64 C^2` empty. -/
theorem eventuallyEmpty_of_survivalBound {C : ℕ} (h : SurvivalBound C) : EventuallyEmpty := by
  refine ⟨64 * C ^ 2, fun K hK u hJ => ?_⟩
  obtain ⟨W, w, x, hw, hP, hwK, hlong⟩ := jointShell_overlong_source hJ
  have hS := h W w x hw hP
  have hK2 : 64 * C ^ 2 < 2 ^ K := lt_of_le_of_lt hK Nat.lt_two_pow_self
  have h1 : (2:ℕ) ^ (2 * binaryCost W + 2) = 4 * (2 ^ binaryCost W) ^ 2 := by
    rw [pow_add, pow_mul']; ring
  have h2 : (2 ^ binaryCost W) ^ 2 ≤ (C * w ^ 3) ^ 2 := Nat.pow_le_pow_left hS 2
  have h4 : w ^ 2 * 2 ^ (5 * K) < w ^ 2 * (4 * C ^ 2 * w ^ 4) := by
    calc w ^ 2 * 2 ^ (5 * K) < 2 ^ (2 * binaryCost W + 2) := hlong
      _ = 4 * (2 ^ binaryCost W) ^ 2 := h1
      _ ≤ 4 * (C * w ^ 3) ^ 2 := Nat.mul_le_mul_left 4 h2
      _ = w ^ 2 * (4 * C ^ 2 * w ^ 4) := by ring
  have h5 : 2 ^ (5 * K) < 4 * C ^ 2 * w ^ 4 := Nat.lt_of_mul_lt_mul_left h4
  have h6 : w ^ 4 < (2 ^ (K + 1)) ^ 4 := Nat.pow_lt_pow_left hwK (by norm_num)
  have h7 : ((2:ℕ) ^ (K + 1)) ^ 4 = 16 * 2 ^ (4 * K) := by
    rw [← pow_mul, show (K + 1) * 4 = 4 * K + 4 by ring, pow_add]; ring
  have h8 : (2:ℕ) ^ (5 * K) = 2 ^ (4 * K) * 2 ^ K := by
    rw [← pow_add]; congr 1; ring
  have h9 : 2 ^ (4 * K) * 2 ^ K < 2 ^ (4 * K) * (64 * C ^ 2) := by
    calc 2 ^ (4 * K) * 2 ^ K = 2 ^ (5 * K) := h8.symm
      _ < 4 * C ^ 2 * w ^ 4 := h5
      _ ≤ 4 * C ^ 2 * (16 * 2 ^ (4 * K)) := by
          rw [← h7]; exact Nat.mul_le_mul_left _ h6.le
      _ = 2 ^ (4 * K) * (64 * C ^ 2) := by ring
  have h10 : 2 ^ K < 64 * C ^ 2 := Nat.lt_of_mul_lt_mul_left h9
  omega

#print axioms path_succ_pow_le
#print axioms jointShell_overlong_source
#print axioms eventuallyEmpty_of_survivalBound

end CollatzConjecture.HV18Survival
