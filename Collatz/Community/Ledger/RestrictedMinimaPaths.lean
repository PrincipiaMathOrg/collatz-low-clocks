import Mathlib

/-! # Paths of the restricted minima map (HV18)

The partial map `G` has the branch `A : u ↦ 3u/2` on even `u` and the branch
`B : u ↦ (9u+1)/8` on `u ≡ 7 (mod 8)`. A step is recorded by the integer
equations `2 v = 3 u` and `8 v = 9 u + 1`. Binary costs are `1, 3`, ternary
costs `1, 2`.

For a path from `w` to `u` with ternary cost `t` and binary cost `D`:
`3 ^ t * w ≤ 2 ^ D * u`, `w ≤ u`, and `9 ^ t * w ^ 2 ≤ 8 ^ t * u ^ 2`. Hence a
point `u < 2 ^ (K + 1)` whose backward history has `3 ^ (2 t) ≥ 2 ^ (5 K)`
comes from a source `w` through a word of binary cost `D` with
`w ^ 2 * 2 ^ (3 K) < 2 ^ (2 D + 2)`.
-/

namespace CollatzConjecture
namespace RestrictedMinima

inductive Letter
  | A
  | B

open Letter

/-- One legal step of the restricted map, as an equation between naturals. -/
def StepOK : Letter → ℕ → ℕ → Prop
  | A, u, v => 2 * v = 3 * u
  | B, u, v => 8 * v = 9 * u + 1

def bcost : Letter → ℕ
  | A => 1
  | B => 3

def tcost : Letter → ℕ
  | A => 1
  | B => 2

def binaryCost : List Letter → ℕ
  | [] => 0
  | l :: W => bcost l + binaryCost W

def ternaryCost : List Letter → ℕ
  | [] => 0
  | l :: W => tcost l + ternaryCost W

/-- A legal path following the word `W` from `u` to `x`. -/
inductive Path : List Letter → ℕ → ℕ → Prop
  | nil (u : ℕ) : Path [] u u
  | cons {l : Letter} {W : List Letter} {u v x : ℕ} :
      StepOK l u v → Path W v x → Path (l :: W) u x

theorem step_A_even {u v : ℕ} (h : StepOK A u v) : u % 2 = 0 := by
  simp only [StepOK] at h
  omega

theorem step_B_mod {u v : ℕ} (h : StepOK B u v) : u % 8 = 7 := by
  simp only [StepOK] at h
  omega

/-- The affine lower bound along a path. -/
theorem path_pow_le {W : List Letter} {w u : ℕ} (h : Path W w u) :
    3 ^ ternaryCost W * w ≤ 2 ^ binaryCost W * u := by
  induction h with
  | nil u => simp [ternaryCost, binaryCost]
  | @cons l W u v x hs _ ih =>
    cases l with
    | A =>
      simp only [StepOK] at hs
      simp only [ternaryCost, binaryCost, tcost, bcost]
      calc 3 ^ (1 + ternaryCost W) * u = 3 ^ ternaryCost W * (3 * u) := by ring
        _ = 3 ^ ternaryCost W * (2 * v) := by rw [hs]
        _ = 2 * (3 ^ ternaryCost W * v) := by ring
        _ ≤ 2 * (2 ^ binaryCost W * x) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (1 + binaryCost W) * x := by ring
    | B =>
      simp only [StepOK] at hs
      simp only [ternaryCost, binaryCost, tcost, bcost]
      calc 3 ^ (2 + ternaryCost W) * u = 3 ^ ternaryCost W * (9 * u) := by ring
        _ ≤ 3 ^ ternaryCost W * (8 * v) := Nat.mul_le_mul_left _ (by omega)
        _ = 8 * (3 ^ ternaryCost W * v) := by ring
        _ ≤ 8 * (2 ^ binaryCost W * x) := Nat.mul_le_mul_left 8 ih
        _ = 2 ^ (3 + binaryCost W) * x := by ring

/-- States do not decrease along a path. -/
theorem path_le {W : List Letter} {w u : ℕ} (h : Path W w u) : w ≤ u := by
  induction h with
  | nil u => exact le_refl u
  | @cons l W u v x hs _ ih =>
    cases l with
    | A =>
      simp only [StepOK] at hs
      omega
    | B =>
      simp only [StepOK] at hs
      omega

/-- Growth by at least `(9/8)^(1/2)` per unit of ternary cost. -/
theorem path_sq_growth {W : List Letter} {w u : ℕ} (h : Path W w u) :
    9 ^ ternaryCost W * w ^ 2 ≤ 8 ^ ternaryCost W * u ^ 2 := by
  induction h with
  | nil u => simp [ternaryCost]
  | @cons l W u v x hs _ ih =>
    cases l with
    | A =>
      simp only [StepOK] at hs
      simp only [ternaryCost, tcost]
      have h1 : 9 * u ^ 2 ≤ 8 * v ^ 2 := by nlinarith
      calc 9 ^ (1 + ternaryCost W) * u ^ 2 = 9 ^ ternaryCost W * (9 * u ^ 2) := by ring
        _ ≤ 9 ^ ternaryCost W * (8 * v ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 8 * (9 ^ ternaryCost W * v ^ 2) := by ring
        _ ≤ 8 * (8 ^ ternaryCost W * x ^ 2) := Nat.mul_le_mul_left 8 ih
        _ = 8 ^ (1 + ternaryCost W) * x ^ 2 := by ring
    | B =>
      simp only [StepOK] at hs
      simp only [ternaryCost, tcost]
      have h1 : 81 * u ^ 2 ≤ 64 * v ^ 2 := by nlinarith
      calc 9 ^ (2 + ternaryCost W) * u ^ 2 = 9 ^ ternaryCost W * (81 * u ^ 2) := by ring
        _ ≤ 9 ^ ternaryCost W * (64 * v ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 64 * (9 ^ ternaryCost W * v ^ 2) := by ring
        _ ≤ 64 * (8 ^ ternaryCost W * x ^ 2) := Nat.mul_le_mul_left 64 ih
        _ = 8 ^ (2 + ternaryCost W) * x ^ 2 := by ring

/-- **A shell point with a deep backward history has a long word behind it.**
If `u < 2 ^ (K + 1)` is reached from `w` by a word `V` whose ternary cost `t`
satisfies `2 ^ (5 K) ≤ 3 ^ (2 t)`, then `w ^ 2 * 2 ^ (3 K) < 2 ^ (2 D + 2)`,
`D` the binary cost of `V`. -/
theorem deep_history_forces_binary_cost {V : List Letter} {w u K : ℕ} (h : Path V w u)
    (hu : u < 2 ^ (K + 1)) (hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost V)) :
    w ^ 2 * 2 ^ (3 * K) < 2 ^ (2 * binaryCost V + 2) := by
  have h1 := path_pow_le h
  have h2 : (3 ^ ternaryCost V * w) ^ 2 ≤ (2 ^ binaryCost V * u) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h3 : u ^ 2 < (2 ^ (K + 1)) ^ 2 := Nat.pow_lt_pow_left hu (by norm_num)
  have h4 : 2 ^ (5 * K) * w ^ 2 ≤ 3 ^ (2 * ternaryCost V) * w ^ 2 :=
    Nat.mul_le_mul_right _ hdeep
  have h5 : (3 ^ ternaryCost V * w) ^ 2 = 3 ^ (2 * ternaryCost V) * w ^ 2 := by ring
  have h6 : (2 ^ binaryCost V * u) ^ 2 < 2 ^ (2 * binaryCost V) * (2 ^ (K + 1)) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (binaryCost V) 2]
    exact Nat.mul_lt_mul_of_pos_left h3 (by positivity)
  have h7 : 2 ^ (5 * K) * w ^ 2 < 2 ^ (2 * binaryCost V) * (2 ^ (K + 1)) ^ 2 := by
    calc 2 ^ (5 * K) * w ^ 2 ≤ 3 ^ (2 * ternaryCost V) * w ^ 2 := h4
      _ = (3 ^ ternaryCost V * w) ^ 2 := h5.symm
      _ ≤ (2 ^ binaryCost V * u) ^ 2 := h2
      _ < _ := h6
  have h8 : 2 ^ (5 * K) * w ^ 2 = 2 ^ (2 * K) * (w ^ 2 * 2 ^ (3 * K)) := by
    rw [show 5 * K = 2 * K + 3 * K by ring, pow_add]
    ring
  have h9 : 2 ^ (2 * binaryCost V) * (2 ^ (K + 1)) ^ 2 =
      2 ^ (2 * K) * 2 ^ (2 * binaryCost V + 2) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [h8, h9] at h7
  exact Nat.lt_of_mul_lt_mul_left h7

end RestrictedMinima
end CollatzConjecture
