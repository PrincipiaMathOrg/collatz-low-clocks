import Mathlib

/- Paired horizon obstruction, staged affine/rank core
(part lean-635d9bb055be; ranks as in note n-e9de91fdee).

The two arms are `S_i(x) = 9^i * x + 2 * i`.  This file lands only
the elementary core: the arm difference/order/congruence algebra,
the exact characterization of the charge
`Phi = 1 iff 4 ∤ input or input ≡ 40 [ZMOD 64]`
(equivalently `Phi = 0 iff 4 ∣ input and input ≢ 40 [ZMOD 64]`),
and monotonicity of the first rank component
`oddCount + 2 * i + Phi` in the arm index.

NOT established here: the paired-drop obstruction itself (fixed
N = 16 shell or cofinal N), the companion CRT existence, the
D = 4 criterion, raw source merger exclusion, and any transfer to
noDivergentOrbit / noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PairedHorizonCore

/-- The paired arm map `S_i(x) = 9^i * x + 2 * i` on integers. -/
def arm (i : ℕ) (x : ℤ) : ℤ := 9 ^ i * x + 2 * i

theorem arm_zero (x : ℤ) : arm 0 x = x := by
  simp [arm]

/-- Arm difference: `S_i(x) - S_i(y) = 9^i * (x - y)`. -/
theorem arm_sub_arm (i : ℕ) (x y : ℤ) :
    arm i x - arm i y = 9 ^ i * (x - y) := by
  simp only [arm]; ring

/-- Each arm is strictly monotone. -/
theorem arm_strictMono (i : ℕ) : StrictMono (arm i) := by
  intro x y hxy
  have h9 : (0 : ℤ) < 9 ^ i := by positivity
  have h := arm_sub_arm i y x
  have hpos : 0 < 9 ^ i * (y - x) :=
    mul_pos h9 (by omega)
  omega

/-- Each arm is injective. -/
theorem arm_injective (i : ℕ) : Function.Injective (arm i) :=
  (arm_strictMono i).injective

/-- Arm congruence: `S_i(x) ≡ 2 * i [ZMOD 9^i]`. -/
theorem arm_modEq (i : ℕ) (x : ℤ) :
    arm i x ≡ 2 * i [ZMOD 9 ^ i] := by
  unfold arm
  have hdvd : (9 : ℤ) ^ i ∣ (9 : ℤ) ^ i * x := ⟨x, by ring⟩
  simpa using Int.ModEq.add_right (2 * (i : ℤ)) (Int.modEq_zero_iff_dvd.mpr hdvd)

/-- Successive arms: `S_{i+1}(x) = 9 * S_i(x) - 16 * i + 2`. -/
theorem arm_succ (i : ℕ) (x : ℤ) :
    arm (i + 1) x = 9 * arm i x - 16 * i + 2 := by
  simp only [arm]
  rw [pow_succ]
  push_cast
  ring

/-- The paired arms at the same index differ by the input gap
scaled by `9^i`; in particular distinct inputs stay distinct and
the gap grows in absolute value with `i`. -/
theorem arm_gap_grows {i : ℕ} {x y : ℤ} (hxy : x ≠ y) :
    |x - y| ≤ |arm i x - arm i y| := by
  rw [arm_sub_arm, abs_mul]
  have h9 : (1 : ℤ) ≤ |(9 : ℤ) ^ i| := by
    rw [abs_pow]
    exact one_le_pow₀ (by norm_num)
  calc |x - y| = 1 * |x - y| := by ring
    _ ≤ |(9 : ℤ) ^ i| * |x - y| :=
        mul_le_mul_of_nonneg_right h9 (abs_nonneg _)

/-- The rank charge `Phi`: `1` iff `4 ∤ input` or
`input ≡ 40 [ZMOD 64]`, else `0`. -/
def phi (input : ℤ) : ℤ :=
  if (¬ (4 ∣ input)) ∨ input ≡ 40 [ZMOD 64] then 1 else 0

theorem phi_eq_one_iff {input : ℤ} :
    phi input = 1 ↔ (¬ (4 ∣ input)) ∨ input ≡ 40 [ZMOD 64] := by
  unfold phi
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- Exact zero characterization: `Phi = 0` iff `4 ∣ input` and
`input ≢ 40 [ZMOD 64]`.  Note `40 [ZMOD 64]` inputs are divisible
by `4`, so the two clauses of the definition overlap exactly on
that class, where `Phi = 1`. -/
theorem phi_eq_zero_iff {input : ℤ} :
    phi input = 0 ↔ (4 ∣ input) ∧ ¬ (input ≡ 40 [ZMOD 64]) := by
  constructor
  · intro h0
    constructor
    · by_contra h4
      have h1 : phi input = 1 := phi_eq_one_iff.mpr (Or.inl h4)
      omega
    · intro h40
      have h1 : phi input = 1 := phi_eq_one_iff.mpr (Or.inr h40)
      omega
  · rintro ⟨h4, h40⟩
    rcases (by unfold phi; split_ifs; exact Or.inr rfl; exact Or.inl rfl : phi input = 0 ∨ phi input = 1) with h0 | h1
    · exact h0
    · rw [phi_eq_one_iff] at h1
      rcases h1 with hn | h40'
      · exact absurd h4 hn
      · exact absurd h40' h40

theorem phi_mem (input : ℤ) : phi input = 0 ∨ phi input = 1 := by
  unfold phi
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- First rank component `oddCount + 2 * i + Phi` is strictly
increasing in the arm index `i` at fixed odd count and input. -/
theorem rank_charge_strictMono (oddCount input : ℤ) :
    StrictMono (fun i : ℕ => oddCount + 2 * i + phi input) := by
  intro i j hij
  simp only
  have : (i : ℤ) < j := by exact_mod_cast hij
  omega

/-- A paired drop needs the target first rank component strictly
below the source one on each arm; hence at equal odd count and
charge the target arm index must be strictly smaller. -/
theorem arm_index_lt_of_rank_lt {oddCount input : ℤ} {i j : ℕ}
    (h : oddCount + 2 * j + phi input < oddCount + 2 * i + phi input) :
    j < i := by
  by_contra hle
  push_neg at hle
  have hji : (i : ℤ) ≤ j := by exact_mod_cast hle
  omega

end CollatzConjecture.PairedHorizonCore
