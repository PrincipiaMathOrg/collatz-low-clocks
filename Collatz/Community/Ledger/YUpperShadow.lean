import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Y-branch upper shadow `U = 152 b - 2187 a`: action of the six letters (n-e8b792d7bb)

For the Y-branch letters on affine pairs `(a, b)`:
H `(a/2, b/2)`, D `(2a, 2b)`, O `((3a+1)/2, 3b/2)`, I `((2a-1)/3, 2b/3)`,
A `(4a+1, 4b)`, J `((a-1)/4, b/4)`, the quantity `U a b = 152 b - 2187 a` transforms by
`U/2`, `2U`, `(3U - 2187)/2`, `(2U + 2187)/3`, `4U - 2187`, `(U + 2187)/4`.
Hence `U ≥ 0` is kept by H, D, I, J, by O when `U ≥ 729`, and by A when `U ≥ 547`.
This is the exact move algebra behind the bound `a/b ≤ 152/2187`.
-/

namespace CollatzConjecture.YUpperShadow

/-- The upper shadow. -/
def U (a b : ℤ) : ℤ := 152 * b - 2187 * a

theorem H_step {a b : ℤ} (ha : 2 ∣ a) (hb : 2 ∣ b) : U (a / 2) (b / 2) * 2 = U a b := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
  simp only [U, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]; ring

theorem D_step (a b : ℤ) : U (2 * a) (2 * b) = 2 * U a b := by
  simp only [U]; ring

theorem O_step {a b : ℤ} (ha : 2 ∣ 3 * a + 1) (hb : 2 ∣ b) :
    2 * U ((3 * a + 1) / 2) (3 * b / 2) = 3 * U a b - 2187 := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, rfl⟩ := hb
  rw [hx, show 3 * (2 * y) = 2 * (3 * y) by ring]
  simp only [U, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  linarith

/-- O in the form of the task: `a` odd. -/
theorem O_step_odd {a b : ℤ} (ha : Odd a) (hb : 2 ∣ b) :
    2 * U ((3 * a + 1) / 2) (3 * b / 2) = 3 * U a b - 2187 :=
  O_step (by obtain ⟨k, rfl⟩ := ha; exact ⟨3 * k + 2, by ring⟩) hb

theorem I_step {a b : ℤ} (ha : 3 ∣ 2 * a - 1) (hb : 3 ∣ b) :
    3 * U ((2 * a - 1) / 3) (2 * b / 3) = 2 * U a b + 2187 := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, rfl⟩ := hb
  rw [hx, show 2 * (3 * y) = 3 * (2 * y) by ring]
  simp only [U, Int.mul_ediv_cancel_left _ (by norm_num : (3:ℤ) ≠ 0)]
  linarith

theorem A_step (a b : ℤ) : U (4 * a + 1) (4 * b) = 4 * U a b - 2187 := by
  simp only [U]; ring

theorem J_step {a b : ℤ} (ha : 4 ∣ a - 1) (hb : 4 ∣ b) :
    4 * U ((a - 1) / 4) (b / 4) = U a b + 2187 := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, rfl⟩ := hb
  rw [hx]
  simp only [U, Int.mul_ediv_cancel_left _ (by norm_num : (4:ℤ) ≠ 0)]
  linarith

theorem H_nonneg {a b : ℤ} (ha : 2 ∣ a) (hb : 2 ∣ b) (h : 0 ≤ U a b) :
    0 ≤ U (a / 2) (b / 2) := by
  have := H_step ha hb; linarith

theorem D_nonneg (a b : ℤ) (h : 0 ≤ U a b) : 0 ≤ U (2 * a) (2 * b) := by
  rw [D_step]; linarith

theorem I_nonneg {a b : ℤ} (ha : 3 ∣ 2 * a - 1) (hb : 3 ∣ b) (h : 0 ≤ U a b) :
    0 ≤ U ((2 * a - 1) / 3) (2 * b / 3) := by
  have := I_step ha hb; linarith

theorem J_nonneg {a b : ℤ} (ha : 4 ∣ a - 1) (hb : 4 ∣ b) (h : 0 ≤ U a b) :
    0 ≤ U ((a - 1) / 4) (b / 4) := by
  have := J_step ha hb; linarith

theorem O_nonneg {a b : ℤ} (ha : 2 ∣ 3 * a + 1) (hb : 2 ∣ b) (h : 729 ≤ U a b) :
    0 ≤ U ((3 * a + 1) / 2) (3 * b / 2) := by
  have := O_step ha hb; linarith

theorem O_nonneg_odd {a b : ℤ} (ha : Odd a) (hb : 2 ∣ b) (h : 729 ≤ U a b) :
    0 ≤ U ((3 * a + 1) / 2) (3 * b / 2) := by
  have := O_step_odd ha hb; linarith

theorem A_nonneg (a b : ℤ) (h : 547 ≤ U a b) : 0 ≤ U (4 * a + 1) (4 * b) := by
  rw [A_step]; linarith

end CollatzConjecture.YUpperShadow
