import Mathlib

/-!
# Infinite Sturmian survivors `d = 3` and `d = 5` of the part-14 backward rounding test

Clock: `θ j = fract (j (2 - α))`, letter `b θ = 1` if `1 - α ≤ θ`, else `2`.
For a value function `D` on `[0,1)`, put `η j = 2^(b θ_{j+1}) D(θ_{j+1}) - 3 D(θ_j)`.

* `D₃`: `3, 4, 5` on `[0,α), [α,2α), [2α,1)`; needs only `1/3 < α < 1/2`.
* `D₅`: `5, 6, 7, 8, 9` on `[0,3α-1), [3α-1,α), [α,4α-1), [4α-1,2α), [2α,1)`; needs `2/5 < α < 1/2`.

For every `j : ℤ`: `D(θ 0) = d₀`, `η j ∈ {-1, 0, 1}`, and if `b θ_{j+1} = 1` then
`η j * η (j+1) ≠ -1`.  With `α = 2 - log₂ 3` the hypotheses hold (`2^3 < 3^2`, `3^5 < 2^8`), so
`3` and `5` pass the local rounding/collision test at every window (n-b88e0acb89).
-/

namespace CollatzConjecture.SturmianSurvivors35

noncomputable section

def th (α : ℝ) (j : ℤ) : ℝ := Int.fract (j * (2 - α))

def b (α θ : ℝ) : ℕ := if 1 - α ≤ θ then 1 else 2

def D3 (α θ : ℝ) : ℕ := if θ < α then 3 else if θ < 2 * α then 4 else 5

def D5 (α θ : ℝ) : ℕ :=
  if θ < 3 * α - 1 then 5 else if θ < α then 6 else if θ < 4 * α - 1 then 7
  else if θ < 2 * α then 8 else 9

def eta (D : ℝ → ℝ → ℕ) (α : ℝ) (j : ℤ) : ℤ :=
  (2 : ℤ) ^ b α (th α (j + 1)) * (D α (th α (j + 1)) : ℤ) - 3 * (D α (th α j) : ℤ)

/-- One clock step on `[0,1)`. -/
def nx (α θ : ℝ) : ℝ := if α ≤ θ then θ - α else θ - α + 1

theorem th_mem (α : ℝ) (j : ℤ) : 0 ≤ th α j ∧ th α j < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem th_succ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (j : ℤ) :
    th α (j + 1) = nx α (th α j) := by
  obtain ⟨h0, h1⟩ := th_mem α j
  have hx : ((j + 1 : ℤ) : ℝ) * (2 - α) = (th α j + (2 - α)) + (⌊(j : ℝ) * (2 - α)⌋ : ℤ) := by
    unfold th; rw [← Int.self_sub_floor]; push_cast; ring
  unfold th at *
  rw [hx, Int.fract_add_intCast]
  set t := Int.fract ((j : ℝ) * (2 - α))
  unfold nx
  rw [Int.fract_eq_iff]
  split_ifs with h
  · refine ⟨by linarith, by linarith, 2, by push_cast; ring⟩
  · refine ⟨by linarith, by linarith, 1, by push_cast; ring⟩

theorem nx_mem {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    0 ≤ nx α θ ∧ nx α θ < 1 := by
  unfold nx; split_ifs <;> constructor <;> linarith

/-- The local value of `η` at clock position `θ`. -/
def f (D : ℝ → ℝ → ℕ) (α θ : ℝ) : ℤ :=
  (2 : ℤ) ^ b α (nx α θ) * (D α (nx α θ) : ℤ) - 3 * (D α θ : ℤ)

theorem eta_eq (D : ℝ → ℝ → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℤ) :
    eta D α j = f D α (th α j) := by
  unfold eta f; rw [th_succ α hα0 hα1]

/-! ## `d₀ = 3` -/

theorem f3_mem {α θ : ℝ} (ha : 1 / 3 < α) (hb : α < 1 / 2) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    f D3 α θ = -1 ∨ f D3 α θ = 0 ∨ f D3 α θ = 1 := by
  unfold f D3 b nx
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

theorem f3_coll {α θ : ℝ} (ha : 1 / 3 < α) (hb : α < 1 / 2) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hb1 : b α (nx α θ) = 1) : f D3 α θ * f D3 α (nx α θ) ≠ -1 := by
  revert hb1
  unfold f D3 b nx
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith) | (intro h; norm_num at h)

theorem survivor3 {α : ℝ} (ha : 1 / 3 < α) (hb : α < 1 / 2) :
    D3 α (th α 0) = 3 ∧
    (∀ j, eta D3 α j = -1 ∨ eta D3 α j = 0 ∨ eta D3 α j = 1) ∧
    (∀ j, b α (th α (j + 1)) = 1 → eta D3 α j * eta D3 α (j + 1) ≠ -1) := by
  have h0 : 0 < α := by linarith
  have h1 : α < 1 := by linarith
  refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
  · simp [th, D3, h0]
  · obtain ⟨a, c⟩ := th_mem α j
    rw [eta_eq D3 h0 h1]; exact f3_mem ha hb a c
  · obtain ⟨a, c⟩ := th_mem α j
    rw [eta_eq D3 h0 h1, eta_eq D3 h0 h1, th_succ α h0 h1]
    rw [th_succ α h0 h1] at hj
    exact f3_coll ha hb a c hj

/-! ## `d₀ = 5` -/

set_option maxHeartbeats 1000000 in
theorem f5_mem {α θ : ℝ} (ha : 2 / 5 < α) (hb : α < 1 / 2) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    f D5 α θ = -1 ∨ f D5 α θ = 0 ∨ f D5 α θ = 1 := by
  unfold f D5 b nx
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

set_option maxHeartbeats 4000000 in
theorem f5_coll {α θ : ℝ} (ha : 2 / 5 < α) (hb : α < 1 / 2) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hb1 : b α (nx α θ) = 1) : f D5 α θ * f D5 α (nx α θ) ≠ -1 := by
  revert hb1
  unfold f D5 b nx
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith) | (intro h; norm_num at h)

theorem survivor5 {α : ℝ} (ha : 2 / 5 < α) (hb : α < 1 / 2) :
    D5 α (th α 0) = 5 ∧
    (∀ j, eta D5 α j = -1 ∨ eta D5 α j = 0 ∨ eta D5 α j = 1) ∧
    (∀ j, b α (th α (j + 1)) = 1 → eta D5 α j * eta D5 α (j + 1) ≠ -1) := by
  have h0 : 0 < α := by linarith
  have h1 : α < 1 := by linarith
  refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
  · simp [th, D5]; intro h; linarith
  · obtain ⟨a, c⟩ := th_mem α j
    rw [eta_eq D5 h0 h1]; exact f5_mem ha hb a c
  · obtain ⟨a, c⟩ := th_mem α j
    rw [eta_eq D5 h0 h1, eta_eq D5 h0 h1, th_succ α h0 h1]
    rw [th_succ α h0 h1] at hj
    exact f5_coll ha hb a c hj

end

end CollatzConjecture.SturmianSurvivors35
