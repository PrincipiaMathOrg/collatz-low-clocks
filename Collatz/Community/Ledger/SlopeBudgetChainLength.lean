import Mathlib.Tactic.Ring

/- Slope-budget chain length, formalizing lean-d92b6a99fbb5
   (tcejvan19): a valuation starting at least 235, dropping by at most
   `r` per successor step, needs at least `ceil(235 / r)` steps to reach
   zero.  The concrete successor chain and its per-step drop bound are
   explicit hypotheses; this module proves only the budget arithmetic.
   It does not discharge either callback or prove Collatz. -/
namespace CollatzConjecture.SlopeBudgetChainLength

/-- Integer ceiling of `235 / r`, for positive `r`. -/
def ceil235 (r : ℕ) : ℕ := (235 + r - 1) / r

/-- Telescoping budget bound: if `v 0 ≥ B`, `v n = 0`, and every step
drops by at most `r` (`v i ≤ v (i+1) + r`), then `B ≤ n * r`. -/
theorem budget_le {B r n : ℕ} {v : ℕ → ℕ}
    (start : B ≤ v 0) (finish : v n = 0)
    (drop : ∀ i, i < n → v i ≤ v (i + 1) + r) :
    B ≤ n * r := by
  have tele : ∀ m, m ≤ n → v 0 ≤ v m + m * r := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := drop m hm
        have expand : (m + 1) * r = m * r + r := by ring
        rw [expand]
        omega
  have h := tele n le_rfl
  omega

/-- The ceiling form at budget 235. -/
theorem ceil235_le {r n : ℕ} (hr : 0 < r) (h : 235 ≤ n * r) :
    ceil235 r ≤ n := by
  by_contra hlt
  push Not at hlt
  have hq : ceil235 r * r ≤ 235 + r - 1 :=
    Nat.div_mul_le_self _ _
  have hsucc : (n + 1) * r ≤ ceil235 r * r :=
    Nat.mul_le_mul_right r hlt
  have expand : (n + 1) * r = n * r + r := by ring
  rw [expand] at hsucc
  omega

/-- Main statement: a successor chain whose valuation starts at least
235, reaches 0 in `n` steps, and drops by at most `r > 0` per step has
length at least `ceil(235 / r)`. -/
theorem chain_length_ge {r n : ℕ} {v : ℕ → ℕ} (hr : 0 < r)
    (start : 235 ≤ v 0) (finish : v n = 0)
    (drop : ∀ i, i < n → v i ≤ v (i + 1) + r) :
    ceil235 r ≤ n :=
  ceil235_le hr (budget_le start finish drop)

/-- Sharpness: dropping by exactly `r` each step (truncated at zero)
reaches zero in exactly `ceil(235 / r)` steps, so the bound cannot be
improved from these hypotheses alone. -/
theorem sharp (r : ℕ) (hr : 0 < r) :
    ∃ v : ℕ → ℕ, 235 ≤ v 0 ∧ v (ceil235 r) = 0 ∧
      ∀ i, i < ceil235 r → v i ≤ v (i + 1) + r := by
  refine ⟨fun i => 235 - i * r, by simp, ?_, ?_⟩
  · have hq : 235 + r - 1 < (ceil235 r + 1) * r := by
      have hmod : (235 + r - 1) % r < r := Nat.mod_lt _ hr
      have hdecomp := Nat.div_add_mod (235 + r - 1) r
      have expand : (ceil235 r + 1) * r = ceil235 r * r + r := by ring
      have hcomm : r * ceil235 r = ceil235 r * r := Nat.mul_comm _ _
      unfold ceil235 at expand hcomm ⊢
      omega
    have expand : (ceil235 r + 1) * r = ceil235 r * r + r := by ring
    show 235 - ceil235 r * r = 0
    omega
  · intro i _
    have expand : (i + 1) * r = i * r + r := by ring
    show 235 - i * r ≤ 235 - (i + 1) * r + r
    rw [expand]
    omega

#print axioms budget_le
#print axioms chain_length_ge
#print axioms sharp

end CollatzConjecture.SlopeBudgetChainLength
