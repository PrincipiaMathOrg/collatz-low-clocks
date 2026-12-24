import Mathlib

/-!
[lean-b] QBExchange remainder lean-49a540779b32: adjacent inversion swap in full list + crit algebra with b EXPLICIT (b undefined in f4e8 goal, unpinned; no crit claim until pinned from n-9cf52c4463). Abstract only.
-/

namespace CollatzConjecture.QBExchangeRemainder

def step (a c B : ℚ) : ℚ := (a * B + c) / 2

def evalSteps : List (ℚ × ℚ) → ℚ → ℚ
  | [], B => B
  | (a, c) :: rest, B => evalSteps rest (step a c B)

theorem evalSteps_append (l1 l2 : List (ℚ × ℚ)) (B : ℚ) :
    evalSteps (l1 ++ l2) B = evalSteps l2 (evalSteps l1 B) := by
  induction l1 generalizing B with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, c⟩ := p
    simp only [List.cons_append, evalSteps]
    exact ih (step a c B)

theorem evalSteps_lt {steps : List (ℚ × ℚ)} {x y : ℚ}
    (hpos : ∀ p ∈ steps, 0 < p.1) (h : x < y) :
    evalSteps steps x < evalSteps steps y := by
  induction steps generalizing x y with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨a, c⟩ := p
    have ha : 0 < a := hpos (a, c) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    apply ih hrest
    unfold step
    have := mul_lt_mul_of_pos_left h ha
    linarith

/-- If pair (p,q) is an inversion at the reached value
(pair gain hypothesis), swapping it inside any prefix/suffix
strictly increases the final B. Suffix multipliers positive. -/
theorem swap_lt {pre suf : List (ℚ × ℚ)} {p q : ℚ × ℚ} {B : ℚ}
    (hsuf : ∀ r ∈ suf, 0 < r.1)
    (hpair : step q.1 q.2 (step p.1 p.2 (evalSteps pre B))
      < step p.1 p.2 (step q.1 q.2 (evalSteps pre B))) :
    evalSteps (pre ++ [p, q] ++ suf) B
      < evalSteps (pre ++ [q, p] ++ suf) B := by
  have e1 : evalSteps (pre ++ [p, q] ++ suf) B
      = evalSteps suf (step q.1 q.2 (step p.1 p.2 (evalSteps pre B))) := by
    rw [evalSteps_append, evalSteps_append]
    rfl
  have e2 : evalSteps (pre ++ [q, p] ++ suf) B
      = evalSteps suf (step p.1 p.2 (step q.1 q.2 (evalSteps pre B))) := by
    rw [evalSteps_append, evalSteps_append]
    rfl
  rw [e1, e2]
  exact evalSteps_lt hsuf hpair



def critK (L k : ℕ) (c b : ℚ) : ℚ :=
  -2 ^ L * (2 * c / 2 ^ k - (c + b) / 3 ^ k) + c

theorem critK_eq (L k : ℕ) (c b : ℚ) :
    critK L k c b
      = c - 2 ^ L * (2 * c) / 2 ^ k + 2 ^ L * (c + b) / 3 ^ k := by
  unfold critK
  ring

theorem critK_succ_sub (L k : ℕ) (c b : ℚ) :
    critK L (k + 1) c b - critK L k c b
      = 2 ^ L * c / 2 ^ k - 2 * 2 ^ L * (c + b) / 3 ^ (k + 1) := by
  unfold critK
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h3 : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp
  ring


end CollatzConjecture.QBExchangeRemainder
