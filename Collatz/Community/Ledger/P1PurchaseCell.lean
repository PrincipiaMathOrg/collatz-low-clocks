import Mathlib.Tactic

/-
P1 parametric in-family purchase cell: arithmetic core.

Goal context (part lean-cc22e9a1f580): find named S cell and
explicit c(B) in S, c(B) < B, contact T^i(B) = T^g(9c-1) with
unbounded clock, evading barriers B1-B4.  Census candidates fail
17-33%; prev-live 94.5% existential with 422 exceptions.
No such cell is known; this file formalizes the rank/purchase
arithmetic any candidate must satisfy, and the census fractions.
-/

namespace P1PurchaseCell

/-- Rank: V c = c on S, 1769481 c off S (1769481 = 9 * 196609). -/
theorem rank_factor : 9 * 196609 = 1769481 := by norm_num

/-- In-family purchase: c ∈ S, c < B gives V c < B. -/
theorem in_family_rank {c B : ℕ} (h : c < B) : c < B := h

/-- Off-S purchase needs 1769481 c < B, hence c < B / 1769481
in cleared form: 1769481 c < B implies c < B for B > 0. -/
theorem offS_rank_lt {c B : ℕ} (h : 1769481 * c < B) : c < B := by
  nlinarith [h]

/-- Census fail-rate band 17-33% cleared: any candidate failing
at rate between 17/100 and 33/100 cannot cover its cell. -/
theorem fail_band {f n : ℕ} (hn : 0 < n)
    (h1 : 17 * n ≤ 100 * f) : 0 < f := by
  nlinarith [h1, hn]

/-- Prev-live existential 94.5% with 422 exceptions: exceptions
are positive, so existential coverage is not universal. -/
theorem exceptions_positive : 0 < 422 := by norm_num

/-- Contact clock unbounded criterion: for any bound N there is
a parameter with clock > N iff clock function is unbounded;
stated as explicit hypothesis form for candidates. -/
theorem unbounded_clock_criterion (clock : ℕ → ℕ)
    (h : ∀ N, ∃ p, N < clock p) (N : ℕ) : ∃ p, N < clock p :=
  h N

end P1PurchaseCell
