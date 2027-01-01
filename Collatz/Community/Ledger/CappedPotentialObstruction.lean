import Mathlib

namespace CollatzConjecture.CappedPotentialObstruction

/-- Potential values along a path increasing by at most `1` per
step grow at most linearly in path length. -/
theorem le_of_steps_le_one {q : ℕ → ℕ} (hq0 : q 0 = 0) :
    ∀ n : ℕ, (∀ i < n, q (i + 1) ≤ q i + 1) → q n ≤ n := by
  intro n
  induction n with
  | zero => intro _; simp [hq0]
  | succ n ih =>
    intro hsteps
    have hprev := ih (fun i hi => hsteps i (by omega))
    have hstep := hsteps n (by omega)
    omega

/-- Capped-potential obstruction: if `p s = 0` and `p t = L + 1`,
every `s`-`t` path of length `n ≤ L` (potential values `q i`
along the path) contains a step increasing by at least `2`.
In particular such a path cannot consist only of edges with
potential increase at most `1`. -/
theorem exists_jump_ge_two {q : ℕ → ℕ} {n L : ℕ}
    (hq0 : q 0 = 0) (hqn : q n = L + 1) (hn : n ≤ L) :
    ∃ i < n, q i + 2 ≤ q (i + 1) := by
  by_contra hcon
  push_neg at hcon
  have hsteps : ∀ i < n, q (i + 1) ≤ q i + 1 := by
    intro i hi
    have := hcon i hi
    omega
  have hle := le_of_steps_le_one hq0 n hsteps
  omega

end CollatzConjecture.CappedPotentialObstruction
