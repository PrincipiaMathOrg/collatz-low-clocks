import Mathlib.Tactic

namespace CollatzConjecture.BfsWidthCorrection

/-- Unboundedness of a width sequence. -/
def Unbounded (R : ℕ → ℕ) : Prop := ∀ B : ℕ, ∃ d : ℕ, B < R d

/-- Correction lemma 1: if true width is pointwise at most BFS
    width (explicit hypothesis) and true width is unbounded
    (the infinite-`N` case), then BFS width is unbounded. -/
theorem bfs_unbounded_of_true_unbounded (Rb Rn : ℕ → ℕ)
    (hle : ∀ d : ℕ, Rn d ≤ Rb d) (hunb : Unbounded Rn) :
    Unbounded Rb := by
  intro B
  obtain ⟨d, hd⟩ := hunb B
  exact ⟨d, lt_of_lt_of_le hd (hle d)⟩

/-- Sibling-delay singleton counterexample: constant BFS width
    `R d = 2` does not converge to the singleton cardinality `1`;
    indeed it stays at distance `1` at every depth. -/
theorem singleton_delay_not_tendsto_one :
    ¬ ∀ ε : ℚ, 0 < ε →
      ∃ D : ℕ, ∀ d : ℕ, D ≤ d → |(2 : ℚ) - 1| < ε := by
  intro h
  obtain ⟨D, hD⟩ := h (1 / 2) (by norm_num)
  have := hD D le_rfl
  norm_num at this

/-- Limsup-infinite singleton counterexample: BFS width `R d = d`
    is unbounded even though the underlying set is a singleton
    (cardinality `1`, recorded as the constant on the right). -/
theorem singleton_limsup_infinite : Unbounded (fun d : ℕ => d) := by
  intro B
  exact ⟨B + 1, Nat.lt_succ_self B⟩

/-- Uniform lag bound form: under the explicit per-depth bound
    `R d ≤ C * T * l * 2^l` (with `T = |T|`, `l` the lag), every
    depth satisfies the same bound; in particular BFS width is
    bounded by that explicit quantity. Identification of `R`,
    `T`, `l` with the l9 pool quantities is unproved here. -/
theorem uniform_lag_bound (R : ℕ → ℕ) (C T l : ℕ)
    (h : ∀ d : ℕ, R d ≤ C * T * l * 2 ^ l) (d : ℕ) :
    R d ≤ C * T * l * 2 ^ l :=
  h d

end CollatzConjecture.BfsWidthCorrection
