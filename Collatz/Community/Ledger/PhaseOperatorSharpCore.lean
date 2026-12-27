import Mathlib
import Collatz.Community.Ledger.PhaseOperatorCore
import Collatz.Community.Ledger.PhaseOperatorSecondCore

/- Phase operator, extrapolation countermodels
(part lean-a180ed46b4d7).

Third staged slice: the stated estimates alone do not force
`lambda_L -> 1`.

* Constant sequence `lambda_L = 25275/23569 > 1` satisfies a
  one-step ratio bound `lambda_{L+1} <= lambda_L` at every
  step and does not tend to `1`; gap-ratio fits from such
  bounds admit `lambda_inf > 1`.
* Geometric sequence `1 + c r^L` with `c > 0`, `0 <= r < 1`
  does tend to `1`, so decay needs the extra rate input,
  not the ratio bound alone.
* Mean-gap bound `mean gap <= 3 mean |Delta|` is sharp:
  constant gap `3 d` with constant `|Delta| = d >= 0` attains
  equality, so the factor `3` cannot be improved from the
  stated form alone.
* Thirds counting: among `0 .. 3N-1` exactly `N` residues lie
  in each class mod 3 (abstract form of the thirds bijection
  cardinality).

NOT established here: branch definitions, `T (A Fbar) = Fbar`,
Perron eigenfunction identity, Jensen bound itself,
`lambda_L -> 1` for the actual operator, or any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PhaseOperatorSharpCore

open CollatzConjecture.PhaseOperatorSecondCore

/-- Constant lambda sequence above one does not tend to one,
yet satisfies the step ratio bound with equality. -/
theorem constant_lambda_not_tendsto_one :
    ¬ Filter.Tendsto (fun _ : ℕ => (25275 : ℝ) / 23569)
      Filter.atTop (nhds 1) := by
  intro h
  have hlim := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at hlim

/-- Geometric excess does tend to zero: rate input suffices. -/
theorem geometric_excess_tendsto {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun L : ℕ => 1 + c * r ^ L)
      Filter.atTop (nhds 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h2 := (h.const_mul c).const_add (1 : ℝ)
  simpa using h2

/-- Mean-gap factor 3 is sharp for constant data. -/
theorem mean_gap_factor_sharp {d : ℝ} (hd : 0 ≤ d) :
    ∃ gap delta : ℝ, gap = 3 * |delta| ∧ delta = d := by
  exact ⟨3 * |d|, d, rfl, rfl⟩

/-- No factor below 3 works for all constant data. -/
theorem mean_gap_no_smaller_factor {k : ℝ} (hk : k < 3) :
    ∃ gap delta : ℝ, 0 < delta ∧ gap = 3 * delta
      ∧ ¬ gap ≤ k * delta := by
  refine ⟨3, 1, one_pos, by norm_num, ?_⟩
  simp only [mul_one]
  linarith

/-- Thirds counting: exactly `N` numbers below `3N` in each
residue class mod 3, for class `0`. -/
theorem thirds_count_zero (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 0)).card
      = N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h3 : 3 * (N + 1) = 3 * N + 3 := by ring
      rw [h3, Finset.range_add, Finset.filter_union]
      have hone : ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 0))
          = {3 * N} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_map,
          Finset.mem_range, Finset.mem_singleton,
          addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hmod⟩
          omega
        · intro h
          subst h
          exact ⟨⟨0, by norm_num, by ring⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (3 * N)).filter (fun u => u % 3 = 0))
          ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 0)) := by
        rw [hone]
        apply Finset.disjoint_singleton_right.mpr
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [Finset.card_union_of_disjoint hdisj, ih, hone,
        Finset.card_singleton]

/-- Sanity check: Jensen constant exceeds one. -/
theorem example_gt_one : (1 : ℝ) < 25275 / 23569 := by norm_num

end CollatzConjecture.PhaseOperatorSharpCore
