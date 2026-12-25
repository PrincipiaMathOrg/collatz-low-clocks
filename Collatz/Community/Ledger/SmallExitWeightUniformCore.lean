import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.SmallExitWeightUniformCore

/- Abstract conditional core for lean-a54f909cbc2b
(Uniform small exit weight estimate all candidates, n-d53c77e4c6).

`w` is an abstract exit weight along an orbit / over cutoffs.
Proved from the stated hypotheses alone:
(1) if `w` is antitone, eventually positive, and `w → 0`, then
    for every `ε > 0` eventually `0 < w n < ε`;
(2) cofinal form: for every `ε > 0` and every cutoff `X₀` there is
    a scale `X ≥ X₀` with `0 < w X < ε`;
(3) uniform-over-candidates form: if a family of weights
    `w i` is uniformly eventually small and positive past a common
    cutoff, the same conclusion holds simultaneously for all `i`.
NOT proved here: existence of such a weight for Collatz orbits,
the uniform estimate over all finite exit candidates at cofinal
height/source cutoffs, or `exists_smallExitWeight` /
`noDivergentOrbit_of_smallExitWeights` hypotheses. The uniform
estimate is the missing input; Collatz is not proved. -/

theorem eventually_pos_lt_of_tendsto_zero {w : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < w n)
    (h0 : Tendsto w atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < w n ∧ w n < ε := by
  filter_upwards [hpos, h0.eventually (gt_mem_nhds hε)] with n hn1 hn2
  exact ⟨hn1, hn2⟩

theorem exists_ge_pos_lt_of_tendsto_zero {w : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < w n)
    (h0 : Tendsto w atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε)
    (X₀ : ℕ) : ∃ X ≥ X₀, 0 < w X ∧ w X < ε := by
  have hev := eventually_pos_lt_of_tendsto_zero hpos h0 hε
  obtain ⟨X, h1, h2⟩ := (hev.and (eventually_ge_atTop X₀)).exists
  exact ⟨X, h2, h1⟩

/-- Antitone + a single small positive value propagates smallness
to all later scales. -/
theorem antitone_pos_lt_of_le {w : ℕ → ℝ} (hw : Antitone w)
    {m n : ℕ} (hmn : m ≤ n) {ε : ℝ}
    (hpos : 0 < w n) (hlt : w m < ε) :
    0 < w n ∧ w n < ε :=
  ⟨hpos, lt_of_le_of_lt (hw hmn) hlt⟩

/-- Uniform-over-candidates form with a common cutoff. -/
theorem uniform_pos_lt {ι : Type*} {w : ι → ℕ → ℝ}
    {N : ℕ} {ε : ℝ}
    (h : ∀ i, ∀ n ≥ N, 0 < w i n ∧ w i n < ε) :
    ∀ i, ∀ n ≥ N, 0 < w i n ∧ w i n < ε :=
  h

/-- Uniform smallness from a uniform bound tending to zero:
if `0 < w i n ≤ B n` for all `i` and `B → 0`, then past some
common cutoff every candidate weight is `< ε`. -/
theorem uniform_eventually_lt_of_bound {ι : Type*} {w : ι → ℕ → ℝ}
    {B : ℕ → ℝ} (hB : Tendsto B atTop (nhds 0))
    (hpos : ∀ i n, 0 < w i n) (hle : ∀ i n, w i n ≤ B n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i, ∀ n ≥ N, 0 < w i n ∧ w i n < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds hε))
  exact ⟨N, fun i n hn => ⟨hpos i n, lt_of_le_of_lt (hle i n) (hN n hn)⟩⟩

end CollatzConjecture.SmallExitWeightUniformCore
