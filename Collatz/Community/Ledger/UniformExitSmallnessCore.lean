import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.UniformExitSmallnessCore

/- Abstract conditional core for lean-dda36bebc4d4
(Uniform exit candidate smallness analytic estimate, n-7d4aacb6d9).

`A i n` is an abstract ancestor-mass / exit weight for candidate
`i` at cutoff `n` (predecessor/shared/raw forms are instances).
Proved from the stated hypotheses alone:
(1) uniform smallness: if `0 < A i n ≤ B n` for all `i, n` and
    `B → 0`, then past a common cutoff every candidate weight is
    positive and `< ε`;
(2) monotone weight construction: if `B` is antitone, positive,
    and `B → 0`, then `w = B` is an antitone eventually-positive
    weight with `w → 0` dominating every candidate weight;
(3) cofinal form: for every `ε > 0` and cutoff `X₀` there is a
    scale `X ≥ X₀` at which all candidate weights are `< ε`.
NOT proved here: predecessor/shared/raw ancestor uniform
smallness for actual ExitCandidates, cofinal cutoff estimates, or
`exists_smallExitWeight`. That uniform estimate is the missing
analytic input; Collatz is not proved. -/

theorem uniform_small_of_bound {ι : Type*} {A : ι → ℕ → ℝ}
    {B : ℕ → ℝ} (hB : Tendsto B atTop (nhds 0))
    (hpos : ∀ i n, 0 < A i n) (hle : ∀ i n, A i n ≤ B n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i, ∀ n ≥ N, 0 < A i n ∧ A i n < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds hε))
  exact ⟨N, fun i n hn => ⟨hpos i n, lt_of_le_of_lt (hle i n) (hN n hn)⟩⟩

theorem monotone_weight_of_bound {ι : Type*} {A : ι → ℕ → ℝ}
    {B : ℕ → ℝ} (hBanti : Antitone B) (hBpos : ∀ n, 0 < B n)
    (hB : Tendsto B atTop (nhds 0))
    (hle : ∀ i n, A i n ≤ B n) :
    ∃ w : ℕ → ℝ, Antitone w ∧ (∀ n, 0 < w n) ∧
      Tendsto w atTop (nhds 0) ∧ ∀ i n, A i n ≤ w n :=
  ⟨B, hBanti, hBpos, hB, hle⟩

theorem cofinal_uniform_small {ι : Type*} {A : ι → ℕ → ℝ}
    {B : ℕ → ℝ} (hB : Tendsto B atTop (nhds 0))
    (hpos : ∀ i n, 0 < A i n) (hle : ∀ i n, A i n ≤ B n)
    {ε : ℝ} (hε : 0 < ε) (X₀ : ℕ) :
    ∃ X ≥ X₀, ∀ i, 0 < A i X ∧ A i X < ε := by
  obtain ⟨N, hN⟩ := uniform_small_of_bound hB hpos hle hε
  exact ⟨max N X₀, le_max_right _ _,
    fun i => hN i _ (le_max_left _ _)⟩

end CollatzConjecture.UniformExitSmallnessCore
