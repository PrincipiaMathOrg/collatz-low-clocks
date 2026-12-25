import Mathlib
import Collatz.Community.Ledger.Fc012UpperConcrete
import Collatz.Community.Ledger.Fc012GapConcrete
import Collatz.Community.Ledger.Fc012SupSandwich

/-! Fc012PointwiseWitness stage13 prep DO-NOT-SUBMIT until stage8
Fc012GapConcrete, stage10 Fc012UpperConcrete and stage12
Fc012SupSandwich land. Bridges lean-0f0d6887cae1 items (2)+(3) to the
stage12 sup assembly: pointwise upper bound from the stage10 pair
cases under an explicit identification hypothesis (E delta t equals
the applicable F_r/F_s pair expression; t here is the shifted index
with U=(3/2)^(t+2), covering original t>=-2), and witness lower bound
from an explicit gap identification at (delta,t)=(2,2s). The
identifications themselves, gap formulas and suppliers are explicit
hypotheses, NOT established by this file. -/
namespace Fc012PointwiseWitness

open Fc012UpperConcrete Fc012SupSandwich

theorem pointwise_upper_of_pair_id {s : ℕ} (hs : 4 ≤ s)
    {E : ℕ → ℕ → ℝ}
    (hid : ∀ delta t : ℕ, 2 ≤ delta →
      (3 * (3 / 2 : ℝ) ^ s / 2 ≤ (3 / 2 : ℝ) ^ (t + 2)
        ∧ E delta t =
(5 * (3 / 2 : ℝ) ^ s - 12) * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        / ((3 / 2 : ℝ) ^ s
          * (8 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - 9 * (3 / 2 : ℝ) ^ s - 4)))
      ∨ ((3 / 2 : ℝ) ^ (t + 2) < 3 * (3 / 2 : ℝ) ^ s / 2
        ∧ E delta t =
3 * (4 * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        / ((3 / 2 : ℝ) ^ s
          * (5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
              * (1 / 2 : ℝ) ^ (s + 2 + delta)
            - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
            + (3 / 2 : ℝ) ^ s
            - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1)))) :
    ∀ delta t : ℕ, 2 ≤ delta →
      E delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s := by
  intro delta t hd
  rcases pair_upper_cases (s := s) (t := t) (delta := delta) hs hd with ⟨hc, hb⟩ | ⟨hc, hb⟩
  · rcases hid delta t hd with ⟨-, hE⟩ | ⟨hc', -⟩
    · rw [hE]; exact hb
    · linarith
  · rcases hid delta t hd with ⟨hc', -⟩ | ⟨-, hE⟩
    · linarith
    · rw [hE]; exact hb

theorem witness_lower_of_gap_id {s : ℕ}
    {E : ℕ → ℕ → ℝ} {gap : ℝ}
    (hE : E 2 (2 * s) = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact hgap

theorem sup_sandwich_of_pair_and_gap_id {s : ℕ} (hs : 16 ≤ s)
    {E : ℕ → ℕ → ℝ} {gap : ℝ}
    (hid : ∀ delta t : ℕ, 2 ≤ delta →
      (3 * (3 / 2 : ℝ) ^ s / 2 ≤ (3 / 2 : ℝ) ^ (t + 2)
        ∧ E delta t =
(5 * (3 / 2 : ℝ) ^ s - 12) * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        / ((3 / 2 : ℝ) ^ s
          * (8 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - 9 * (3 / 2 : ℝ) ^ s - 4)))
      ∨ ((3 / 2 : ℝ) ^ (t + 2) < 3 * (3 / 2 : ℝ) ^ s / 2
        ∧ E delta t =
3 * (4 * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        / ((3 / 2 : ℝ) ^ s
          * (5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
              * (1 / 2 : ℝ) ^ (s + 2 + delta)
            - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
            + (3 / 2 : ℝ) ^ s
            - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1))))
    (hE : E 2 (2 * s) = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
        ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s
      ∧ 1 / (3 / 2 : ℝ) ^ s
        ≤ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 4 / (3 / 2 : ℝ) ^ s :=
  sup_sandwich_of_pointwise_and_witness (by norm_num)
    (pointwise_upper_of_pair_id (by omega) hid)
    (witness_lower_of_gap_id hE hgap)

end Fc012PointwiseWitness
