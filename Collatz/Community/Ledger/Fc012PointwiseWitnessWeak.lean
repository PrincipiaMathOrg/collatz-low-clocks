import Mathlib
import Collatz.Community.Ledger.Fc012PointwiseWitness
import Collatz.Community.Ledger.Fc012UpperConcrete
import Collatz.Community.Ledger.Fc012SupSandwichWeak

/-! Fc012PointwiseWitnessWeak stage15 prep DO-NOT-SUBMIT until stage13
Fc012PointwiseWitness and stage14 Fc012SupSandwichWeak land. Weak
branch for lean-0f0d6887cae1: if the EACD supplier only gives
A<=3/V, the witness lower bound is 5/8-41/10/V; combined with the
stage13 pointwise upper bound under explicit pair identification,
the set-sup satisfies the weak sandwich. Identifications, gap
formulas and suppliers are explicit hypotheses, NOT established. -/
namespace Fc012PointwiseWitnessWeak

open Fc012PointwiseWitness Fc012SupSandwichWeak Fc012UpperConcrete

theorem sup_sandwich_weak_of_pair_and_gap_id {s : ℕ} (hs : 16 ≤ s)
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
            - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1)))) :
    ∀ delta t : ℕ, 2 ≤ delta →
      E delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s := by
  intro delta t hd
  rcases pair_upper_cases (s := s) (t := t) (delta := delta) (by omega) hd with ⟨hc, hb⟩ | ⟨hc, hb⟩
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
    (hgap : 5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s
        ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s
      ∧ 1 / (3 / 2 : ℝ) ^ s
        ≤ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 41 / 10 / (3 / 2 : ℝ) ^ s :=
  sup_sandwich_weak_of_pointwise_and_witness (s := s) (E := E)
    (d0 := 2) (t0 := 2 * s) (by norm_num)
    (pointwise_upper_of_pair_id (s := s) (E := E) (by omega) hid)
    (by rw [hE]; exact hgap)

end Fc012PointwiseWitnessWeak
