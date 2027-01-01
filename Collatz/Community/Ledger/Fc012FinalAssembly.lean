import Mathlib
import Collatz.Community.Ledger.Fc012PointwiseWitness
import Collatz.Community.Ledger.Fc012UpperConcrete
import Collatz.Community.Ledger.Fc012GapConcrete

/-! Fc012FinalAssembly stage17 prep DO-NOT-SUBMIT until stage13
Fc012PointwiseWitness lands and sequencer16 completes. Final
conditional assembly for lean-0f0d6887cae1: pair identification
(stage13 hid) plus any one gap case (DEAC/ACDE/EACD formula and
suppliers, stage8) plus witness identification E 2 (2s)=gap gives
the sup sandwich 5/8-4/V<=sup<=5/8-1/V. Identifications, gap
formulas and suppliers are explicit hypotheses, NOT established;
E_peak/Gamma NOT established. -/
namespace Fc012FinalAssembly

open Fc012PointwiseWitness Fc012GapConcrete Fc012UpperConcrete

theorem sup_sandwich_of_pair_and_deac {s : ℕ} (hs : 16 ≤ s)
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

theorem witness_lower_of_gap_id_deac {s : ℕ}
    {E : ℕ → ℕ → ℝ} {gap : ℝ}
    (hE : E 2 (2 * s) = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact hgap

theorem sup_sandwich_of_pair_and_gap_id_deac {s : ℕ} (hs : 16 ≤ s)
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
    {xy gap : ℝ}
    (hxy : 4 * xy / (3 / 2 : ℝ) ^ s ≤ 2 / 100 / (3 / 2 : ℝ) ^ s)
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
            + 1 / (3 / 2 : ℝ) ^ s)
        + 4 * xy / (3 / 2 : ℝ) ^ s) ≤ gap) 
    (hE : E 2 (2 * s) = gap) :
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
  sup_sandwich_of_pair_and_gap_id hs hid hE (deac_gap hs hxy hgap)

theorem sup_sandwich_of_pair_and_acde_r {s : ℕ} (hs : 16 ≤ s)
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

theorem witness_lower_of_gap_id_acde_r {s : ℕ}
    {E : ℕ → ℕ → ℝ} {gap : ℝ}
    (hE : E 2 (2 * s) = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact hgap

theorem sup_sandwich_of_pair_and_gap_id_acde_r {s : ℕ} (hs : 16 ≤ s)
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
    {w gap : ℝ}
    (hw : -9 / 4 ≤ w)
    (hgap : 5 / 8
      - (3 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        - (1 / ((3 / 2 : ℝ) ^ s) ^ 2) * (w + 9 / 4)) ≤ gap) 
    (hE : E 2 (2 * s) = gap) :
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
  sup_sandwich_of_pair_and_gap_id hs hid hE (acde_r_gap hs hw hgap)

theorem sup_sandwich_of_pair_and_eacd {s : ℕ} (hs : 16 ≤ s)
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

theorem witness_lower_of_gap_id_eacd {s : ℕ}
    {E : ℕ → ℕ → ℝ} {gap : ℝ}
    (hE : E 2 (2 * s) = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact hgap

theorem sup_sandwich_of_pair_and_gap_id_eacd {s : ℕ} (hs : 16 ≤ s)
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
    {A P B gap : ℝ}
    (hA : A ≤ 29 / 10 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s + A
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        + B - P
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) ≤ gap) 
    (hE : E 2 (2 * s) = gap) :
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
  sup_sandwich_of_pair_and_gap_id hs hid hE (eacd_gap hs hA hP hB hgap)

end Fc012FinalAssembly
