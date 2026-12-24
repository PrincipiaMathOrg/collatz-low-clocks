import Mathlib

/-! Fc012SupSandwich stage12 prep DO-NOT-SUBMIT until sequencer8
reaches it (after fc012 stage7/8/9/11 chain and stage10 land2).
Sup assembly for lean-0f0d6887cae1 items (2)+(3): from a pointwise
upper bound E delta t <= 5/8 - 1/V for all delta >= 2, t, and a
witness lower bound 5/8 - 4/V <= E d0 t0 (d0 >= 2), the set-sup over
delta >= 2, t satisfies the sandwich. Identification of E with
E_peak/V, the pointwise bound, and the witness bound are explicit
hypotheses, NOT established by this file. -/
namespace Fc012SupSandwich

theorem sup_upper_of_pointwise {E : ℕ → ℕ → ℝ} {c : ℝ}
    (hup : ∀ delta t : ℕ, 2 ≤ delta → E delta t ≤ c) :
    sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t} ≤ c := by
  apply csSup_le
  · exact ⟨E 2 0, 2, 0, by norm_num, rfl⟩
  · rintro x ⟨delta, t, hd, rfl⟩
    exact hup delta t hd

theorem sup_sandwich_of_pointwise_and_witness {s : ℕ}
    {E : ℕ → ℕ → ℝ} {d0 t0 : ℕ} (hd0 : 2 ≤ d0)
    (hup : ∀ delta t : ℕ, 2 ≤ delta →
      E delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s)
    (hlo : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E d0 t0) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
        ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s
      ∧ 1 / (3 / 2 : ℝ) ^ s
        ≤ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 4 / (3 / 2 : ℝ) ^ s := by
  have hupper := sup_upper_of_pointwise hup
  have hbdd : BddAbove
      {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t} := by
    refine ⟨5 / 8 - 1 / (3 / 2 : ℝ) ^ s, ?_⟩
    intro x hx
    obtain ⟨delta, t, hd, rfl⟩ := hx
    exact hup delta t hd
  have hmem : E d0 t0 ∈
      {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t} :=
    ⟨d0, t0, hd0, rfl⟩
  have hlower : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s
      ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t} :=
    le_trans hlo (le_csSup hbdd hmem)
  refine ⟨hlower, hupper, by linarith, by linarith⟩

end Fc012SupSandwich
