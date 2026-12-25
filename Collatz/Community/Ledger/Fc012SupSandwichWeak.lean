import Mathlib
import Collatz.Community.Ledger.Fc012SupSandwich

/-! Fc012SupSandwichWeak stage14 prep DO-NOT-SUBMIT until stage12
Fc012SupSandwich lands and sequencer10 completes. Weak sup assembly
for lean-0f0d6887cae1: if the EACD supplier only gives A<=3/V, the
honest witness lower bound is 5/8-41/10/V (stage8 eacd_gap_weak),
giving 5/8-41/10/V <= sup <= 5/8-1/V from pointwise upper bound and
witness lower bound as explicit hypotheses. E_peak identification,
pointwise bound and witness bound NOT established. -/
namespace Fc012SupSandwichWeak

open Fc012SupSandwich

theorem sup_sandwich_weak_of_pointwise_and_witness {s : ℕ}
    {E : ℕ → ℕ → ℝ} {d0 t0 : ℕ} (hd0 : 2 ≤ d0)
    (hup : ∀ delta t : ℕ, 2 ≤ delta →
      E delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s)
    (hlo : 5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s ≤ E d0 t0) :
    5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s
        ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s
      ∧ 1 / (3 / 2 : ℝ) ^ s
        ≤ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
      ∧ 5 / 8
          - sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t}
        ≤ 41 / 10 / (3 / 2 : ℝ) ^ s := by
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
  have hlower : 5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s
      ≤ sSup {x : ℝ | ∃ delta t : ℕ, 2 ≤ delta ∧ x = E delta t} :=
    le_trans hlo (le_csSup hbdd hmem)
  refine ⟨hlower, hupper, by linarith, by linarith⟩

end Fc012SupSandwichWeak
