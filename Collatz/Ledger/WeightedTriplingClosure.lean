import Collatz.Ledger.EvenTriplingReduction
import Collatz.Ledger.PhaseCorrection
import Collatz.Ledger.WeightedTriplingDescent
import Collatz.Ledger.WeightedTriplingMinusOne

/-! # Weighted induction for the four deep tripling classes -/

namespace CollatzConjecture

/-- A weighted induction step on the shallow classes suffices for all admissible comparisons. -/
theorem triplingAgreement_of_shallow_step {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingDeep b →
      TriplingAgreementBelow P b → (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  have all : ∀ k c : ℕ, triplingWeight c = k → 0 < c → c % 9 = 1 →
      (P c ↔ P (9 * c - 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c hweight hc hc9
      have hbelow : TriplingAgreementBelow P c := by
        intro d hd hd9 hlt
        exact ih (triplingWeight d) (by rw [← hweight]; exact hlt) d rfl hd hd9
      by_cases hdeep : TriplingDeep c
      · rcases hdeep with hz | h8 | h17 | h1
        · exact triplingAgreement_of_deep_zero hp hbelow hc hc9 hz
        · exact triplingAgreement_of_deep_minusEight hp hbelow hc hc9 h8
        · exact triplingAgreement_of_deep_minusSeventeen hp hbelow hc hc9 h17
        · obtain ⟨u, v, ⟨hu, hu9, hul, hus⟩, ⟨hv, hv9, hvl, hvs⟩, hlink⟩ :=
            weightedTriplingMinusOne_witnesses hp h1
          have hw := triplingWeight_of_deep (Or.inr (Or.inr (Or.inr h1)) : TriplingDeep c)
          exact hlink
            (hbelow u hu hu9 (by rwa [triplingWeight_of_shallow hus, hw]))
            (hbelow v hv hv9 (by rwa [triplingWeight_of_shallow hvs, hw]))
      · exact hs c hc hc9 hdeep hbelow
  exact all (triplingWeight b) b rfl hb hb9

/-- The unresolved shallow weighted step for convergence would prove Collatz. -/
theorem collatz_of_shallow_weighted_tripling
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingDeep b →
      TriplingAgreementBelow ReachesOne b → (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_unitOneTripling_oneOddStep ?_ n hn
  intro r hr
  let b := (3 * r + 1) / 4
  have hb : 0 < b := by dsimp [b]; omega
  have hb9 : b % 9 = 1 := by dsimp [b]; omega
  have hrOdd : ¬ Even r := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hrEven : Even ((3 * r + 1) / 2) := Nat.even_iff.mpr (by omega)
  have hleft : shortcutStep (shortcutStep r) = b := by
    simp only [shortcutStep, ite_eq_right hrOdd, ite_eq_left hrEven]
    dsimp [b]
    omega
  have h3rOdd : ¬ Even (3 * r) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have h3rNextOdd : ¬ Even ((3 * (3 * r) + 1) / 2) :=
    Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hright : shortcutStep (shortcutStep (3 * r)) = 9 * b - 1 := by
    simp only [shortcutStep, ite_eq_right h3rOdd, ite_eq_right h3rNextOdd]
    dsimp [b]
    omega
  have hL := (hp r).trans (hp (shortcutStep r))
  have hR := (hp (3 * r)).trans (hp (shortcutStep (3 * r)))
  rw [hleft] at hL
  rw [hright] at hR
  exact hL.trans ((triplingAgreement_of_shallow_step hp hs hb hb9).trans hR.symm)

#print axioms triplingAgreement_of_shallow_step
#print axioms collatz_of_shallow_weighted_tripling

end CollatzConjecture
