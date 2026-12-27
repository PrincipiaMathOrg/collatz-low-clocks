import Collatz.Community.Ledger.Ray40CheckerInterface
import Collatz.Community.Ledger.Ray40HelperPrice

/-!
# Ray 40: `Prices` for Floor affine forms at `M = 1` (step (2), form-level glue)

Part lean-55665fb21bb7. `Ray40CheckerInterface.Prices H` needs, for every helper form
`h ∈ H`, some `M` with coefficient bounds `M*h.a < 2^30*27023769890578`,
`M*h.s ≤ 2^30*21134460321792`, and `forall R`, `old (h.eval R) ≤ K*(M*h.eval R)`.
For Floor helpers (`Floor LowDonors c`, `c % 2304 = 2098`, `¬Raised c`) the middle
bound is `M = 1`: a marked helper costs `c`, an unmarked one costs `K*stock c = K*c`
(`RayFortyClass1841.floor_stock`), so `old c ≤ K*c` for every such `c`, with no buyer
`t` and no bound `c < 2^30*B t` needed. This is the form-level counterpart of
`Ray40HelperPrice.old_priced` (which is stated at a fixed buyer `t`).

Explicit hypotheses remaining for whoever lands the packed data: every form in `H`
satisfies the `M = 1` coefficient bounds and all of its values are Floor helpers.
The finite certificate `checkRoot H Bray cert = true` is unchanged and still open
(step (3), Ray40Witness lane); Shield/other-kind helpers need their own `M` lemmas.
-/
namespace CollatzConjecture.Ray40PricesOfFitForms
open AffineMergeChecker
open Row314LocalizedFootprints (LowDonors)
open RayFortyClass1841 (cost stock Mark floor_stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Floor helpers cost at most `K*c` at the original wallet. -/
theorem old_le_of_floor {c : ℕ} (fl : Row314StratifiedPrice.Floor LowDonors c)
    (five : c % 2304 = 2098) (nr : ¬Row314OwnThreeFourFive.Raised c) :
    Row314PrepaidFrontier.old c ≤ Row314CostedPointed.K * c := by
  classical
  show cost Extra c ≤ Row314CostedPointed.K * c
  by_cases marked : Mark Extra c
  · exact (le_of_eq (Row314CostlyTerminalLift.at_discount marked)).trans
      (Nat.le_mul_of_pos_left c (Nat.succ_pos _))
  · calc cost Extra c = Row314CostedPointed.K * stock c :=
        Row314CostlyTerminalLift.at_retained marked
      _ = Row314CostedPointed.K * c := by rw [floor_stock five nr fl]
      _ ≤ Row314CostedPointed.K * c := le_rfl

/-- One affine form all of whose values are Floor helpers, with `M = 1` coefficient
bounds, is priced as in `Ray40CheckerInterface.Prices`. -/
theorem prices_of_fit_form {h : Aff}
    (ha : h.a < 2 ^ 30 * 27023769890578)
    (hs : h.s ≤ 2 ^ 30 * 21134460321792)
    (hfit : ∀ R, Row314StratifiedPrice.Floor LowDonors (h.eval R) ∧
      (h.eval R) % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised (h.eval R)) :
    ∃ M, M * h.a < 2 ^ 30 * 27023769890578 ∧
      M * h.s ≤ 2 ^ 30 * 21134460321792 ∧ ∀ R, 0 < h.eval R ∧ h.eval R % 9 = 1 ∧
        Row314PrepaidFrontier.old (h.eval R) ≤
          Row314CostedPointed.K * (M * h.eval R) := by
  refine ⟨1, by simpa using ha, by simpa using hs, fun R => ?_⟩
  obtain ⟨fl, five, nr⟩ := hfit R
  exact ⟨by omega, by omega, by simpa using old_le_of_floor fl five nr⟩

/-- A list of Floor forms with `M = 1` coefficient bounds satisfies `Prices`. -/
theorem prices_of_fit_forms {H : List Aff}
    (hH : ∀ h ∈ H, h.a < 2 ^ 30 * 27023769890578 ∧
      h.s ≤ 2 ^ 30 * 21134460321792 ∧
      ∀ R, Row314StratifiedPrice.Floor LowDonors (h.eval R) ∧
        (h.eval R) % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised (h.eval R)) :
    Ray40CheckerInterface.Prices H := by
  intro h hm
  obtain ⟨ha, hs, hfit⟩ := hH h hm
  exact prices_of_fit_form ha hs hfit

/-- A checker run plus Floor-form eligibility removes physical ray 40 from the open
steps, with every `Source`, not-`Purchased` and `Funded` guard kept. The eligibility
hypothesis `hH` and the certificate `hc` are the two explicit remaining inputs. -/
theorem open_steps_iff_of_fit_forms (H : List Aff) (cert : Cert)
    (hc : checkRoot H CollatzConjecture.Ray40ComponentSupports.Bray cert = true)
    (hH : ∀ h ∈ H, h.a < 2 ^ 30 * 27023769890578 ∧
      h.s ≤ 2 ^ 30 * 21134460321792 ∧
      ∀ R, Row314StratifiedPrice.Floor LowDonors (h.eval R) ∧
        (h.eval R) % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised (h.eval R)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Ray40WholeRayConsequence.Remaining ReachesOne :=
  Ray40CheckerInterface.open_steps_iff_of_check H cert hc (prices_of_fit_forms hH)

#print axioms old_le_of_floor
#print axioms prices_of_fit_forms
#print axioms open_steps_iff_of_fit_forms
end CollatzConjecture.Ray40PricesOfFitForms
