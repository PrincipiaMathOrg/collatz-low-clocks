import Collatz.Community.Ledger.HeightOneOldformReadings
import Collatz.Community.Ledger.OneFamilySparseChargeRosterClient
import Collatz.Community.Ledger.OneFamilySparseTranslatedPorts

namespace CollatzConjecture.HeightOneSparseBuyerReadout

open HeightOneBuyerCoefficient (selected selected_iff)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open OneFamilySparseChargePacket (Charge b0 bs buyer)
open OneFamilySparseTranslatedPorts (Row base period)

theorem original_count :
    OneFamilySparseChargeRoster.entries.length + OneFamilySparseTranslatedPorts.rows.length = 11883 := by
  rw [OneFamilySparseChargeRoster.listed_count, OneFamilySparseTranslatedPorts.counts.1]

theorem roster_hit (b : ℕ) (c : Charge) :
    selected b (b0 c) (bs c) ↔ ∃ j, b = buyer c j := by
  have smooth : bs c = 2^4 * 3^(c.m+3) := by unfold bs; rw [pow_add]; ring
  unfold buyer
  rw [smooth]
  exact selected_iff _ _ _ _

theorem translated_hit (b : ℕ) (r : Row) :
    selected b (base r) (period r) ↔ ∃ j, b = base r + period r*j := by
  have smooth : period r = 2^4 * 3^(r.depth+2) := by unfold period; rw [pow_add]; ring
  rw [smooth]
  exact selected_iff _ _ _ _

theorem pay_roster {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} {c : Charge} (mem : c ∈ OneFamilySparseChargeRoster.entries)
    (hit : selected b (b0 c) (bs c)) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  obtain ⟨j,rfl⟩ := (roster_hit b c).mp hit
  exact OneFamilySparseChargeRoster.wallet inv mem j below

theorem pay_translated {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} {r : Row} (mem : r ∈ OneFamilySparseTranslatedPorts.rows)
    (hit : selected b (base r) (period r)) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  obtain ⟨j,eqn⟩ := (translated_hit b r).mp hit
  let v := r.residue + 3^r.depth*j
  have original : b = 10+144*v := by rw [eqn]; unfold base period v; ring
  rw [original] at below ⊢
  apply OneFamilySparseTranslatedPorts.paid inv _ below
  have valid : OneFamilySparseTranslatedPorts.Valid r :=
    of_decide_eq_true (List.all_eq_true.mp OneFamilySparseTranslatedPorts.table_valid r mem)
  apply List.any_eq_true.mpr
  refine ⟨r, mem, beq_iff_eq.mpr ?_⟩
  dsimp [v]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt valid.1]

def SelectedFamily (b : ℕ) : Prop :=
  (∃ c ∈ OneFamilySparseChargeRoster.entries, selected b (b0 c) (bs c)) ∨
  (∃ r ∈ OneFamilySparseTranslatedPorts.rows, selected b (base r) (period r))

theorem pay_selected {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hit : SelectedFamily b) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  rcases hit with ⟨c,mem,ok⟩ | ⟨r,mem,ok⟩
  · exact pay_roster inv mem ok below
  · exact pay_translated inv mem ok below

/-- The remaining callback keeps the original buyer, predicate, guarded source and Below. -/
theorem remaining_iff : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬ SelectedFamily b) := by
  constructor
  · intro original P inv b pos source req below
    exact original P inv b pos source req.1 below
  · intro outside P inv b pos source req below
    by_cases hit : SelectedFamily b
    · obtain ⟨lo,hi⟩ := pay_selected inv hit below
      exact lo.trans hi.symm
    · exact outside P inv b pos source ⟨req,hit⟩ below

end CollatzConjecture.HeightOneSparseBuyerReadout

#print axioms CollatzConjecture.HeightOneSparseBuyerReadout.original_count
#print axioms CollatzConjecture.HeightOneSparseBuyerReadout.remaining_iff
