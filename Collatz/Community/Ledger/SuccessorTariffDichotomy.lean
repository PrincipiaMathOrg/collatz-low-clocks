import Collatz.Community.Ledger.Row314OffRayFullReceiptReplay

/-!
# Successor-tariff dichotomy: preservation below the buyer, or a named lost comparison

Credit: kelvinleung (`Row314UnpaidForest`, note n-3d6b827404).

For a proposed tariff `V` against the original `Row314ExternalBudget.previous`:
* `no_gain_of_preserving_below`: if every originally paid unit `c` cheaper than `B` in `V`
  stays paid in `V`, then `Paid V B → Paid previous B` (no tariff gain).
* `gain_requires_lost`: a new payment of an originally unpaid unit buyer names a `Lost V B c`:
  a cheaper (in `V`) originally paid unit `c` whose proof is lost under `V`.
* `preservation_iff_no_new_paid`: under full preservation, `Paid V B ↔ Paid previous B`.
* `guarded_gain_requires_lost`: the specialization to guarded buyers `B = 82+288h`.

Neither row-314 callback is discharged; the accounting obligation `Lost` is unproved.
-/

namespace CollatzConjecture.SuccessorTariffDichotomy

open Row314AllPriorReceipts (Paid)
open Row314ExternalBudget (previous)

/-- A lost original comparison below `B` in the tariff `V`. -/
def Lost (V : ℕ → ℕ) (B c : ℕ) : Prop :=
  0 < c ∧ c % 9 = 1 ∧ V c < V B ∧ Paid previous c ∧ ¬Paid V c

theorem no_gain_of_preserving_below {V : ℕ → ℕ} {B : ℕ} (pos : 0 < B) (unit : B % 9 = 1)
    (preserve : ∀ c, 0 < c → c % 9 = 1 → V c < V B → Paid previous c → Paid V c) :
    Paid V B → Paid previous B :=
  Row314UnpaidForest.paid_of_preserving_lower_original_paid
    Row314UnpaidForest.original_injective_unpaid pos unit preserve

theorem gain_requires_lost {V : ℕ → ℕ} {B : ℕ} (pos : 0 < B) (unit : B % 9 = 1)
    (oldUnpaid : ¬Paid previous B) (newPaid : Paid V B) : ∃ c, Lost V B c :=
  Row314UnpaidForest.new_paid_comparison_requires_loss_of_original_paid
    Row314UnpaidForest.original_injective_unpaid pos unit oldUnpaid newPaid

theorem preservation_iff_no_new_paid {V : ℕ → ℕ}
    (preserve : ∀ c, 0 < c → c % 9 = 1 → Paid previous c → Paid V c)
    {B : ℕ} (pos : 0 < B) (unit : B % 9 = 1) : Paid V B ↔ Paid previous B :=
  ⟨no_gain_of_preserving_below pos unit (fun c cp cu _ paid => preserve c cp cu paid),
    preserve B pos unit⟩

theorem guarded_eligible (h : ℕ) : 0 < 82+288*h ∧ (82+288*h) % 9 = 1 := by
  constructor <;> omega

/-- Guarded specialization: any tariff gain at `B = 82+288h` names a lost comparison. -/
theorem guarded_gain_requires_lost {V : ℕ → ℕ} (h : ℕ)
    (oldUnpaid : ¬Paid previous (82+288*h)) (newPaid : Paid V (82+288*h)) :
    ∃ c, Lost V (82+288*h) c :=
  gain_requires_lost (guarded_eligible h).1 (guarded_eligible h).2 oldUnpaid newPaid

#print axioms no_gain_of_preserving_below
#print axioms gain_requires_lost
#print axioms preservation_iff_no_new_paid
#print axioms guarded_gain_requires_lost

end CollatzConjecture.SuccessorTariffDichotomy
