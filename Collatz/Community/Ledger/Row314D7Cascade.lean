import Collatz.Community.Ledger.Row314D7Floor
import Collatz.Community.Ledger.Row314D7Explicit
import Collatz.Community.Ledger.Row314D7Book
import Collatz.Community.Ledger.Row314SmallerTransfers

/-!
# Nested two-helper paths with a single induction budget

During a finite derivation neither intermediate comparison has to be
bought at its immediate parent's price. Only terminal receipts use the
original induction hypothesis. The five-unit option uses @ryansandford's
full row 7 chart with the sharp multiplier proved in Row314D7Explicit.
The example discharges one leg by a free meeting and one by that chart.
-/
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314D7KernelBook

open Row314D7Book (Budget book_bounds)
open Row314FootRank (low)
open Row314ShieldFloor (Kept')
open Row314ShieldFloorDiscount (ShieldPlus weight weight_eq_of_out one_weight)
open Row314TariffBottom (Goal Sparse Tight parent)
open TwoHelperBook (B D E)

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

/-- The caller budget extends to any discount supported on the own-one phase. -/
theorem caller_budget {A : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    {h : ℕ} (tight : Tight (ShieldPlus A) Kept' h) (sp : h % 32768 ≠ 20871)
    (L : ℕ) (budget : Budget h) : low * parent h ≤ weight A L (parent h) := by
  rcases tight with ⟨even, held⟩ | ⟨odd, kept⟩
  · have one : parent h % 576 = 82 := by unfold parent; omega
    exact Nat.le_of_eq (one_weight L one held).symm
  · have notOne : parent h % 576 ≠ 82 := by unfold parent; omega
    have off : ¬A (parent h) := fun hit => notOne (phase hit)
    have offD7 : ¬Row314D7Shield.Added (parent h) :=
      fun hit => notOne (Row314D7Shield.added_phase hit)
    have base := Row314D7Book.caller_price (Or.inr ⟨odd, kept⟩) sp L
    rw [weight_eq_of_out L off, ← weight_eq_of_out L offD7]
    exact (base.1 budget).1

def BookCut (A : ℕ → Prop) (h : ℕ) : Prop :=
  Budget h ∧ ∃ v t, parent h = B v t ∧ ShieldPlus A (D v t) ∧ ShieldPlus A (E v t)

/-- Buy both helpers at the enlarged Shield tariff. -/
theorem book_goal {A P : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    {h : ℕ} (tight : Tight (ShieldPlus A) Kept' h) (sp : h % 32768 ≠ 20871)
    (hit : BookCut A h) : Goal (weight A L) P h := by
  obtain ⟨budget, v, t, buyer, dOn, eOn⟩ := hit
  obtain ⟨⟨dPhase, dSmall, _⟩, ⟨ePhase, eSmall, _⟩⟩ := book_bounds v t
  have enough := caller_budget phase tight sp L budget
  rw [← buyer] at dSmall eSmall
  have cost : max (weight A L (D v t)) (weight A L (E v t)) < weight A L (parent h) := by
    rw [max_lt_iff, one_weight L dPhase dOn, one_weight L ePhase eOn]
    have positive : 0 < low := by decide
    exact ⟨Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left dSmall positive) enough,
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left eSmall positive) enough⟩
  unfold Goal
  rw [buyer] at cost ⊢
  exact TwoHelperPath.buy inv (TwoHelperBook.contacts v t)
    (by omega) (by omega) (by omega) (by omega) cost

/-- Adjoin the two-helper book cut to an arbitrary residual at the same weight. -/
theorem sparse_iff {A P Extra : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Sparse (weight A L) (ShieldPlus A) Kept' Extra P ↔
      Sparse (weight A L) (ShieldPlus A) Kept' (fun h => Extra h ∨ BookCut A h) P := by
  constructor
  · intro all h tight sp six unpaid missing
    exact all h tight sp six unpaid (fun hit => missing (Or.inl hit))
  · intro rest h tight sp six unpaid missing
    by_cases hit : BookCut A h
    · exact book_goal phase inv L tight sp hit
    · exact rest h tight sp six unpaid (fun found => found.elim missing hit)

end CollatzConjecture.Row314D7KernelBook

namespace CollatzConjecture.Row314D7Budget

open Row314D7Full (b chart)
open Row314ShieldFloorCuts (low_same)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private c c_fee from Collatz.Community.Ledger.Row314D7Full
open private hop_index from Collatz.Community.Ledger.Row314D7Explicit
open private full_low from Collatz.Community.Ledger.Row314D7Floor
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

private theorem full_receipt_phase (i : Fin 5) (u : ℕ) : value (c i) u % 576 = 370 := by
  obtain ⟨base, period⟩ := (by decide +kernel : ∀ j : Fin 5,
    (c j).constant % 576 = 370 ∧ (c j).slope % 576 = 0) i
  exact mod_val (c i) u _ _ base period

/-- Use an outer caller's induction budget to replay the full row 7 chart.
The temporary rank gives the inner caller the outer budget and keeps the
original rank on each of the five receipts. -/
theorem pay_of_external_budget {U : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (u outer : ℕ)
    (unit : ∀ h ∈ chart.hops, U (value h.form u) = value h.form u)
    (budget : 39367 * b u ≤ U outer)
    (below : TriplingAgreementBelowWith U P outer) : Q P (b u) := by
  let W (n : ℕ) := if n = b u then U outer else U n
  have atCaller : W (b u) = U outer := if_pos rfl
  have callerPhase : b u % 576 = 82 := by unfold b; omega
  apply pay_of_budget (W := W) inv u
  · intro h mem
    have distinct : value h.form u ≠ b u := by
      obtain ⟨i, eq⟩ := hop_index mem
      rw [eq]
      intro same
      have donorPhase := full_receipt_phase i u
      rw [same, callerPhase] at donorPhase
      omega
    simpa only [W, if_neg distinct] using unit h mem
  · exact atCaller ▸ budget
  · intro n pos phase cheaper
    by_cases same : n = b u
    · subst n
      exact False.elim (Nat.lt_irrefl _ cheaper)
    · apply below n pos phase
      simpa only [W, if_neg same, if_pos rfl] using cheaper

/-- The five full-chart receipts have phase 370 modulo 576 and retain
their joint Floor unit prices under any phase-82 discount. -/
theorem discount_units {A : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (L u : ℕ) :
    ∀ h ∈ chart.hops,
      Row314ShieldFloorDiscount.weight A L (value h.form u) = value h.form u := by
  intro h mem
  obtain ⟨i, eq⟩ := hop_index mem
  rw [eq]
  have out : ¬A (value (c i) u) := by
    intro hit
    have ownOne := phase hit
    have donorPhase := full_receipt_phase i u
    omega
  rw [Row314ShieldFloorDiscount.weight_eq_of_out L out]
  change Row314ShieldFloor.joint L (value (c i) u) = value (c i) u
  rw [low_same (full_low i u) L]
  exact c_fee Row314MiddleFootprints.Allowed L i u

theorem discount_pay_of_external_budget {A P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82) (L u outer : ℕ)
    (budget : 39367 * b u ≤ Row314ShieldFloorDiscount.weight A L outer)
    (below : TriplingAgreementBelowWith (Row314ShieldFloorDiscount.weight A L) P outer) :
    Q P (b u) :=
  pay_of_external_budget inv u outer (discount_units phase L u) budget below

#print axioms pay_of_external_budget
#print axioms discount_units
#print axioms discount_pay_of_external_budget

end CollatzConjecture.Row314D7Budget

namespace CollatzConjecture.Row314D7Cascade

open Row314TariffBottom (Goal parent Sparse Tight)
open Row314ShieldFloor (Kept')
open Row314ShieldFloorDiscount (ShieldPlus weight)
open Row314FootRank (low)
open Row314D7Book (Budget book_bounds)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open TwoHelperBook (B D E)
open TwoHelperPath (Path limb)
open private labels from Collatz.Community.Ledger.TwoHelperPath
open private meet_labels from Collatz.Community.Ledger.Row314SmallerTransfers

/-- A finite derivation applies the checked two-helper paths to Shield
leaves, merged endpoints, and the checked full row 7 chart. -/
inductive Derived (A : ℕ → Prop) : ℕ → Prop where
  | leaf {b : ℕ} (phase : b % 576 = 82) (on : ShieldPlus A b) : Derived A b
  | merge {b : ℕ} (meet : Meets b (9*b-1)) : Derived A b
  | full (u : ℕ) : Derived A (Row314D7Full.b u)
  | book (v : Fin 46) (t : ℕ) (d : Derived A (D v t)) (e : Derived A (E v t)) :
      Derived A (B v t)

private theorem compose {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (contacts : Path b d e a c)
    (dAgree : Q P d) (eAgree : Q P e) : Q P b := by
  obtain ⟨left, middle, right⟩ := contacts
  have across {n : ℕ} (agree : Q P n) (side : Bool) :
      P (limb n side) ↔ P (limb n (!side)) := by
    cases side
    · exact agree
    · exact agree.symm
  exact (labels inv left).trans
    ((across dAgree a).trans ((labels inv middle).trans
      ((across eAgree c).symm.trans (labels inv right))))

/-- Pay a derivation with agreement below the original caller. -/
theorem derived_below {A P : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h b : ℕ}
    (budget : low * parent h ≤ weight A L (parent h))
    (below : TriplingAgreementBelowWith (weight A L) P (parent h))
    (hit : Derived A b) : b < parent h → Q P b := by
  induction hit with
  | @leaf b one held =>
    intro smaller
    apply below b (by omega) (by omega)
    rw [Row314ShieldFloorDiscount.one_weight (A := A) L one held]
    exact (Nat.mul_lt_mul_of_pos_left smaller (by decide : 0 < low)).trans_le budget
  | merge meet =>
    intro _
    exact meet_labels inv meet
  | full u =>
    intro smaller
    have enough : 39367 * Row314D7Full.b u ≤ weight A L (parent h) :=
      (Nat.mul_le_mul_right _ (by decide : 39367 ≤ low)).trans
        ((Nat.mul_le_mul_left low smaller.le).trans budget)
    exact Row314D7Budget.discount_pay_of_external_budget inv phase L u (parent h) enough below
  | book v t _ _ ihD ihE =>
    intro smaller
    obtain ⟨⟨_, dLt, _⟩, ⟨_, eLt, _⟩⟩ := book_bounds v t
    exact compose inv (TwoHelperBook.contacts v t)
      (ihD (dLt.trans smaller)) (ihE (eLt.trans smaller))

/-- A book entry at the caller with both helper derivations below it. -/
def Cut (A : ℕ → Prop) (h : ℕ) : Prop :=
  Budget h ∧ ∃ v t, parent h = B v t ∧ Derived A (D v t) ∧ Derived A (E v t)

theorem kernel_book_cut_subset {A : ℕ → Prop} {h : ℕ}
    (hit : Row314D7KernelBook.BookCut A h) : Cut A h := by
  obtain ⟨budget, v, t, buyer, d, e⟩ := hit
  obtain ⟨⟨dPhase, _, _⟩, ⟨ePhase, _, _⟩⟩ := book_bounds v t
  exact ⟨budget, v, t, buyer, .leaf dPhase d, .leaf ePhase e⟩

theorem book_cut_subset {h : ℕ} (hit : Row314D7Book.Cut h) : Cut Row314D7Shield.Added h :=
  kernel_book_cut_subset hit

theorem book_cut_subset_of {A : ℕ → Prop} {h : ℕ}
    (contains : ∀ ⦃b⦄, Row314D7Shield.Added b → A b)
    (hit : Row314D7Book.Cut h) : Cut A h := by
  have lift {b : ℕ} (held : Row314D7Shield.Splus b) : ShieldPlus A b :=
    held.elim Or.inl (fun added => Or.inr (contains added))
  obtain ⟨budget, v, t, buyer, d, e⟩ := hit
  exact kernel_book_cut_subset ⟨budget, v, t, buyer, lift d, lift e⟩

theorem cut_goal {A P : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (tight : Tight (ShieldPlus A) Kept' h) (sp : h % 32768 ≠ 20871)
    (hit : Cut A h) : Goal (weight A L) P h := by
  intro below
  obtain ⟨eligible, v, t, buyer, d, e⟩ := hit
  have budget := Row314D7KernelBook.caller_budget phase tight sp L eligible
  obtain ⟨⟨_, dLt, _⟩, ⟨_, eLt, _⟩⟩ := book_bounds v t
  rw [← buyer] at dLt eLt
  change Q P (parent h)
  rw [buyer]
  exact compose inv (TwoHelperBook.contacts v t)
    (derived_below phase inv L budget below d dLt)
    (derived_below phase inv L budget below e eLt)

theorem sparse_iff {A P Extra : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Sparse (weight A L) (ShieldPlus A) Kept' Extra P ↔
      Sparse (weight A L) (ShieldPlus A) Kept' (fun h => Extra h ∨ Cut A h) P := by
  constructor
  · intro all h tight sp six paid missing
    exact all h tight sp six paid (fun hit => missing (Or.inl hit))
  · intro rest h tight sp six paid missing
    by_cases hit : Cut A h
    · exact cut_goal phase inv L tight sp hit
    · exact rest h tight sp six paid (fun found => found.elim missing hit)

end CollatzConjecture.Row314D7Cascade

namespace CollatzConjecture.Row314D7Floor.NestedWitness

open Function
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314TwoFamilyIndependentFootprints (Shield)
open TwoHelperBook (B D E)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

/-- The outer row 7 parameter after refining its free `D` comparison. -/
def outerT (z : ℕ) : ℕ := 94086264405 + 391378894848*z

def index (z : ℕ) : ℕ := 42650 + 65536*outerT z

def innerU (z : ℕ) : ℕ := 43607639 + 181398528*z

private def catalogueK (z : ℕ) : ℕ := 2064993457 + 8589934592*z

private theorem index_eq (z : ℕ) :
    Row314ShieldCatalogueCoverage.index (catalogueK z) = index z := by
  unfold Row314ShieldCatalogueCoverage.index catalogueK index outerT
  omega

theorem caller_eq (z : ℕ) : Row314TariffBottom.parent (index z) = B 7 (outerT z) := by
  change 82+288*(42650+65536*outerT z) = 12283282+18874368*outerT z
  omega

theorem caller_shield (z : ℕ) : Shield (B 7 (outerT z)) := by
  rw [← caller_eq, ← index_eq]
  change Shield (82+288*Row314ShieldCatalogueCoverage.index (catalogueK z))
  rw [← Row314ShieldCatalogueCoverage.owner]
  exact Row314ShieldOutsideAtMiddle.caller_shield (catalogueK z)

private theorem index_even (z : ℕ) : index z % 2 = 0 := by
  unfold index
  omega

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (index z) := by
  have previous := Row314ShieldOutsideAtMiddle.explicit_location (catalogueK z)
  rw [index_eq] at previous
  obtain ⟨_, special, six, checked⟩ := previous
  refine ⟨Or.inl ⟨index_even z, ?_⟩, special, six, checked⟩
  rw [caller_eq]
  exact caller_shield z

theorem child_eq (z : ℕ) : E 7 (outerT z) = Row314D7Full.b (innerU z) := by
  change 91090+139968*outerT z=238775698+301989888*innerU z
  unfold outerT innerU
  omega

private def dForm : Form := ⟨23411673344586898,97387593162817536⟩

private theorem d_eq (z : ℕ) : D 7 (outerT z) = value dForm z := by
  change 161938+248832*(94086264405+391378894848*z)=23411673344586898+97387593162817536*z
  omega

private theorem free_contact : endpoint dForm 39 = endpoint (upper dForm) 39 := by
  decide +kernel

theorem d_meets (z : ℕ) : Row314SmallerTransfers.Meets (D 7 (outerT z)) (9*D 7 (outerT z)-1) := by
  rw [d_eq]
  refine ⟨39, 39, ?_⟩
  rw [← upper_value dForm z (by decide), endpoint_value _ _ _ (by decide +kernel),
    endpoint_value _ _ _ (by decide +kernel), free_contact]

/-- The outer comparison uses one free merge and the five-donor child certificate. -/
theorem cascade_cut (A : ℕ → Prop) (z : ℕ) : Row314D7Cascade.Cut A (index z) := by
  refine ⟨Or.inl (index_even z), 7, outerT z, caller_eq z, .merge (d_meets z), ?_⟩
  rw [child_eq]
  exact .full (innerU z)

#print axioms explicit
#print axioms cascade_cut
end CollatzConjecture.Row314D7Floor.NestedWitness
