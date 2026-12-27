import Collatz.Community.Ledger.Row314BoardChargePartition
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314Axis40OriginalSliceSupport

namespace CollatzConjecture.Row314BoardOriginalRemaining

open Row314BoardChargePartition (cell Member packet charge)
open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open ThreeLowPairRank (Q)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Exactly the original callback at h=2u, including both exclusions. -/
def Required (P : ℕ → Prop) (u : ℕ) : Prop :=
  let h := 2*u
  Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → Below weight P (parent h) → Q P (parent h)

def Family (P : ℕ → Prop) (i : Fin 34) : Prop :=
  ∀ j : ℕ, Required P ((cell i.castSucc).residue + (cell i.castSucc).stride*j)

theorem family_iff_coefficient (P : ℕ → Prop) (i : Fin 34) :
    Family P i ↔ ∀ u : ℕ,
      0 < (PowerSeries.coeff (u^2) (packet i.castSucc (charge u))).re → Required P u := by
  have detects (u : ℕ) :
      0 < (PowerSeries.coeff (u^2) (packet i.castSucc (charge u))).re ↔ Member i.castSucc u := by
    rw [Row314BoardChargePartition.coefficient]
    split <;> simp_all
  constructor
  · intro all u hu
    have h := (detects u).mp hu
    change u % (cell i.castSucc).stride = (cell i.castSucc).residue at h
    have eqn := Nat.mod_add_div u (cell i.castSucc).stride
    rw [h] at eqn
    rw [← eqn]
    exact all _
  · intro all j
    apply all
    apply (detects _).mpr
    change (_ + _*_) % _ = _
    rw [Nat.add_mul_mod_self_left]
    have shapes : ∀ k : Fin 35, (cell k).residue < (cell k).stride := by decide +kernel
    exact Nat.mod_eq_of_lt (shapes _)

theorem axis {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : Member 34 u) : Required P u := by
  intro _ _ _ _ below
  apply Row314Axis40OriginalSliceSupport.pay _ inv below
  change u % 4076863488 = 2070768803 at hu
  change (82+288*(2*u)) % 2348273369088 = 1192762830610
  omega

/-- All guarded parameters, including buyers outside direct images. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, Family P i := by
  constructor
  · intro paid i j
    exact paid _
  · intro rows h guard cb unpaid uncovered below
    have own : parent h % 576 = 82 := cb.elim (fun a => a.2.1) (fun a => a.1.1)
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, h=2*u := ⟨h/2, by unfold parent at own; omega⟩
    obtain ⟨i, member, _⟩ := Row314BoardChargePartition.total u
    have pay : Required P u := by
      by_cases last : i=34
      · subst i
        exact axis inv member
      · have bound : i.val < 34 := by
          have hi := i.isLt
          have hn : i.val ≠ 34 := fun e => last (Fin.ext e)
          omega
        let j : Fin 34 := ⟨i.val,bound⟩
        have eqn : j.castSucc = i := Fin.ext rfl
        apply (family_iff_coefficient P j).mp (rows j)
        rw [eqn, Row314BoardChargePartition.coefficient]
        simp [member]
    exact pay guard cb unpaid uncovered below

/-- Entries with full computational certificates on the family ledger. The
corresponding kernel proofs can be supplied one by one to nineteen_suffice. -/
def Catalogued (i : Fin 34) : Prop :=
  i.val = 15 ∨ (19 ≤ i.val ∧ i.val < 24) ∨ (24 ≤ i.val ∧ i.val ≠ 28)

instance (i : Fin 34) : Decidable (Catalogued i) := by unfold Catalogued; infer_instance

theorem catalogue_count : (Finset.univ.filter Catalogued).card = 15 := by decide +kernel

theorem outstanding_count : (Finset.univ.filter (fun i : Fin 34 => ¬ Catalogued i)).card = 19 :=
  by decide +kernel

theorem nineteen_suffice {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (catalogue : ∀ i : Fin 34, Catalogued i → Family P i) :
    Remaining P ↔ ∀ i : Fin 34, ¬Catalogued i → Family P i := by
  rw [remaining_iff inv]
  exact ⟨fun all i _ => all i, fun rest i => by
    by_cases ready : Catalogued i
    · exact catalogue i ready
    · exact rest i ready⟩

end CollatzConjecture.Row314BoardOriginalRemaining
