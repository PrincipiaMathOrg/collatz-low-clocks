import Collatz.Community.Ledger.Row314OffRayExactExchange

/-! A comparison-only certificate for the crossing off-ray helper
must use a gate that still crosses the old unpaid cut. -/
namespace CollatzConjecture.Row314CrossingMenuObstruction

open Relation
open Row314AllPriorReceipts (Paid)
open Row314ExternalBudget (previous)
open Row314OffRayTwoGate (buyer leftHelper rightHelper)
open ThreeLowPairRank (Q)
open private UnpaidEdge from Collatz.Community.Ledger.Row314OffRayFullReceiptReplay
open private class_step comparison_below_of_unpaid
  from Collatz.Community.Ledger.Row314OffRayExactExchange

def Side (W : ℕ → ℕ) (B : ℕ) : ℕ → Prop :=
  EqvGen (UnpaidEdge W B) B

/-- This covers finite lists of admissible comparisons and also any
predicate of admissible comparison indices. -/
theorem crossing_menu {W : ℕ → ℕ} {B c : ℕ} {D : ℕ → Prop}
    (crossing : ¬Q (Side W B) c)
    (eligible : ∀ d, D d → 0 < d ∧ d % 9 = 1)
    (certificate : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ d, D d → Q P d) → Q P c) :
    ∃ d, D d ∧ ¬Q (Side W B) d ∧ (d=B ∨ Paid W d ∧ W B < W d) := by
  classical
  have inv (n : ℕ) : Side W B n ↔ Side W B (shortcutStep n) :=
    class_step (.inl rfl : UnpaidEdge W B n (shortcutStep n))
  have unpaid {d : ℕ} (distinct : d ≠ B) (pos : 0 < d) (unit : d % 9 = 1)
      (noPay : ¬Paid W d) : Q (Side W B) d :=
    class_step (.inr ⟨noPay,distinct,pos,unit,rfl⟩ : UnpaidEdge W B d (9*d-1))
  have below := comparison_below_of_unpaid inv
    (fun d pos unit lt noPay =>
      unpaid (fun eq => by subst d; exact (Nat.lt_irrefl _) lt) pos unit noPay :
      ∀ d, 0 < d → d % 9 = 1 → W d < W B → ¬Paid W d → Q (Side W B) d)
  by_contra none
  apply crossing
  apply certificate (Side W B) inv
  intro d hd
  by_contra sep
  by_cases eq : d=B
  · exact none ⟨d,hd,sep,Or.inl eq⟩
  have adm := eligible d hd
  have pay : Paid W d := by
    by_contra noPay
    exact sep (unpaid eq adm.1 adm.2 noPay)
  have dear : W B < W d := by
    by_contra notDear
    have le : W d ≤ W B := Nat.le_of_not_gt notDear
    exact sep (pay (Side W B) inv
      (fun x xp xu lt => below x xp xu (lt.trans_le le)))
  exact none ⟨d,hd,sep,Or.inr ⟨pay,dear⟩⟩

theorem not_all_strictly_cheaper {W : ℕ → ℕ} {B c : ℕ} {D : ℕ → Prop}
    (crossing : ¬Q (Side W B) c)
    (eligible : ∀ d, D d → 0 < d ∧ d % 9 = 1)
    (certificate : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ d, D d → Q P d) → Q P c) :
    ¬∀ d, D d → W d < W B := by
  intro cheap
  obtain ⟨d,hd,_,eq | ⟨_,dear⟩⟩ := crossing_menu crossing eligible certificate
  · exact (Nat.lt_irrefl (W B)) (eq ▸ cheap d hd)
  · exact (Nat.lt_asymm dear) (cheap d hd)

/-- On the exact affine off-ray pair, the existing exchange theorem
supplies a crossing helper. An independent comparison menu for that
helper cannot consist entirely of cheaper admissible comparisons. -/
theorem actual_crossing_helper (t : ℕ) (unpaid : ¬Paid previous (buyer t)) :
    ∃ c, (c=leftHelper t ∨ c=rightHelper t) ∧ previous (buyer t)<previous c ∧
      Paid previous c ∧ ¬Q (Side previous (buyer t)) c ∧
      ∀ D : ℕ → Prop, (∀ d, D d → 0 < d ∧ d % 9 = 1) →
        (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
          (∀ d, D d → Q P d) → Q P c) →
        ∃ d, D d ∧ ¬Q (Side previous (buyer t)) d ∧
          (d=buyer t ∨ Paid previous d ∧ previous (buyer t)<previous d) := by
  obtain ⟨c,occurs,dear,paid,crossing⟩ :=
    Row314UnpaidForest.one_actual_offray_helper_crosses_old_cut t unpaid
  exact ⟨c,occurs,dear,paid,crossing,fun _ eligible cert =>
    crossing_menu crossing eligible cert⟩

#print axioms crossing_menu
#print axioms not_all_strictly_cheaper
#print axioms actual_crossing_helper
end CollatzConjecture.Row314CrossingMenuObstruction
