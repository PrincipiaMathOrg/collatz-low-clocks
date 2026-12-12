import Collatz.Community.Ledger.Row314MiddleComplete22
import Collatz.Community.Ledger.Row314MiddleFourParallel
import Collatz.Community.Ledger.MiddleCrossed27
import Collatz.Community.Ledger.Row314MiddleFull19Cut

namespace CollatzConjecture.Row314CrossedMiddleInventory
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (Kept weight)
open Original54Crossed (B)
open Row314MiddleFourParallel
open Row314CrossedH2Kept
set_option maxHeartbeats 5000000

def Six (v : Fin 36) : Prop := v=19 ∨ v=22 ∨ v=26 ∨ v=27 ∨ v=29 ∨ v=33
def Eight (v : Fin 36) : Prop := v=15 ∨ v=32 ∨ Six v

def Pending (v : Fin 36) (q : ℕ) : Prop :=
  (v=32 ∧ q%129140163=48768888) ∨
  (v=15 ∧ (q%967458816=699858423 ∨ q%33059881728=13506085517 ∨
    q%892616806656=322609177229 ∨ q%892616806656=223429532045))

theorem six_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (h : Six v)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  rcases h with rfl|rfl|h
  · by_cases m : Kept (B 19 q)
    · have e : q=1730890+43046721*(q/43046721) := by
        by_contra a
        exact crossed_not_kept_off_19 q (by omega) m
      rw [e] at below ⊢
      exact Row314MiddleFull19Cut.paid inv L _ below
    exact CrossedKept2629.paid_of_not_kept inv L 19 q (by decide) m below
  · by_cases m : Kept (B 22 q)
    · exact (Row314MiddleComplete22.kept_paid inv L q m).1 below
    exact CrossedKept2629.paid_of_not_kept inv L 22 q (by decide) m below
  exact MiddleCrossed27.four_paid inv L v q h below

theorem paid_except {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (h : Eight v) (off : ¬Pending v q)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  rcases h with rfl|rfl|h
  · by_cases a : q%892616806656=818507403149
    · rw [show q=818507403149+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Form2.full15 inv L _).1 below
    have f : ¬(q%967458816=699858423 ∨ q%33059881728=13506085517 ∨
        q%892616806656=322609177229 ∨ q%892616806656=223429532045) :=
      fun H => off (.inr ⟨rfl,H⟩)
    exact CrossedKept2629.paid_of_not_kept inv L 15 q (by decide)
      (crossed_not_kept_off_15 q (by omega)) below
  · by_cases a : q%3486784401=1704207603
    · rw [show q=1704207603+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form1.full32 inv L _).1 below
    by_cases b : q%3486784401=2091628092
    · rw [show q=2091628092+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form2.full32 inv L _).1 below
    by_cases c : q%3486784401=2866469070
    · rw [show q=2866469070+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form3.full32 inv L _).1 below
    have f : q%129140163≠48768888 := fun H => off (.inl ⟨rfl,H⟩)
    exact CrossedKept2629.paid_of_not_kept inv L 32 q (by decide)
      (crossed_not_kept_off_32 q (by omega)) below
  exact six_paid inv L v q h below

def Demand (L : ℕ) (P : ℕ → Prop) (C : Fin 36 → ℕ → Prop) :=
  ∀ v q, Eight v → C v q → TriplingAgreementBelowWith (weight L) P (B v q) → Q P (B v q)

theorem demand_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Demand L P (fun _ _ => True) ↔ Demand L P Pending := by
  constructor
  · exact fun h v q e _ => h v q e trivial
  intro h v q e _
  by_cases a : Pending v q
  · exact h v q e a
  exact paid_except inv L v q e a

#print axioms six_paid
#print axioms paid_except
#print axioms demand_iff
end CollatzConjecture.Row314CrossedMiddleInventory
