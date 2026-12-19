import Collatz.Community.Ledger.Row314CrossedMiddleInventory
import Collatz.Community.Ledger.Row314MiddleTwoHelpers

namespace CollatzConjecture.Row314MiddleLast
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (Kept weight)
open Original54Crossed (B)
open Row314CrossedMiddleInventory
open Row314MiddleTwoHelpers
open Row314CrossedH2Kept
set_option maxHeartbeats 6000000

def Last (v : Fin 36) (q : ℕ) : Prop := v=15 ∧ q%967458816=699858423

theorem paid_except_last {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (h : Eight v) (off : ¬Last v q)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  by_cases a : Pending v q
  · rcases a with ⟨rfl,ha⟩|⟨rfl,ha|ha|ha|ha⟩
    · rw [show q=48768888+129140163*(q/129140163) by omega] at below ⊢
      exact (Cell32Row0.full inv L _).1 below
    · exact (off ⟨rfl,ha⟩).elim
    · rw [show q=13506085517+33059881728*(q/33059881728) by omega] at below ⊢
      exact (Cell15Row1.full inv L _).1 below
    · rw [show q=322609177229+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Row3.full inv L _).1 below
    · rw [show q=223429532045+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Row4.full inv L _).1 below
  exact paid_except inv L v q h a below

def LastPay (L : ℕ) (P : ℕ → Prop) :=
  ∀ k : ℕ, let b:=B 15 (699858423+967458816*k)
           TriplingAgreementBelowWith (weight L) P b → Q P b

theorem demand_iff_last {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Demand L P (fun _ _ => True) ↔ LastPay L P := by
  constructor
  · exact fun h k => h 15 _ (.inl rfl) trivial
  intro h v q e _
  by_cases a : Last v q
  · obtain ⟨rfl,ha⟩:=a
    rw [show q=699858423+967458816*(q/967458816) by omega]
    exact h _
  exact paid_except_last inv L v q e a

def FloorCell (v : Fin 36) : Prop := v=18 ∨ v=20 ∨ v=28 ∨ v=31 ∨ v=34

theorem paid_elsewhere {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val) (nf : ¬FloorCell v) (off : ¬Last v q)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  by_cases e : Eight v
  · exact paid_except_last inv L v q e off below
  apply CrossedKept2629.paid_of_not_kept inv L v q hv _ below
  have a : v=13 ∨ v=14 ∨ v=16 ∨ v=17 ∨ v=21 ∨ v=23 ∨ v=24 ∨ v=25 ∨ v=30 ∨ v=35 := by
    unfold Eight Six at e
    unfold FloorCell at nf
    omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact crossed_not_kept_13 q
  · exact crossed_not_kept_14 q
  · exact crossed_not_kept_16 q
  · exact crossed_not_kept_17 q
  · exact crossed_not_kept_21 q
  · exact crossed_not_kept_23 q
  · exact crossed_not_kept_24 q
  · exact crossed_not_kept_25 q
  · exact crossed_not_kept_30 q
  · exact crossed_not_kept_35 q
#print axioms paid_except_last
#print axioms demand_iff_last
#print axioms paid_elsewhere
end CollatzConjecture.Row314MiddleLast
