import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314FootCallerCheapCore

/- The caller supplies its own Foot receipt. This reuses the original
   cheap-one books with an original-wallet price and does not transfer a
   conclusion from the earlier stratified rank. -/
namespace CollatzConjecture.PairedBuyerSupport
open Row314FootCallerCheap (Paired)
open Row314FootRank (Foot low)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (Funded Remaining)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Thin43Transport (Certificate Mark FloorInput source_price floor_price transfer)
open ThreeLowPairRank (Q)
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 4096

/-- All 199 paired callers use the same endpoint clock. The original
    clocks on the individual helpers need not coincide. -/
theorem books {f : Form} {gs : List Gate} (pair : Paired f gs) :
    Row314CheapOne.Book f 6 gs := by
  cases pair <;> decide +kernel

def Hit (b : ℕ) : Prop :=
  ∃ f gs, Paired f gs ∧ ∃ t, b = value f t

/-- The Foot hypothesis supplies Called for every gate at one common t.
    The price check is strict in the intercept, weak in the slope. -/
theorem certificate {b : ℕ} (hit : Hit b) (foot : Foot b) : Certificate b := by
  obtain ⟨f,gs,pair,t,rfl⟩ := hit
  obtain ⟨_,legal,allowed⟩ := books pair
  intro P inv ask
  apply replay inv legal t
  intro g mem
  obtain ⟨_,phase,flat,nr,small,rate⟩ :=
    of_decide_eq_true (List.all_eq_true.mp allowed g mem)
  have row := mod_val g.form t _ _ phase flat
  have input : FloorInput (value g.form t) := by
    refine ⟨by omega,row,low_at nr t,?_⟩
    exact Or.inl (Or.inl ⟨f,gs,pair,g,mem,t,foot,rfl⟩)
  apply ask _ input
  change value g.form t < low*value f t
  unfold value
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate)

theorem supported {h : ℕ} (src : Source h) (off : ¬ Mark (parent h))
    (hit : Hit (parent h)) : Supports old (parent h) (old (parent h)) := by
  obtain ⟨shield,_,price⟩ := source_price src off
  have foot := Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield)
  intro P inv below
  apply certificate hit foot P inv
  intro c ok small
  have row := ok.2.1
  refine below c ok.1 (by omega) ?_
  rw [floor_price ok,price]
  exact Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (src : Source h) (off : ¬ Mark (parent h)) (hit : Hit (parent h))
    (below : Below rank P (parent h)) : Q P (parent h) :=
  transfer inv (supported src off hit) below

def Outside (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬ Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬ Funded t) →
    (Hit (parent h) → Mark (parent h)) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ Outside P := by
  constructor
  · exact fun all h src np unf _ => all h src np unf
  · intro rest h src np unf
    by_cases hit : Hit (parent h)
    · by_cases tag : Mark (parent h)
      · exact rest h src np unf (fun _ => tag)
      exact pay inv src tag hit
    exact rest h src np unf (fun h' => (hit h').elim)

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant)

#print axioms books
#print axioms certificate
#print axioms supported
#print axioms pay
#print axioms open_steps_iff
end CollatzConjecture.PairedBuyerSupport
