-- Community port of Collatz/Ledger/Row314Ray40CommonBudget.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314Ray40Expanded

namespace CollatzConjecture.Row314Ray40CommonBudget
open Row314Ray40Expanded (caller leaves)
open Row314ResidualBuyerRank (rank Live Source Purchased)
open Row314CommonRank (Below parent)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private def valid (f : Form) : Bool :=
  decide (0<f.constant ∧ 0<f.slope ∧ f.constant%9=1 ∧ f.slope%9=0)

private theorem checked : leaves.length=39 ∧ leaves.all valid=true := by decide +kernel

private theorem leaf {f : Form} (mem : f∈leaves) :
    0<f.constant ∧ 0<f.slope ∧ f.constant%9=1 ∧ f.slope%9=0 :=
  of_decide_eq_true (List.all_eq_true.mp checked.2 f mem)

/-- Exact caller prices for all 39 terminal requests of the eight-stage book. -/
def Funded (t : ℕ) : Prop := ∀ f∈leaves, rank (value f t)<rank (value caller t)

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {t : ℕ} (funds : Funded t)
    (below : Below rank P (value caller t)) : Q P (value caller t) := by
  apply Row314Ray40Expanded.transfer inv t
  intro f mem
  obtain ⟨fp,_,unit,flat⟩ := leaf mem
  exact below _ (Nat.add_pos_left fp _) (mod_val f t 9 1 unit flat) (funds f mem)

/-- For one binary parameter progression all 39 terminals can be paid at
    each still-live original caller, including every height-one terminal. -/
theorem shared_progression :
    ∃ m r : ℕ, 0<r ∧ ∀ z, let t := r+2^m*z; Live (value caller t) → Funded t := by
  obtain ⟨m,r,rp,menu⟩ := Row314ResidualBuyerRank.menu (a:=caller.constant) (s:=caller.slope)
    (by decide) leaves (fun f hf => ⟨(leaf hf).1,(leaf hf).2.1⟩)
  exact ⟨m,r,rp,fun z live f hf => (menu z f hf).2 live⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Funded t) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314ResidualBuyerRank.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h s outside _; exact prior h s outside
  intro rest h s outside
  by_cases hit : ∃ t, parent h=value caller t ∧ Funded t
  · obtain ⟨t,eq,funds⟩ := hit
    rw [eq]
    exact pay inv funds
  exact rest h s outside (fun t eq funds => hit ⟨t,eq,funds⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ResidualBuyerRank.open_steps_iff.trans (remaining_iff invariant)

#print axioms pay
#print axioms shared_progression
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray40CommonBudget
