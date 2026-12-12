import Collatz.Ledger.Row314NestedOriginAudit
import Collatz.Ledger.Row314NestedSiblingRule

namespace CollatzConjecture.Row314NestedOriginPurchasing
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim)
open AffineHelperChain (Chain)
open Row314CommonRank (Below parent)
open Row314NestedOriginAudit (Table Safe)
open Row314NestedSiblingRule (Certificate Mark Sourced price)
open Row314CompFiveData (header header_bound)
open Row314CompFiveGraph (book)
open ThreeLowPairRank (Q)
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

structure Purchase where
  index : ℕ
  owner : Claim
  circuit : Chain

def Purchase.matches (r : Purchase) (i : ℕ) (d : Claim) (f : Form) : Bool :=
  decide (r.index=i ∧ r.owner.form=d.form ∧ r.owner.fee=d.fee ∧ r.circuit.caller=f)

def routes (T : Table) (bank : List Purchase) (i : ℕ) : Bool :=
  match header i with
  | none => true
  | some d =>
    decide (d.form.slope%2304=0 ∧ d.form.constant%2304≠2098) ||
    (T.allowed d).all (fun f => bank.any (fun r => r.matches i d f))

/-- Recover a usable source from the actual discount witness. Each possible
height-two header must supply a certified purchase for every retained terminal form. -/
theorem marked_pay {T : Table} {bank : List Purchase} (safe : Safe T.node book)
    (exhaustive : (List.range 4865).all (routes T bank)=true)
    (certs : ∀ r∈bank, Certificate r.circuit r.index r.owner)
    {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) (marked : Mark extra (value T.target z))
    (below : Below (price extra) P (value T.target z)) : Q P (value T.target z) := by
  obtain ⟨_,h,guard,res,five,⟨⟨i,d,u⟩,chosen,used,_⟩,_⟩ := marked
  obtain ⟨contact,x,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at x
  cases Option.some.inj x
  change header i=some d at hdr
  change value d.form u=2098+2304*(h/8) at addr
  obtain ⟨f,listed,eq⟩ := Row314NestedOriginAudit.origins safe used hdr rfl
  have tested := List.all_eq_true.mp exhaustive i (List.mem_range.mpr (header_bound hdr))
  rw [routes,hdr] at tested
  rcases Bool.or_eq_true_iff.mp tested with off|live
  · obtain ⟨flat,wrong⟩ := of_decide_eq_true off
    have phase := congrArg (· % 2304) addr
    simp [value,Nat.add_mod,Nat.mul_mod,flat] at phase
    exact (wrong phase).elim
  obtain ⟨r,mem,registered⟩ := List.any_eq_true.mp (List.all_eq_true.mp live f listed)
  obtain ⟨idx,form,fee,physical⟩ := of_decide_eq_true registered
  have own : r.owner=d := by
    cases rc:r.owner with
    | mk rf rp =>
      rw [rc] at form fee
      cases d
      congr
  apply Row314NestedSiblingRule.pay inc inv (certs r mem) _ below
  refine ⟨h,u,⟨guard,res,five,?_⟩,?_⟩
  · simpa only [idx,own] using chosen
  · rw [physical]
    exact eq.symm

#print axioms marked_pay
end CollatzConjecture.Row314NestedOriginPurchasing
