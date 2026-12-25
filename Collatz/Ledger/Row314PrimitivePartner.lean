import Collatz.Ledger.Row314NestedOriginAudit

namespace CollatzConjecture.Row314PrimitivePartner
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314NestedOriginAudit (Safe)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- At the same local parameter, hitting the target form at outer parameter t
forces this partner to hit the requested helper at exactly that same t. -/
def aligns (target helper f g : Form) : Bool :=
  decide (target.slope*g.constant + helper.slope*target.constant =
      helper.slope*f.constant + target.slope*helper.constant ∧
    target.slope*g.slope = helper.slope*f.slope)

theorem align_at {target helper f g : Form} {u t : ℕ} (positive : 0<target.slope)
    (matched : aligns target helper f g=true) (hit : value f u=value target t) :
    value g u=value helper t := by
  obtain ⟨base,slope⟩ := of_decide_eq_true matched
  have align : target.slope*value g u + helper.slope*target.constant =
      helper.slope*value f u + target.slope*helper.constant := by
    unfold value
    calc
      _ = target.slope*g.constant + helper.slope*target.constant + (target.slope*g.slope)*u := by ring
      _ = helper.slope*f.constant + target.slope*helper.constant + (helper.slope*f.slope)*u := by rw [base,slope]
      _ = _ := by ring
  rw [hit] at align
  apply Nat.eq_of_mul_eq_mul_left positive
  unfold value at align ⊢
  nlinarith only [align]

def backed (target helper : Form) (n : Node) (e : Edge) : Bool :=
  e.prior.isSome || decide (Avoids e.gate.form.constant e.gate.form.slope target.slope
      (target.constant%target.slope)) ||
    n.edges.any (fun other => other.prior.isNone && aligns target helper e.gate.form other.gate.form)

def test (target helper : Form) (n : Node) : Bool := n.edges.all (backed target helper n)

/-- Only the last primitive gate needs a partner. Every ancestor inherits
both terminal references at its identical rebased parameter. -/
theorem follows {target helper : Form} (positive : 0<target.slope)
    (safe : Safe (test target helper) book) {i u c : ℕ} (used : Used i u c) :
    ∀ {t : ℕ}, c=value target t → Used i u (value helper t) := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro t hit
    have checked := List.all_eq_true.mp (safe _ _ found) e mem
    simp only [backed,bare,Option.isSome_none,Bool.false_or] at checked
    rcases Bool.or_eq_true_iff.mp checked with apart | paired
    · exfalso
      apply (avoids_at (of_decide_eq_true apart) u)
      change value e.gate.form u%target.slope=_
      rw [hit]
      simp [value,Nat.add_mod]
    · obtain ⟨g,member,cert⟩ := List.any_eq_true.mp paired
      obtain ⟨prim,comp⟩ := Bool.and_eq_true_iff.mp cert
      rw [←align_at positive comp hit]
      exact Row314AffineTerminals.Terminal.primitive found member (by simpa using prim)
  | @via i u n e k dst j c found mem ref dep member child _ ih =>
    intro t hit
    exact Row314AffineTerminals.Terminal.via found mem ref dep member child (ih hit)

#print axioms align_at
#print axioms follows
end CollatzConjecture.Row314PrimitivePartner
