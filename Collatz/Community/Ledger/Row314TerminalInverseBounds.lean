import Collatz.Community.Ledger.Row314FiniteSourceAntichain

namespace CollatzConjecture.Row314TerminalInverseBounds

open ThreeHeightSixGateCertificates (value)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314NestedSiblingRule (Owner)
open Row314CommonRank (parent)
open Row314FiniteSourceAntichain (owner_address)
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- Check the inverse-radius coefficient inequality only on literal
unreferenced edges. -/
def PrimitiveInverse : Prop :=
  ∀ i n e, book.get i = some n → e ∈ n.edges → e.prior = none →
    2*n.claim.form.constant ≤ 9*e.gate.form.constant+2 ∧ 2*n.claim.form.slope ≤ 9*e.gate.form.slope

/-- On each actual reference, the child caller after rebasing is at least the
parent caller, coefficient by coefficient. -/
def ReferenceMonotone : Prop :=
  ∀ i n e k, book.get i = some n → e ∈ n.edges → e.prior = some k →
    n.claim.form.constant ≤ e.gate.form.constant ∧ n.claim.form.slope ≤ e.gate.form.slope


/-- An explicit terminal tree and its checked rebases propagate the inverse
radius from the primitive edge to the original caller. -/
theorem terminal_inverse (primitive : PrimitiveInverse) (references : ReferenceMonotone)
    {i u c d} (used : Used i u c) (known : header i = some d) :
    2 * value d.form u ≤ 9*c+2 := by
  induction used generalizing d with
  | @primitive i u n e found member bare =>
    have valid : n.Valid header i := by simpa only [Nat.zero_add] using book.valid i n found
    obtain ⟨constant,slope⟩ := primitive i n e found member bare
    rw [matches_eq valid.1 known]
    unfold value
    calc
      _ = 2*n.claim.form.constant+(2*n.claim.form.slope)*u := by ring
      _ ≤ (9*e.gate.form.constant+2)+(9*e.gate.form.slope)*u :=
        Nat.add_le_add constant (Nat.mul_le_mul_right u slope)
      _ = _ := by ring
  | @via i u n e k dst j c found member ref dep childMember childHeader childUsed ih =>
    have valid : n.Valid header i := by simpa only [Nat.zero_add] using book.valid i n found
    obtain ⟨matchHeader,_,_,_,edges,_⟩ := valid
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp edges e member)
    simp only [Cost,ref,dep] at cost
    obtain ⟨rebased,_,_⟩ := cost
    have later := ih childHeader
    rw [rebase_at rebased u] at later
    rw [matches_eq matchHeader known]
    obtain ⟨constant,slope⟩ := references i n e k found member ref
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add constant (Nat.mul_le_mul_right u slope))).trans later

theorem owner_radius_of_edge_checks (primitive : PrimitiveInverse) (references : ReferenceMonotone)
    {extra i d h z c} (owner : Owner extra i d h z) (hit : Used i z c) : 576*h+162 ≤ 9*c := by
  obtain ⟨known,address⟩ := owner_address owner
  have scaled := terminal_inverse primitive references hit known
  rw [address] at scaled
  unfold parent at scaled
  omega


end CollatzConjecture.Row314TerminalInverseBounds
