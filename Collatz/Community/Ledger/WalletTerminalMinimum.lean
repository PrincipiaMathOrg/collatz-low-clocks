import Collatz.Community.Ledger.Row314AffineTerminals
namespace CollatzConjecture.WalletTerminalMinimum
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Claim Edge)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (Form value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

def Bounds (f g : Form) := f.constant ≤ g.constant ∧ f.slope ≤ g.slope
instance (f g : Form) : Decidable (Bounds f g) := by unfold Bounds;infer_instance

def compose (f : Form) (a b : ℕ) : Form := ⟨f.constant+f.slope*a,f.slope*b⟩

def edge (header : Header) (floor : ℕ→Form) (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => decide (Bounds (floor i) e.gate.form)
  | some k => match (n.claims header)[k]? with
    | none => false
    | some d => n.deps.all fun j => match header j with
      | none => true
      | some c => if c.form=d.form ∧ c.fee=d.fee then
          decide (Bounds (floor i) (compose (floor j) (offset d.form e.gate.form) (stride d.form e.gate.form)))
        else true

def check (header : Header) (floor : ℕ→Form) (i : ℕ) (n : Node) :=
  decide (2*n.claim.form.constant ≤ 9*(floor i).constant+2 ∧ 2*n.claim.form.slope ≤ 9*(floor i).slope) &&
  n.edges.all (edge header floor i n)

theorem Bounds.at_input {f g : Form} (h : Bounds f g) (u : ℕ) : value f u ≤ value g u :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

theorem minimum {g : ℕ→Option Node} {header : Header} {floor : ℕ→Form}
    (cert : ∀ i n,g i=some n → check header floor i n=true)
    {i u c : ℕ} (w : Terminal g header i u c) : value (floor i) u ≤ c :=by
  induction w with
  | primitive found mem bare =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert _ _ found)).2 _ mem
    simp only [edge,bare,decide_eq_true_eq] at h
    exact h.at_input _
  | via found mem prior hdep member same child ih =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert _ _ found)).2 _ mem
    simp only [edge,prior,hdep] at h
    have sub := List.all_eq_true.mp h _ member
    simp [same] at sub
    apply (sub.at_input _).trans
    convert ih using 1 <;> dsimp [compose,value] <;> ring

theorem radius {g : ℕ→Option Node} {header : Header} {floor : ℕ→Form}
    (cert : ∀ i n,g i=some n → check header floor i n=true)
    {i u c : ℕ} {n : Node} (found : g i=some n) (w : Terminal g header i u c) :
    2*value n.claim.form u ≤ 9*c+2 :=by
  obtain ⟨constant,slope⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (cert _ _ found)).1
  have a := Nat.mul_le_mul_right u slope
  have b := Nat.mul_le_mul_left 9 (minimum cert w)
  dsimp only [value] at b ⊢
  simp only [Nat.mul_add,←Nat.mul_assoc] at b ⊢
  omega
#print axioms minimum
#print axioms radius
end CollatzConjecture.WalletTerminalMinimum
