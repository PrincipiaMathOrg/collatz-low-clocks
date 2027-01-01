import Collatz.Community.Ledger.WalletGraphPhysicalClocks
import Collatz.Community.Ledger.WalletAllLayerClocks

namespace CollatzConjecture.WalletGraphPaidDemand
open RayComponentCore WalletGraphPhysicalClocks WalletScaledReceipts WalletAllLayerClocks
open NativeUpperPathAPI (Form value)

def form (r : Ticket) (hi : Bool) : Form :=
  if hi then ⟨64*r.b0,64*r.bs,0⟩ else ⟨r.b0,r.bs,0⟩

private theorem pos {r : Ticket} (mem : r∈book) (hi : Bool) : 0<(form r hi).a :=by
  have :=(valid mem).pos
  cases hi <;> simp [form] <;> omega

private theorem physical_value (r : Ticket) (hi : Bool) (z : ℕ) :
    value (form r hi) z = if hi then A r z else B r z :=by
  cases hi <;> simp [value,form,A,B,Nat.mul_add,Nat.mul_assoc]

theorem seeds {r : Ticket} (mem : r∈book) (hi : Bool) {fs : List Form} (fp : ∀ f∈fs,0<f.a)
    {depth : ℕ} (ok : verify depth (link (form r hi)) (fs.map link)=true) :
    ∃ f∈fs,∀ j,¬Seen (value f 0) j :=by
  apply persistent_donor (pos mem hi) fp ok
  intro j
  rw [physical_value]
  have hb := (valid mem).opposite_b j
  have ha := (valid mem).opposite_a j
  cases hi <;> simpa [Seen,A,B] using ‹_›

theorem demand {fs : List Form} {f : Form} (positive : 0<f.a) (fp : ∀ q∈fs,0<q.a)
    {fuel z m : ℕ} (ok : verify fuel (link f) (fs.map link)=true) (bound : fuel ≤ m)
    (difficult : ¬Seen (value f z) (m+clock f)) :
    ∃ q∈fs,¬Seen (value q z) (m+clock q) :=by
  by_contra! h
  exact difficult (physical positive fp ok bound h)

theorem all_layers : ∃ D,∀ d≥D,∀ r∈book,∃ z,d≤z ∧
    B r z=r.b0+9*2^(2^(d+1)+4) ∧ ∀ hi : Bool,∀ fs : List Form,
    (∀ f∈fs,0<f.a) → ∀ depth,verify depth (link (form r hi)) (fs.map link)=true →
    depth≤horizon (value (form r hi) z) →
    ∃ f∈fs,¬Seen (value f z) (horizon (value (form r hi) z)+clock f) :=by
  obtain ⟨D,main⟩:=loglog
  refine ⟨D,?_⟩
  intro d dd r mem
  obtain ⟨z,z_big,shape,hb,ha⟩:=main d dd r mem
  refine ⟨z,z_big,shape,?_⟩
  intro hi fs fp depth ok bound
  apply demand (pos mem hi) fp ok bound
  have c : clock (form r hi)=0 :=by cases hi <;> rfl
  rw [c,Nat.add_zero,physical_value]
  cases hi
  · exact hb _ _ le_rfl le_rfl
  · exact ha _ _ le_rfl le_rfl

#print axioms seeds
#print axioms all_layers
end CollatzConjecture.WalletGraphPaidDemand
