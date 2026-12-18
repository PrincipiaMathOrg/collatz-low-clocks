import Collatz.Community.Ledger.Row314JointUnit
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314DyadicAnchor

namespace CollatzConjecture.Row314TerminalEdge

open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314EnvelopeFootprintBatch (Header Node)
open Row314AffineTerminals (Terminal)
open Row314OrbitSource (Orbit invariant self)
open Row314UnitSingle (Root)
open Row314UnitContacts (room fits)
open Row314DyadicAnchor (contact)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

set_option maxHeartbeats 28000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096

abbrev Graph := ℕ → Option Node

def sub (f p : Form) : Form :=
  ⟨f.constant+f.slope*p.constant,f.slope*p.slope⟩

theorem subst_value (f p : Form) (u : ℕ) :
    value (sub f p) u=value f (value p u) := by
  simp only [sub,value]
  ring

def Primitive (G : Graph) (f : Form) :=
  ∃ i n, G i=some n ∧ ∃ e∈n.edges, e.prior=none ∧ e.gate.form=f

variable {G : Graph} {H : Header} {b n u i j h : ℕ} {f x z p : Form}

/-- A terminal in a nested call has the *same* primitive origin for
every value of the invoking parameter, with an affine change of input. -/
theorem route (hit : Terminal G H i u b) :
    ∃ f p, Primitive G f ∧ b=value f (value p u) ∧
      ∀ v, Terminal G H i v (value f (value p v)) := by
  induction hit with
  | @primitive i u n e key mem bare =>
    have one (w : ℕ) : value ⟨0,1⟩ w=w := by simp [value]
    refine ⟨e.gate.form,⟨0,1⟩,⟨i,n,key,e,mem,bare,rfl⟩,by rw [one],?_⟩
    intro v
    rw [one]
    exact .primitive key mem bare
  | @via i u n e k d j c key mem ref dep member index child ih =>
    obtain ⟨f,p,hf,eq,all⟩ := ih
    let w : Form := ⟨offset d.form e.gate.form,stride d.form e.gate.form⟩
    refine ⟨f,sub p w,hf,?_,?_⟩
    · rw [subst_value]
      exact eq
    intro v
    rw [subst_value]
    exact .via key mem ref dep member index (all (value w v))

/-- Both clocks are checked on the full progression. Reverse steps
need no separate implementation in the proof kernel. -/
def Test (f x z : Form) (i j : ℕ) : Prop :=
  16*x.constant+2=81*f.constant ∧ 16*x.slope=81*f.slope ∧
  2^i ∣ x.slope ∧ 2^j ∣ z.slope ∧ fits x z 1 ∧ endpoint x i=endpoint z j

instance (f x z : Form) (i j : ℕ) : Decidable (Test f x z i j) := by
  unfold Test
  infer_instance

def Drop (f : Form) := ∃ x z i j, Test f x z i j

theorem witness (e : 16*n+2=81*value f u) (t : Test f x z i j) :
    0 < value z u ∧ value z u%3≠0 ∧ value z u < n ∧ Orbit n (value z u) := by
  obtain ⟨c,s,a,b,w,h⟩ := t
  have eq : value x u=n := by
    have step : 16*value x u+2=81*value f u := by
      unfold value
      rw [Nat.mul_add, Nat.mul_add 81,← Nat.mul_assoc 16,← Nat.mul_assoc 81,s]
      omega
    omega
  obtain ⟨pos,good,small⟩ := room w u
  rw [one_mul,eq] at small
  have line := contact (invariant n) x z i j u a b h
  rw [eq] at line
  exact ⟨pos,good,small,line.mp (self n)⟩

theorem excludes (d : Drop f) (e : 16*n+2=81*value f u) : ¬Root n := by
  rintro r
  obtain ⟨x,z,i,j,t⟩ := d
  obtain ⟨a,b,c,h⟩ := witness e t
  exact r.2.2 _ a b c h

def Retained (f : Form) (u : ℕ) :=
  ¬Drop f ∧ ∀ p v, u=value p v → ¬Drop (sub f p)

theorem retained (r : Root n) (e : 16*n+2=81*value f u) : Retained f u := by
  refine ⟨fun d => excludes d e r,?_⟩
  intro p v addr d
  apply excludes (n:=n) (u:=v) d _ r
  rw [subst_value,←addr]
  exact e

def Trace (G : Graph) (H : Header) (i u b : ℕ) :=
  ∃ f p, Primitive G f ∧ b=value f (value p u) ∧
    (∀ v, Terminal G H i v (value f (value p v))) ∧
    Retained f (value p u) ∧ Retained (sub f p) u

theorem necessary (hit : Terminal G H i u b)
    (r : Root n) (e : 16*n+2=81*b) : Trace G H i u b := by
  obtain ⟨f,p,w,rfl,all⟩ := route hit
  refine ⟨f,p,w,rfl,all,retained r e,retained r ?_⟩
  rw [subst_value]
  exact e

def Selected (h b : ℕ) :=
  ∃ z, Row314CompFiveLocate.pick (h/8)=some z ∧
    Trace Row314CompFiveGraph.book.get Row314CompFiveData.header z.index z.parameter b ∧
    b ≤ z.claim.fee*Row314CommonRank.parent h

theorem selected (t : Row314CostedPointed.terminal h b) (r : Root n)
    (e : 16*n+2=81*b) : Selected h b := by
  obtain ⟨z,hit,used,le⟩ := t
  exact ⟨z,hit,necessary used r e,le⟩

theorem original (h : Selected i b) : Row314CostedPointed.terminal i b := by
  obtain ⟨z,pick,⟨f,p,_,rfl,all,_⟩,le⟩ := h
  exact ⟨z,pick,all _,le⟩

#print axioms route
#print axioms witness
#print axioms excludes
#print axioms retained
#print axioms necessary
#print axioms selected
#print axioms original
end CollatzConjecture.Row314TerminalEdge
