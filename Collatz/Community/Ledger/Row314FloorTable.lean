import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314FloorTable
open ThreeHeightSixGateCertificates (Form value Gate Avoids)
open Row314FootInterior (Receipt)
open Row314FootRank (Foot CompanionBook)
open Row314PositiveFloor (Ticket)
open Row314JointInterior (PathData)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314FootCallerCheap (Paired)
open private avoids_at mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 65000
set_option maxHeartbeats 30000000

/-- All four Floor tags share these finite residue checks. -/
def Low (x : Form) :=
  x.constant%2304=2098 ∧ x.slope%2304=0 ∧
  Avoids x.constant x.slope 2304 1522 ∧
  Avoids x.constant x.slope 4608 370 ∧
  Avoids x.constant x.slope 9216 2674 ∧
  Avoids x.constant x.slope 9437184 6010930

instance (x : Form) : Decidable (Low x) := by unfold Low;infer_instance

def Align (x f : Form) :=
  x.constant%f.slope=f.constant%f.slope ∧ x.slope%f.slope=0

instance (x f : Form) : Decidable (Align x f) := by unfold Align;infer_instance

def sub (f p : Form) : Form := ⟨value f p.constant,f.slope*p.slope⟩

variable {x f a p : Form} {n : ℕ} {rs : List Receipt} {gs bs : List Gate}
  {r : Receipt} {g e : Gate}

theorem subst_value (f p : Form) (n : ℕ) :
    value (sub f p) n=value f (value p n) := by
  simp only [sub,value]
  ring

theorem fixed (h : Align x f) (n : ℕ) : value x n%f.slope=f.constant%f.slope :=
  mod_val x n _ _ h.1 h.2

theorem pay (l : Low x) (h : Floor LowDonors (value x n)) : Ticket (value x n) := by
  obtain ⟨a,b,c,d,e,f⟩ := l
  refine ⟨mod_val x n _ _ a b,?_,h⟩
  unfold Row314OwnThreeFourFive.Raised
  rintro (v|v|v|v)
  · exact avoids_at c n v
  · exact avoids_at d n v
  · exact avoids_at e n v
  exact avoids_at f n v

theorem interior (tag : PathData rs) (mem : r∈rs) (l : Low x)
    (ok : Align x r.gate.form) (n : ℕ) : Ticket (value x n) :=
  pay l (.inl (.inr (.inl ⟨rs,tag,r,mem,fixed ok n⟩)))

theorem foot (tag : CompanionBook bs) (mem : e∈bs) (ok : Align x e.form) (n : ℕ) :
    Foot (value x n) := ⟨bs,tag,e,mem,fixed ok n⟩

/-- Keep the same recentered index for the buyer and helper. -/
theorem paired (tag : Paired a gs) (mem : g∈gs) (book : CompanionBook bs) (pick : e∈bs)
    (p : Form) (l : Low x) (aff : x=sub g.form p)
    (ok : Align (sub a p) e.form) (n : ℕ) : Ticket (value x n) := by
  have h := foot book pick ok n
  rw [subst_value] at h
  apply pay l
  exact .inl (.inl ⟨a,gs,tag,g,mem,value p n,h,by rw [aff,subst_value]⟩)

def parent127 : Form := ⟨82+288*127,288*288⟩
def parent226 : Form := ⟨82+288*226,288*512⟩

theorem floor127 (book : CompanionBook bs) (pick : e∈bs)
    (p : Form) (l : Low x) (aff : x=sub parent127 p)
    (ok : Align (sub parent226 p) e.form) (n : ℕ) : Ticket (value x n) := by
  have h := foot book pick ok n
  rw [subst_value] at h
  apply pay l
  apply Or.inr
  apply Or.inl
  refine ⟨value p n,?_,?_⟩
  · rw [aff,subst_value]
    change 82+288*127+288*288*(value p n)=82+288*(127+288*(value p n))
    ring
  change Foot (82+288*(226+512*value p n))
  rw [show 82+288*(226+512*value p n)=value parent226 (value p n) by
    simp only [value,parent226];ring]
  exact h

theorem direct (tag : ∀ u, Row314DirectSupport.Donors (value a u))
    (p : Form) (l : Low x) (aff : x=sub a p) (n : ℕ) : Ticket (value x n) := by
  apply pay l
  apply Or.inl
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [aff,subst_value]
  exact tag _

#print axioms pay
#print axioms interior
#print axioms paired
#print axioms floor127
#print axioms direct
end CollatzConjecture.Row314FloorTable
