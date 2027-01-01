import Collatz.Community.Ledger.Row314FloorTable

namespace CollatzConjecture.Row314CycleDeck
open ThreeHeightSixGateCertificates (Form value Gate)
open Row314FootInterior (Receipt)
open Row314FootRank (Foot CompanionBook)
open Row314PositiveFloor (Ticket)
open Row314JointInterior (PathData)
open Row314FootCallerCheap (Paired)
open Row314FloorTable (Align Low sub subst_value parent127 parent226)
set_option maxHeartbeats 52000000
set_option maxRecDepth 80000
set_option exponentiation.threshold 8192

/-- A whole progression with its proof of eligibility at the Floor price. -/
structure Permit where
  form : Form
  paid : ∀ n, Ticket (value form n)

abbrev Deck := ℕ → Permit

variable {rs : List Receipt} {a : Form} {gs bs : List Gate}

def inside (row : PathData rs) (i : ℕ) (x : Form)
    (m : i < rs.length) (h : Low x ∧ Align x (rs[i]).gate.form) : Permit :=
  ⟨x,Row314FloorTable.interior row (List.getElem_mem m) h.1 h.2⟩

def pair (row : Paired a gs) (i : ℕ) (book : CompanionBook bs) (j : ℕ)
    (p x : Form) (m : i < gs.length) (n : j < bs.length)
    (h : Low x ∧ x=sub (gs[i]).form p ∧ Align (sub a p) (bs[j]).form) : Permit :=
  ⟨x,Row314FloorTable.paired row (List.getElem_mem m) book (List.getElem_mem n)
    p h.1 h.2.1 h.2.2⟩

def via127 (book : CompanionBook bs) (j : ℕ) (p x : Form)
    (n : j < bs.length) (h : Low x ∧ x=sub parent127 p ∧ Align (sub parent226 p) (bs[j]).form) : Permit :=
  ⟨x,Row314FloorTable.floor127 book (List.getElem_mem n) p h.1 h.2.1 h.2.2⟩

def donor (x : Form) (tag : ∀ u, Row314DirectSupport.Donors (value x u)) (h : Low x) : Permit :=
  ⟨x,fun t => Row314FloorTable.pay h (.inl (.inr (.inr (.inl (tag t)))))⟩

theorem paid (d : Deck) (i : ℕ) (p : Form) (n : ℕ) : Ticket (value (sub (d i).form p) n) := by
  rw [subst_value]
  exact (d i).paid _

def sampleI := inside .b41472_31204Path 0 ⟨454445362,603979776⟩
  (by decide +kernel) (by decide +kernel)
def sampleP := pair .of729_76 0 .of81_64 0 ⟨76,128⟩ ⟨363824434,603979776⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def sampleF := via127 .of243_104 12 ⟨5269,12288⟩ ⟨437068594,1019215872⟩
  (by decide +kernel) (by decide +kernel)
def sampleR := donor ⟨31129325362,19327352832⟩ (fun t => .gate0 t) (by decide +kernel)

theorem sample (n : ℕ) : Ticket (value sampleI.form n) ∧ Ticket (value sampleP.form n) ∧
    Ticket (value sampleF.form n) ∧ Ticket (value sampleR.form n) :=
  ⟨sampleI.paid _,sampleP.paid _,sampleF.paid _,sampleR.paid _⟩

#print axioms inside
#print axioms pair
#print axioms via127
#print axioms donor
#print axioms paid
#print axioms sample
end CollatzConjecture.Row314CycleDeck
