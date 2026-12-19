import Collatz.Community.Ledger.Row314RelayBeam
import Collatz.Community.Ledger.Row314RelayClose

/-!
A clock comparison can erase a whole interval. At a reached position,
take the last equal label up to the cutoff. If the terminal label has
already been met no step is charged. The terminal value also has its
direct representation on the base form.
-/
namespace CollatzConjecture.Row314RelaySplice
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F exchange)
open Row314RelayBeam (point One)
open Row314RelayHinge (transport)
open Row314RelaySwitch (Move compose)
open Row314RelayClose (Link)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value)

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

variable {P : ℕ → Prop} {s : Bool} {e : Link} {n a b j x : ℕ}

def node (e : Link) (j : ℕ) : Form :=
  ⟨1+177147*point e.base.constant j,177147*point e.base.slope j⟩

def time (e : Link) (j : ℕ) := e.count+j%2

def Skip (e : Link) (n a b : ℕ) :=
  a=b ∨ Contact (node e a) (node e b) (time e a) (time e b) ∨
  (b=n ∧ Contact (node e a) e.base (time e a) e.count)

def Last (e : Link) (n a b : ℕ) :=
  a≤ b ∧ b≤ n ∧ Skip e n a b ∧ ∀ c, a≤ c → c≤ n → Skip e n a c → c≤ b

inductive Visit (e : Link) (n : ℕ) : ℕ → Prop
  | first : Visit e n 0
  | next {a b : ℕ} : Visit e n a → Last e n a b → b< n → Visit e n (b+1)

def Kept (e : Link) (n j : ℕ) :=
  j< n ∧ ∃ a, Visit e n a ∧ Last e n a j

theorem choose (e : Link) (l : a≤ n) : ∃ b, Last e n a b := by
  classical
  have p : ∃ r, ∃ b, a≤ b ∧ b≤ n ∧ Skip e n a b ∧ r=n-b :=
    ⟨n-a,a,le_rfl,l,.inl rfl,rfl⟩
  obtain ⟨b,g,m,d,h⟩:=Nat.find_spec p
  refine ⟨b,g,m,d,?_⟩
  intro c y z f
  have u : Nat.find p≤ n-c:=Nat.find_min' p ⟨c,y,z,f,rfl⟩
  omega

theorem node_value (e : Link) (j t : ℕ) :
    value (node e j) t=1+177147*point (value e.base t) j := by
  simp only [node,value,point]
  split <;> ring

theorem next (i : Inv P) (x j : ℕ) :
    F P (6*point x j) ↔ F P (point x (j+1)) := by
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with c|c
  · rw [c,Row314RelayBeam.even,Row314RelayBeam.odd]
  rw [c,Row314RelayBeam.odd,show 2*(j/2)+1+1=2*(j/2+1) by omega,
      Row314RelayBeam.even,pow_succ' (27:ℕ) (j/2),Nat.mul_assoc 27]
  have v:=exchange i (9*(27^(j/2)*x))
  rw [show 4*(9*(27^(j/2)*x))=6*(6*(27^(j/2)*x)) by omega,
      show 3*(9*(27^(j/2)*x))=27*(27^(j/2)*x) by omega] at v
  exact v

theorem skip (i : Inv P) (t : ℕ) (y : P (value e.base t) ↔ F P (point (value e.base t) n))
    (c : Skip e n a b) : F P (point (value e.base t) a) ↔ F P (point (value e.base t) b) := by
  rcases c with h|h|⟨h,z⟩
  · rw [h]
  · have r:=contact i h t
    rw [node_value,node_value] at r
    exact r
  have r:=contact i z t
  rw [node_value] at r
  rw [h]
  exact r.trans y

theorem travel (i : Inv P) (t : ℕ) (y : P (value e.base t) ↔ F P (point (value e.base t) n))
    (u : ∀ j, Kept e n j → One P s (point (value e.base t) j))
    (r : ℕ) (a : ℕ) (g : Visit e n a) (p : a+r=n) :
    Move s (F P (point (value e.base t) a)) (P (value e.base t)) := by
  induction r using Nat.strong_induction_on generalizing a with
  | _ r ih =>
    obtain ⟨b,h⟩:=choose e (show a≤ n by omega)
    have f:=skip i t y h.2.2.1
    by_cases endAt : b=n
    · rw [endAt] at f
      have v:=f.trans y.symm
      cases s
      · exact v.mp
      exact v.mpr
    have ha:=h.1
    have hn:=h.2.1
    have l : b< n := by omega
    have step:=u b ⟨l,a,g,h⟩
    have q:=transport step f.symm (next i _ _)
    exact compose q (ih (n-(b+1)) (by omega) (b+1) (.next g h l) (by omega))

theorem send (i : Inv P) (t : ℕ) (y : P (value e.base t) ↔ F P (point (value e.base t) n))
    (u : ∀ j, Kept e n j → One P s (point (value e.base t) j)) :
    Move s (F P (value e.base t)) (P (value e.base t)) := by
  have r:=travel i t y u n 0 .first (by omega)
  rwa [Row314RelayBeam.initial] at r

#print axioms choose
#print axioms node_value
#print axioms next
#print axioms skip
#print axioms travel
#print axioms send
end CollatzConjecture.Row314RelaySplice
