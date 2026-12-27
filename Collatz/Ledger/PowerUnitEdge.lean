import Collatz.Ledger.Row314UnitSingle
import Collatz.Ledger.PowerNineGather

/-!
# Bounded simultaneous meetings with a least unit and an earlier unit

The direction can be fixed for a whole table or selected by its
leaves. The physical index x is returned by the existing lookup.
This checker concerns x and 9x. Its target has no subtraction.
-/
namespace CollatzConjecture.PowerUnitEdge
open ThreeHeightSixGateCertificates (Form value endpoint)
open private mod_val endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314OrbitSource (Orbit)
open Row314FourIntervalCore (Gate Tree sub sub_value)
open Row314UnitSingle (Root Early lookup requested)
open Row314UnitCore (First)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 126000
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 10900

structure Plan where
  num : ℕ
  den : ℕ
  bound : ℕ
  mod : ℕ
  residue : ℕ
  side : Option Bool

def left (r : Bool) (x : ℕ) := if r then 9*x else x
def right (r : Bool) (x : ℕ) := if r then x else 9*x

def Link (p : Plan) (n z x : ℕ) (r : Bool) : Prop :=
  ∃ i j k : ℕ, i ≤ p.bound ∧ j ≤ p.bound ∧ k ≤ p.bound ∧
    shortcutStep^[i] n=shortcutStep^[k] (left r x) ∧
    shortcutStep^[j] z=shortcutStep^[k] (right r x)

def Edge (p : Plan) (n x : ℕ) : Prop :=
  0 < x ∧ x%p.mod=p.residue ∧ p.den*x < p.num*n ∧
    ∃ z r, Early n z ∧ (p.side=none ∨ p.side=some r) ∧ Link p n z x r

def Answer (p : Plan) (n : ℕ) : Option ℕ → Prop
  | none => ∃ z, Early n z ∧ Orbit n z
  | some x => Edge p n x

def scaled (x : Form) : Form := ⟨9*x.constant,9*x.slope⟩
def enter (g : Gate) := endpoint (if g.reverse then scaled g.atIndex else g.atIndex) g.clock
def leave (g : Gate) := endpoint (if g.reverse then g.atIndex else scaled g.atIndex) g.clock

def check (p : Plan) (f z : Form) (i j : ℕ) : List Gate → Bool
  | [] => decide (endpoint f i=endpoint z j)
  | [g] =>
    let a:=g.atIndex
    decide (0 < a.constant ∧ 2^g.clock ∣ a.slope ∧
      a.constant%p.mod=p.residue ∧ a.slope%p.mod=0 ∧
      p.den*a.constant < p.num*f.constant ∧ p.den*a.slope ≤ p.num*f.slope ∧
      g.clock ≤ p.bound ∧ (p.side=none ∨ p.side=some g.reverse) ∧
      endpoint f i=enter g ∧ endpoint z j=leave g)
  | _ => false

def audit (p : Plan) : Tree → Form → Bool
  | .leaf i z j gs, f =>
    decide (z.constant%3≠0 ∧ z.slope%3=0 ∧ 0 < z.constant ∧ z.constant < f.constant ∧
      z.slope ≤ f.slope ∧ 2^i ∣ f.slope ∧ 2^j ∣ z.slope ∧ i ≤ p.bound ∧ j ≤ p.bound) &&
      check p f z i j gs
  | .fork l r, x => audit p l (sub x 0 2) && audit p r (sub x 1 2)
  | .thirds l m r, x =>
    audit p l (sub x 0 3) && audit p m (sub x 1 3) && audit p r (sub x 2 3)

variable {p : Plan} {f z : Form} {t i j n m x y : ℕ} {r : Bool} {g : Gate} {P : ℕ → Prop}

theorem values (f : Form) (t : ℕ) : value (scaled f) t=9*value f t := by
  change 9*f.constant+9*f.slope*t=9*(f.constant+f.slope*t)
  ring

theorem endpoints (dvd : 2^g.clock ∣ g.atIndex.slope) (t : ℕ) :
    shortcutStep^[g.clock] (left g.reverse (value g.atIndex t))=value (enter g) t ∧
    shortcutStep^[g.clock] (right g.reverse (value g.atIndex t))=value (leave g) t := by
  have x:=endpoint_value g.atIndex g.clock t dvd
  have y:=endpoint_value (scaled g.atIndex) g.clock t (dvd_mul_of_dvd_right dvd 9)
  rw [values] at y
  cases e : g.reverse <;> simp only [left,right,enter,leave,e,Bool.false_eq_true,
    ite_true,ite_false,x,y,and_self]

theorem leaf {gs : List Gate}
    (e : Early (value f t) (value z t)) (fi : 2^i ∣ f.slope) (zj : 2^j ∣ z.slope)
    (l : i ≤ p.bound) (u : j ≤ p.bound)
    (ok : check p f z i j gs=true) : Answer p (value f t) (requested gs t) := by
  have a:=endpoint_value f i t fi
  have b:=endpoint_value z j t zj
  cases gs with
  | nil =>
    rw [show endpoint f i=endpoint z j from of_decide_eq_true ok] at a
    exact ⟨_,e,i,j,a.trans b.symm⟩
  | cons g gs =>
    cases gs with
    | cons _ _ => contradiction
    | nil =>
      obtain ⟨pos,dvd,row,step,small,le,cap,side,entr,exit⟩:=of_decide_eq_true ok
      rw [entr] at a
      rw [exit] at b
      obtain ⟨s,d⟩:=endpoints (g:=g) dvd t
      refine ⟨Nat.add_pos_left pos _,mod_val g.atIndex t p.mod p.residue row step,?_,
        _,_,e,side,i,j,g.clock,l,u,cap,a.trans s.symm,b.trans d.symm⟩
      unfold value
      rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t le)

theorem sound {tr : Tree} (ok : audit p tr f=true) (u : ℕ) : Answer p (value f u) (lookup tr u) := by
  induction tr generalizing f u with
  | leaf i z j gs =>
    obtain ⟨sm,lk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨un,dv,pos,lt,le,fi,zj,l,h⟩ := of_decide_eq_true sm
    have early : Early (value f u) (value z u) :=
      ⟨by unfold value; omega,fun no => un ((mod_val z u 3 _ rfl dv).symm.trans no),
        Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le)⟩
    rw [lookup]
    exact leaf early fi zj l h lk
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with h|h
    · have eq : value f u=value (sub f 0 2) (u/2) := by rw [sub_value,←h]
      rw [eq,lookup,ite_eq_left (show u%2=0 by omega)]
      exact ih a _
    have eq : value f u=value (sub f 1 2) (u/2) := by rw [sub_value,←h]
    rw [eq,lookup,ite_eq_right (show u%2≠0 by omega)]
    exact jh b _
  | thirds l m r ih jh kh =>
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with h|h|h
    · have eq : value f u=value (sub f 0 3) (u/3) := by rw [sub_value,←h]
      rw [eq,lookup,ite_eq_left (show u%3=0 by omega)]
      exact ih a _
    · have eq : value f u=value (sub f 1 3) (u/3) := by rw [sub_value,←h]
      rw [eq,lookup,ite_eq_right (show u%3≠0 by omega),ite_eq_left (show u%3=1 by omega)]
      exact jh b _
    have eq : value f u=value (sub f 2 3) (u/3) := by rw [sub_value,←h]
    rw [eq,lookup,ite_eq_right (show u%3≠0 by omega),ite_eq_right (show u%3≠1 by omega)]
    exact kh c _

theorem restrict {o : Option ℕ} (a : Answer p n o) (h : Root n) :
    ∃ x, o=some x ∧ Edge p n x := by
  cases o with
  | none =>
    obtain ⟨z,⟨v,u,l⟩,q⟩:=a
    exact (h.2.2 z v u l q).elim
  | some c => exact ⟨c,rfl,a⟩

theorem classes (h : Root n) : n%12=7 ∨ n%36=23 := by
  have a:=Row314UnitSingle.positions h
  by_contra! b
  have w : n%36=11 ∨ n%36=35 := by omega
  let d:=(2*n-1)/3
  have large:=h.1
  have e : shortcutStep d=n := by
    rw [OneFamilyRetainedSource.step_odd (by unfold d;omega : d%2=1)]
    unfold d
    omega
  exact h.2.2 d (by unfold d;omega) (by unfold d;omega) (by unfold d;omega) ⟨0,1,e.symm⟩

theorem Link.orbits (a : Link p n m x r) :
    Orbit n (left r x) ∧ Orbit m (right r x) := by
  obtain ⟨i,j,k,_,_,_,v,w⟩:=a
  exact ⟨⟨i,k,v⟩,⟨j,k,w⟩⟩

theorem Link.labels (a : Link p n m x r) (inv : Inv P) (h : First P n)
    (e : Early n m) : (P (left r x) ↔ P n) ∧ (P (right r x) ↔ P 1) :=
  ⟨(a.orbits.1.labels inv).symm,
    (a.orbits.2.labels inv).symm.trans (h.prior m e.1 e.2.1 e.2.2)⟩

theorem Edge.different (a : Edge p n x) (inv : Inv P) (h : First P n) :
    ¬(P x ↔ P (9*x)) := by
  obtain ⟨_,_,_,m,r,e,_,b⟩:=a
  obtain ⟨u,v⟩:=b.labels inv h e
  intro q
  apply h.differs
  apply u.symm.trans
  apply Iff.trans _ v
  cases r
  · exact q
  exact q.symm

theorem Edge.fixed (a : Edge p n x) (s : p.side=some r) :
    ∃ m, Early n m ∧ Link p n m x r := by
  obtain ⟨_,_,_,m,t,e,g,b⟩:=a
  rw [s] at g
  rcases g with k|k
  · contradiction
  exact ⟨m,e,Option.some.inj k ▸ b⟩

#print axioms values
#print axioms endpoints
#print axioms leaf
#print axioms sound
#print axioms restrict
#print axioms classes
#print axioms Link.orbits
#print axioms Link.labels
#print axioms Edge.different
#print axioms Edge.fixed
end CollatzConjecture.PowerUnitEdge
