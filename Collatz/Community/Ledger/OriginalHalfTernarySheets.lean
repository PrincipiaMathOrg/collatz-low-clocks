import Collatz.Community.Ledger.Row224HeightThreeDAG
import Collatz.Community.Ledger.OriginalRoot1958Contacts
namespace CollatzConjecture.OriginalHalfTernarySheets
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open OriginalPhysicalComponents (rep_iff)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates


structure Sheet where
  r : ℕ
  m : ℕ
  owner : Bool
  witness : Form
  before : ℕ
  afterClock : ℕ

def physical (t : ℕ) := 256978+497664*t
def prior (t : ℕ) := 1156402+2239488*t
def arm (p : Sheet) : Form := if p.owner then ⟨1156402+2239488*p.r,2239488*p.m⟩
    else ⟨256978+497664*p.r,497664*p.m⟩
def test (p : Sheet) : Bool := decide (
  p.r<p.m ∧ p.m∣177147 ∧ 0<p.witness.constant ∧
  p.witness.constant≤2*physical p.r ∧ p.witness.slope≤2*497664*p.m ∧
  0<(arm p).constant ∧ 2^p.before∣(upper (arm p)).slope ∧ 2^p.afterClock∣p.witness.slope ∧
  endpoint (upper (arm p)) p.before=endpoint p.witness p.afterClock)
theorem receipt {p : Sheet} (ok : test p=true) (w : ℕ) :
    0<value p.witness w ∧ value p.witness w≤2*physical (p.r+p.m*w) ∧
      OriginalPhysicalComponents.Joined (9*physical (p.r+p.m*w)-1) (value p.witness w) := by
  obtain ⟨_,_,pos,a,b,armPos,ready,ready',eq⟩:=of_decide_eq_true ok
  have l:=endpoint_value (upper (arm p)) p.before w ready
  have h:=endpoint_value p.witness p.afterClock w ready'
  rw [upper_value _ _ armPos,eq] at l
  have together : OriginalPhysicalComponents.Joined (9*value (arm p) w-1) (value p.witness w) :=⟨_,_,l.trans h.symm⟩
  refine ⟨by unfold value;omega,?_,?_⟩
  · have sl:=Nat.mul_le_mul_right w b
    unfold value physical at *
    nlinarith only [a,sl]
  · apply fun (base : OriginalPhysicalComponents.Joined (9*physical (p.r+p.m*w)-1) (9*value (arm p) w-1))=> rep_iff.mp ((rep_iff.mpr base).trans (rep_iff.mpr together))
    cases which : p.owner
    · have f : value (arm p) w=physical (p.r+p.m*w) :=by simp [arm,which,value,physical];ring
      rw [f];exact ⟨0,0,rfl⟩
    · have f : value (arm p) w=prior (p.r+p.m*w) :=by simp [arm,which,value,prior];ring
      rw [f]
      let t := p.r+p.m*w
      have h:=OriginalRoot1958Contacts.contact (1+3*t)
      have f1 : value OriginalRoot1958Contacts.buyer (1+3*t)=physical t :=by unfold OriginalRoot1958Contacts.buyer value physical;ring
      have f2 : value OriginalRoot1958Contacts.owner (1+3*t)=prior t :=by unfold OriginalRoot1958Contacts.owner value prior;ring
      rw [f1,f2] at h
      exact ⟨11,10,h⟩

def codes (book : List Sheet) := book.flatMap fun s =>
  (List.range (177147/s.m)).map fun i=>s.r+s.m*i

theorem window {book : List Sheet} (all : book.all test=true) {t : ℕ} (hit : t%177147∈codes book) :
    ∃ y,0<y ∧ y≤2*physical t ∧ OriginalPhysicalComponents.Joined (9*physical t-1) y :=by
  obtain ⟨s,mem,inside⟩:=List.mem_flatMap.mp hit
  obtain ⟨i,_,eq⟩:=List.mem_map.mp inside
  have ok:=List.all_eq_true.mp all s mem
  obtain ⟨small,dvd,rest⟩:=of_decide_eq_true ok
  have h:=congrArg (fun z:ℕ=>z%s.m) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,Nat.mod_mod_of_dvd _ dvd] at h
  have shape : t=s.r+s.m*(t/s.m) :=by rw [h,Nat.mod_add_div]
  have win:=receipt ok (t/s.m)
  rw [←shape] at win
  exact ⟨_,win⟩
def apart (a b : Sheet) := a.m∣b.m ∧ a.r≠b.r%a.m
instance (a b : Sheet) : Decidable (apart a b) := by unfold apart;infer_instance
def pieces (s : Sheet) := (List.range (177147/s.m)).map fun i=>s.r+s.m*i
theorem separate {book : List Sheet} (all : book.all test=true) (disjoint : book.Pairwise apart) :
    (codes book).Nodup :=by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s mem
    have ok:=of_decide_eq_true (List.all_eq_true.mp all s mem)
    have m:=ok.1
    apply List.Nodup.map _ List.nodup_range
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<s.m) (Nat.add_left_cancel e)
  · apply disjoint.imp_of_mem
    intro a b ha hb ab
    apply List.disjoint_left.mpr
    intro x xa xb
    obtain ⟨i,_,e⟩:=List.mem_map.mp xa
    obtain ⟨j,_,e'⟩:=List.mem_map.mp xb
    have small:=(of_decide_eq_true (List.all_eq_true.mp all a ha)).1
    obtain ⟨q,f⟩:=ab.1
    have eq:=congrArg (fun v:ℕ=>v%a.m) (e.trans e'.symm)
    change (a.r+a.m*i)%a.m=(b.r+b.m*j)%a.m at eq
    rw [f,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] at eq
    exact ab.2 eq
#print axioms receipt
#print axioms window
end CollatzConjecture.OriginalHalfTernarySheets
