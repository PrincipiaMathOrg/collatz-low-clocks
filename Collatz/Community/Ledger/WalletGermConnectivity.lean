import Collatz.Community.Ledger.WalletGermContacts
import Collatz.Community.Ledger.WalletAffineGermCheck
namespace CollatzConjecture.WalletGermConnectivity
open AffineMergeChecker
open WalletAffineRibbon (grade score)
open WalletGermContacts (Meet Route)
open WalletAffineGermColor (shade)
local notation "T" => shortcutStep

def Node (B : Aff) (H : List Aff) (f : Aff) :=
  f=B ∨ f=B.nine ∨ ∃ h∈H,f=h ∨ f=h.nine
def Profile (m z : ℕ) (f : Aff) (v : ℤ) :=
  ∃ a b h:ℕ,f.s=2^a*3^b*m ∧ T^[h] (f.eval z)=1 ∧ v=(a:ℤ)+2*b+score h (f.eval z)

inductive Net (B : Aff) (H : List Aff) (v : Aff→ℤ) : Aff→Aff→Prop where
  | equal {f g : Aff} (l : Node B H f) (r : Node B H g) (same : v f=v g) : Net B H v f g
  | paid {f : Aff} (mem : f∈H) : Net B H v f f.nine
  | reverse {f g : Aff} (path : Net B H v f g) : Net B H v g f
  | trans {f g h : Aff} (l : Net B H v f g) (r : Net B H v g h) : Net B H v f h

theorem positive {m z : ℕ} {f : Aff} {v : ℤ} (mp : 0 < m) (ready : Profile m z f v) : 0<f.s :=by
  obtain ⟨a,b,h,eq,_,_⟩:=ready;rw [eq];positivity

private theorem grade3 (b : ℕ) : grade (3^b)=2*b :=by
  induction b with
  | zero=>decide +kernel
  | succ b ih=>rw [pow_succ',WalletAffineRibbon.grade_three (by positivity),ih];push_cast;ring

private theorem grade_all {m : ℕ} (mp : 0 < m) (a b : ℕ) :
    grade (2^a*3^b*m)=(a:ℤ)+2*b+grade m :=by
  rw [WalletAffineRibbon.grade_mul (by positivity) mp,
    WalletAffineRibbon.grade_mul (Nat.two_pow_pos _) (by positivity),WalletAffineRibbon.grade_pow,grade3]

theorem value_color {m z : ℕ} (mp : 0 < m) {f : Aff} {v : ℤ} (ready : Profile m z f v) (E : ℤ→Prop) :
    shade E 0 f z ↔ E (v+grade m) :=by
  obtain ⟨a,b,h,sl,hit,pin⟩:=ready
  rw [WalletAffineGermColor.read hit,sl,grade_all mp,pin]
  congr 1;push_cast;ring

theorem necessary {B : Aff} {H : List Aff} {m z : ℕ} {v : Aff→ℤ} (mp : 0 < m)
    (ready : ∀ f,Node B H f → Profile m z f (v f))
    (pos : ∀ h∈H,0<h.a) (cert : Cert) (ok : checkRoot H B cert=true) : Net B H v B B.nine :=by
  let E (k : ℤ):=∃ g,Node B H g ∧ Net B H v B g ∧ v g+grade m=k
  have base : Node B H B:=Or.inl rfl
  have upper : Node B H B.nine:=Or.inr (Or.inl rfl)
  have link {f g : Aff} (n1 : Node B H f) (n2 : Node B H g) (path : Net B H v f g) :
      E (v f+grade m) → E (v g+grade m) :=by
    rintro ⟨w,nw,p,eq⟩
    exact ⟨g,n2,Net.trans (Net.trans p (Net.equal nw n1 (by omega))) path,rfl⟩
  have out:=WalletAffineGermCheck.root (positive mp (ready _ base)) cert ok E z (by
    intro f mem
    have l : Node B H f:=Or.inr (Or.inr ⟨f,mem,Or.inl rfl⟩)
    have r : Node B H f.nine:=Or.inr (Or.inr ⟨f,mem,Or.inr rfl⟩)
    refine ⟨positive mp (ready _ l),pos f mem,?_⟩
    rw [value_color mp (ready _ l),value_color mp (ready _ r)]
    exact ⟨link r l (.reverse (.paid mem)),link l r (.paid mem)⟩)
  rw [value_color mp (ready _ base),value_color mp (ready _ upper)] at out
  obtain ⟨w,nw,p,eq⟩:=out.mp ⟨B,base,.equal base base rfl,rfl⟩
  exact Net.trans p (.equal nw upper (by omega))

theorem realizes {B : Aff} {H : List Aff} {m z : ℕ} {v : Aff→ℤ}
    (ready : ∀ f,Node B H f → Profile m z f (v f))
    {f g : Aff} (net : Net B H v f g) : Route H z f g :=by
  induction net with
  | equal l r eq=>
    obtain ⟨a,b,h,fs,hit,one⟩:=ready _ l
    obtain ⟨c,d,k,gs,endpt,two⟩:=ready _ r
    exact .orbit (WalletGermContacts.contact fs gs hit endpt (one.symm.trans (eq.trans two)))
  | paid mem=>exact .buy mem
  | reverse p ih=>exact .reverse ih
  | trans p q ih jh=>exact .trans ih jh

theorem sound {B : Aff} {H : List Aff} {m z : ℕ} {v : Aff→ℤ}
    (ready : ∀ f,Node B H f → Profile m z f (v f)) (net : Net B H v B B.nine) :
    ∃ D,∀ t (P : ℕ→Prop),(∀ y,P y↔P (T y)) →
      (∀ q∈H,P (q.eval (z+2^D*t))↔P (q.nine.eval (z+2^D*t))) →
      (P (B.eval (z+2^D*t))↔P (B.nine.eval (z+2^D*t))) :=
  WalletGermContacts.sound (realizes ready net)

#print axioms necessary
#print axioms realizes
#print axioms sound
end CollatzConjecture.WalletGermConnectivity
