import Collatz.Community.Ledger.PureExitDecode
namespace CollatzConjecture.PureExitCertificates
open Function MixedLateSquare
open PureExitDecode

def rate : ℕ:=4847351494247474857508864000
def Certified (t : ℕ) : Prop :=
  ∃ p i j : ℕ, 9*p≤exponent t ∧ i≤4*exponent t ∧ j≤exponent t ∧
    let b:=source t
    let a:=exponent t
    let v:=shortcutStep^[p+a] (9*b-1)
    let x:=shortcutStep^[i+a] b
    let y:=shortcutStep^[j+a] (9*b-1)
    0<v ∧ 196609*v<81000*b ∧ 0<x ∧ rate*196609*x<81000*b ∧
      0<y ∧ rate*196609*y<81000*b

theorem make (t p i j v x y : ℕ)
    (early : shortcutStep^[p] (3^(7*grade t+6)-17)=v)
    (lower : shortcutStep^[i] (3^(11*grade t+5)-1)=x)
    (upper : shortcutStep^[j] (3^(7*grade t+6)-17)=y)
    (tested : 9*p≤exponent t ∧ i≤4*exponent t ∧ j≤exponent t ∧
     0<v ∧ 196609*v<81000*source t ∧ 0<x ∧ rate*196609*x<81000*source t ∧
       0<y ∧ rate*196609*y<81000*source t) : Certified t := by
  refine ⟨p,i,j,tested.1,tested.2.1,tested.2.2.1,?_⟩
  obtain ⟨l,u⟩:=MixedLateMargins.exit (grade t)
  change shortcutStep^[exponent t] (source t)=_ at l
  change shortcutStep^[exponent t] (9*source t-1)=_ at u
  simp only [iterate_add_apply,l,u,early,lower,upper]
  exact tested.2.2.2


def entry (n code start : ℕ) :=
  let w:=decode (n.log2+1) n code
  let top:=w.slope*start+w.offset
  (decide (w.len=8*n ∧ top%2^(8*n)=0),top/2^(8*n))

theorem entry_eq (n code start : ℕ) (ok : (entry n code start).1=true) :
    shortcutStep^[8*n] start=(entry n code start).2 := by
  let w:=decode (n.log2+1) n code
  let top:=w.slope*start+w.offset
  change decide (w.len=8*n ∧ top%2^(8*n)=0)=true at ok
  obtain ⟨len,dv⟩:=of_decide_eq_true ok
  change shortcutStep^[8*n] start=top/2^(8*n)
  have good:=PureExitDecode.good (n.log2+1) n code
  change PureExitWord.Good w at good
  rw [←len]
  apply good.2
  change top=2^w.len*(top/2^w.len)
  rw [len];exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv)).symm

def test (t p i j pc ic jc : ℕ) : Bool :=
  let k:=grade t
  let b:=source t
  let upper:=3^(7*k+6)-17
  let v:=entry p pc upper
  let x:=entry i ic (3^(11*k+5)-1)
  let y:=entry j jc upper
  v.1 && x.1 && y.1 && decide
    (9*(8*p)≤exponent t ∧ 8*i≤4*exponent t ∧ 8*j≤exponent t ∧
     0<v.2 ∧ 196609*v.2<81000*b ∧ 0<x.2 ∧ rate*196609*x.2<81000*b ∧
       0<y.2 ∧ rate*196609*y.2<81000*b)

theorem of_test (t p i j pc ic jc : ℕ) (ok : test t p i j pc ic jc=true) : Certified t := by
  unfold test at ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  exact make t (8*p) (8*i) (8*j) _ _ _ (entry_eq _ _ _ ok.1.1.1)
    (entry_eq _ _ _ ok.1.1.2) (entry_eq _ _ _ ok.1.2) ok.2

#print axioms make
#print axioms of_test
end CollatzConjecture.PureExitCertificates
