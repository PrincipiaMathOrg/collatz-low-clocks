import Collatz.Community.Ledger.SmallDepthMixedCofactors

namespace CollatzConjecture.SmallDepthParentDirect
open MersenneFiveWords (Form val normal)
open EvenCoverActualParent (W)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
open private prices from Collatz.Community.Ledger.SmallDepthMixedCofactors

set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

private def phase (i : Fin 2) : ℕ := if i=0 then 515 else 803
def parameter (i : Fin 2) (t : ℕ) : ℕ := phase i+1024*t
private def refineChart (i : Fin 2) (f : Form) : Form := (f.1+f.2*phase i,f.2*1024)
def caller (i : Fin 2) : Form := refineChart i (SmallDepthMixedCofactors.B i)
def first (i : Fin 2) : Form := refineChart i (SmallDepthMixedCofactors.F i)
def second (i : Fin 2) : Form := if i=0 then
  (34676171307366519409662331,68918206818417848521943904) else
  (486473304894772415275739035,620263861365760636697495136)
private def upper (f : Form) : Form := (9*f.1-1,9*f.2)

private theorem refine_eq (i : Fin 2) (t : ℕ) (f : Form) :
    val t (refineChart i f)=val (parameter i t) f := by
  delta MersenneFiveWords.val refineChart parameter
  ring

private theorem upper_eq (f : Form) (h : 0<f.1) (t : ℕ) : val t (upper f)=9*val t f-1 := by
  delta upper MersenneFiveWords.val
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

private theorem second_rank (i : Fin 2) (t : ℕ) : normal (val t (second i)) ∧
    0<val t (second i) ∧ val t (second i)%9=1 ∧ val t (second i)<val t (caller i) := by
  have data := (by decide +kernel : ∀ j,
    (second j).1%288=91 ∧ (second j).2%288=0 ∧
    (3*(second j).1-1)%32=16 ∧ (3*(second j).2)%32=0 ∧
    0<(second j).1 ∧ (second j).1<(caller j).1 ∧ (second j).2≤(caller j).2) i
  obtain ⟨row,flat,v16,flat32,pos,lower,span⟩:=data
  let a := (second i).1
  let s := (second i).2
  have r : (a+s*t)%288=91 := by
    rw [Nat.add_mod,Nat.mul_mod,flat,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,row]
  have residue : (3*(a+s*t)-1)%32=16 := by
    have step : 3*(a+s*t)-1=(3*a-1)+(3*s)*t := by rw [Nat.mul_add,Nat.mul_assoc]; omega
    rw [step,Nat.add_mod,Nat.mul_mod,flat32,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,v16]
  have low : ¬(2:ℕ)^23 ∣ 3*(a+s*t)-1 := by
    intro hit
    have h32 := (by decide : (32:ℕ) ∣ 2^23).trans hit
    exact (by decide : (16:ℕ)≠0) (residue.symm.trans (Nat.dvd_iff_mod_eq_zero.mp h32))
  change normal (a+s*t) ∧ 0<a+s*t ∧ (a+s*t)%9=1 ∧ a+s*t<(caller i).1+(caller i).2*t
  have positive : 0<a := pos
  have parity : ((a+s*t)/144)%2=0 := by omega
  exact ⟨Or.inr ⟨by omega,low,by omega⟩,by omega,by omega,
    Nat.add_lt_add_of_lt_of_le lower (Nat.mul_le_mul_right t span)⟩

/-- Two original-fee donors give a direct parent payment, on one class in each family. -/
theorem parent_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (i : Fin 2) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (val t (caller i))) :
    P (val t (caller i)) ↔ P (9*val t (caller i)-1) := by
  have bEq : val t (caller i)=val (parameter i t) (SmallDepthMixedCofactors.B i) := refine_eq i t _
  have fEq : val t (first i)=val (parameter i t) (SmallDepthMixedCofactors.F i) := refine_eq i t _
  obtain ⟨bp,_,fp,_,_,_,fpos,frow,fsmall⟩:=prices i (parameter i t)
  obtain ⟨sp,spos,srow,ssmall⟩:=second_rank i t
  have buy1 : P (val t (first i)) ↔ P (9*val t (first i)-1) := by
    rw [fEq]
    apply below _ fpos frow
    rw [bEq,MersenneAdjacentPrice.exact_fee fp,MersenneAdjacentPrice.exact_fee bp]
    omega
  have buy2 : P (val t (second i)) ↔ P (9*val t (second i)-1) := by
    apply below _ spos srow
    rw [MersenneAdjacentPrice.exact_fee sp,bEq,MersenneAdjacentPrice.exact_fee bp,←bEq]
    omega
  have left:=follow inv t (caller i) (first i) 66 66
    ((by decide +kernel : ∀ j,ok (caller j) (first j) 66 66=true) i)
  have middle:=follow inv t (upper (first i)) (second i) 70 1
    ((by decide +kernel : ∀ j,ok (upper (first j)) (second j) 70 1=true) i)
  have right:=follow inv t (upper (second i)) (upper (caller i)) 2 71
    ((by decide +kernel : ∀ j,ok (upper (second j)) (upper (caller j)) 2 71=true) i)
  rw [upper_eq _ ((by decide +kernel : ∀ j,0<(first j).1) i)] at middle
  rw [upper_eq _ ((by decide +kernel : ∀ j,0<(second j).1) i),
    upper_eq _ ((by decide +kernel : ∀ j,0<(caller j).1) i)] at right
  exact left.trans (buy1.trans (middle.trans (buy2.trans right)))

#print axioms parent_paid
end CollatzConjecture.SmallDepthParentDirect
