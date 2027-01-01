import Collatz.Community.Ledger.MersenneFiveWords
import Collatz.Community.Ledger.PredecessorMixedPhase
namespace CollatzConjecture.OriginalSingleCells
open MixedNamedEvenHelper (a B)
open MersenneFiveWords (Form val)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

structure Cell where
  first : ℕ
  period : ℕ
  modulus : ℕ
  offset : ℕ
  gate : Form
  flipped : Bool
  lowerGate : ℕ
  lowerParent : ℕ
  upperGate : ℕ
  upperParent : ℕ
deriving DecidableEq

def parent (w : Cell) : Form := (2^64*w.offset-12,2^64*w.modulus)
def upper (v : Form) : Form := (9*v.1-1,9*v.2)

def good (w : Cell) : Bool := decide (w.first<w.period ∧ w.period∣4782969 ∧ 1<w.modulus ∧
  0<w.offset ∧ w.offset<w.modulus ∧ 706+54*w.first<2^36 ∧ 54*w.period<2^36 ∧
  evaluate w.modulus 36 (706+54*w.first)=w.offset ∧ evaluate w.modulus 36 (54*w.period)=1 ∧
  0<w.gate.1 ∧ w.gate.1<(parent w).1 ∧ w.gate.2≤(parent w).2 ∧
  (w.gate.1%1152=91 ∨ w.gate.1%1152=667) ∧ w.gate.2%1152=0 ∧
  ok w.gate (if w.flipped then upper (parent w) else parent w) w.lowerGate w.lowerParent=true ∧
  ok (upper w.gate) (if w.flipped then parent w else upper (parent w)) w.upperGate w.upperParent=true)

theorem coordinate {w : Cell} (pass : good w=true) (s : ℕ) (tag : s%w.period=w.first) :
    ∃ q,B (9*s)=val q (parent w) := by
  obtain ⟨_,_,md,off,small,f,g,b,p,_⟩:=of_decide_eq_true pass
  have h0:=sound w.modulus 36 (706+54*w.first) f
  have h1:=sound w.modulus 36 (54*w.period) g
  rw [b] at h0;rw [p] at h1
  have eq:=Nat.mod_add_div s w.period
  rw [tag] at eq
  let k:=s/w.period
  have e : a (9*s)-64=(706+54*w.first)+(54*w.period)*k := by unfold a k;rw [Nat.mul_assoc];omega
  have term : 2^(a (9*s)-64) ≡ w.offset [MOD w.modulus] := by
    rw [e,pow_add,pow_mul];simpa using h0.symm.mul (h1.symm.pow k)
  change _=w.offset%w.modulus at term
  rw [Nat.mod_eq_of_lt small] at term
  let z:=2^(a (9*s)-64)
  have split : 2^(a (9*s))=2^64*z := by 
    change _=2^64*2^(a (9*s)-64)
    rw [←pow_add];congr 1;unfold a;omega
  have sum:=Nat.mod_add_div z w.modulus
  change z%w.modulus=w.offset at term
  rw [term] at sum
  use z/w.modulus
  unfold B;rw [split]
  unfold val parent
  change 2^64*z-12=2^64*w.offset-12+(2^64*w.modulus)*(z/w.modulus)
  rw [Nat.mul_assoc]
  omega

theorem size {w : Cell} (pass : good w=true) (q : ℕ) :
    0<val q w.gate ∧ val q w.gate<val q (parent w) ∧
    (val q w.gate%1152=91 ∨ val q w.gate%1152=667) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,lo,sl,phase,zero,_⟩:=of_decide_eq_true pass
  have le:=Nat.mul_le_mul_right q sl
  have ph : (w.gate.2*q)%1152=0 := by rw [Nat.mul_mod,zero,Nat.zero_mul]
  have idx : val q w.gate%1152=w.gate.1%1152 := by rw [val,Nat.add_mod,ph];simp
  exact ⟨by unfold val;omega,by unfold val;omega,idx ▸ phase⟩

theorem pair {w : Cell} (pass : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (q : ℕ) (donor : P (val q w.gate) ↔ P (9*val q w.gate-1)) :
    P (val q (parent w)) ↔ P (9*val q (parent w)-1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,positive,lt,_,_,_,l,r⟩:=of_decide_eq_true pass
  have up (v : Form) (vpos : 0<v.1) : val q (upper v)=9*val q v-1 := by unfold val upper;rw [Nat.mul_add];ring_nf;omega
  by_cases flip : w.flipped=true
  · rw [ite_eq_left flip] at l r
    have left:=follow inv q _ _ _ _ l
    have right:=follow inv q _ _ _ _ r
    rw [up _ (by omega)] at left
    rw [up _ positive] at right
    exact right.symm.trans (donor.symm.trans left)
  rw [ite_eq_right flip] at l r
  have left:=follow inv q _ _ _ _ l
  have right:=follow inv q _ _ _ _ r
  rw [up _ positive,up _ (by omega)] at right
  exact left.symm.trans (donor.trans right)

#print axioms coordinate
#print axioms size
#print axioms pair
end CollatzConjecture.OriginalSingleCells
