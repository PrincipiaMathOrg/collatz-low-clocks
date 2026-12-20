import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314Ray12UnitReentry

open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private meet_labels from Collatz.Community.Ledger.Row314SmallerTransfers
open ThreeLowPairRank (Q)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def source : Form := ⟨173067324562,97844723712⟩
def returned : Form := ⟨913690250,516560652⟩
def lowerStop : Form := ⟨685267688,387420489⟩
def upperStop : Form := ⟨6167409187,3486784401⟩

structure Receipt where
  gate : Form
  clock : ℕ
  reverse : Bool

def gates : List Receipt := [
  ⟨⟨38459405476,21743271936⟩,28,false⟩,
  ⟨⟨51279207301,28991029248⟩,30,false⟩,
  ⟨⟨64900246699,36691771392⟩,24,true⟩,
  ⟨⟨68372276401,38654705664⟩,32,false⟩,
  ⟨⟨102558414601,57982058496⟩,31,true⟩,
  ⟨⟨136744552801,77309411328⟩,33,true⟩]

private def valid (r : Receipt) : Bool := decide (
  2^r.clock ∣ r.gate.slope ∧ 0<r.gate.constant ∧ r.gate.constant<source.constant ∧
  r.gate.slope ≤ source.slope ∧ r.gate.constant%9=1 ∧ r.gate.slope%9=0 ∧
  endpoint r.gate r.clock=(if r.reverse then upperStop else lowerStop) ∧
  endpoint (upper r.gate) r.clock=(if r.reverse then lowerStop else upperStop))

private theorem checked : gates.all valid=true := by decide +kernel

private theorem stopped {f lo hi : Form} {k : ℕ} (pos : 0<f.constant) (bin : 2^k ∣ f.slope)
    (left : endpoint f k=lo) (right : endpoint (upper f) k=hi) (t : ℕ) :
    shortcutStep^[k] (value f t)=value lo t ∧ shortcutStep^[k] (9*value f t-1)=value hi t := by
  constructor
  · rw [endpoint_value _ _ _ bin,left]
  · rw [← upper_value f t pos,endpoint_value _ _ _ (dvd_mul_of_dvd_right bin 9),right]

theorem returns (t : ℕ) :
    shortcutStep^[25] (value source t)=value returned t ∧
    shortcutStep^[25] (9*value source t-1)=9*value returned t-1 := by
  rw [← upper_value returned t (by decide)]
  exact stopped (by decide) (by decide) (by decide +kernel) (by decide +kernel) t

/-- Through the last fixed parity bit on the unsplit ray, the one nonempty
    common-clock return to the comparison shape is its 25-clock return. -/
theorem unique_return (k : Fin 28) (positive : 0<k.val) :
    endpoint (upper source) k.val=upper (endpoint source k.val) ↔ k.val=25 := by
  have checked : ∀ k : Fin 28, 0<k.val →
      (endpoint (upper source) k.val=upper (endpoint source k.val) ↔ k.val=25) := by
    decide +kernel
  exact checked k positive

/-- The physically smaller intermediate has unit residue. Either orientation
    gives an exact equivalence of comparison labels on the whole source ray. -/
theorem reentry {r : Receipt} (mem : r ∈ gates) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    0<value r.gate t ∧ value r.gate t%9=1 ∧ value r.gate t<value source t ∧
    (Q P (value source t) ↔ Q P (value r.gate t)) := by
  have check := List.all_eq_true.mp checked r mem
  unfold valid at check
  obtain ⟨bin,pos,small,slope,unit,flat,lo,hi⟩ := of_decide_eq_true check
  have below := Nat.mul_le_mul_right t slope
  have src := stopped (f:=source) (lo:=lowerStop) (hi:=upperStop) (k:=27)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
  have gate := stopped pos bin lo hi t
  refine ⟨by unfold value; omega,mod_val _ _ _ _ unit flat,by unfold value; omega,?_⟩
  cases h : r.reverse <;> simp only [h,Bool.false_eq_true,↓reduceIte] at gate
  · have left := meet_labels inv ⟨27,r.clock,src.1.trans gate.1.symm⟩
    have right := meet_labels inv ⟨27,r.clock,src.2.trans gate.2.symm⟩
    exact iff_congr left right
  · have left := meet_labels inv ⟨27,r.clock,src.1.trans gate.2.symm⟩
    have right := meet_labels inv ⟨27,r.clock,src.2.trans gate.1.symm⟩
    exact (iff_congr left right).trans iff_comm

#print axioms returns
#print axioms reentry
#print axioms unique_return
end CollatzConjecture.Row314Ray12UnitReentry

