import Collatz.Community.Ledger.OriginalSingleCells
namespace CollatzConjecture.PositiveReversalCells
open MersenneFiveWords (val normal Form)
open OriginalSingleCells (upper)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords

set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
structure Cell where
  parent : Form
  donor : Form
  clock : ℕ

def good (w : Cell) : Bool := decide (
  0<w.parent.1 ∧ w.parent.1<w.parent.2 ∧ w.parent.1%81=10 ∧ w.parent.2%81=0 ∧
  0<w.donor.1 ∧ (w.donor.1%1152=91 ∨ w.donor.1%1152=667) ∧ w.donor.2%1152=0 ∧
  81000*w.donor.1<60831*w.parent.1 ∧ 81000*w.donor.2≤60831*w.parent.2 ∧
  ok w.donor (upper w.parent) w.clock 0=true ∧ ok (upper w.donor) w.parent w.clock 0=true)

theorem discharge {w : Cell} (pass : good w=true) (k : ℕ)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (pay : ∀ c,0<c → normal c → c%9=1 → 81000*c<60831*val k w.parent → (P c ↔ P (9*c-1))) :
    P (val k w.parent) ↔ P (9*val k w.parent-1) := by
  obtain ⟨pos,_,_,_,cpos,row,step,initial,sl,left,right⟩:=of_decide_eq_true pass
  have gatePos : 0<val k w.donor := by unfold val;omega
  have rest : w.donor.2*k%1152=0 := by rw [Nat.mul_mod,step,Nat.zero_mul]
  have dy : val k w.donor%1152=w.donor.1%1152 := by unfold val;rw [Nat.add_mod,rest];simp
  have tariff (x : ℕ) (phase : x%1152=91 ∨ x%1152=667) : normal x := by
    clear * - phase
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;norm_num at h;omega
  have nr:=tariff (val k w.donor) (dy ▸ row)
  have cash : 81000*val k w.donor<60831*val k w.parent := by
    have hs:=Nat.mul_le_mul_right k sl
    unfold val;rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc];omega
  have lower:=follow inv k _ _ _ _ left
  have upperGate:=follow inv k _ _ _ _ right
  have uf (x : Form) (h : 0<x.1) : val k (upper x)=9*val k x-1 := by unfold val upper;rw [Nat.mul_add];ring_nf;omega
  rw [uf _ pos] at lower;rw [uf _ cpos] at upperGate
  exact upperGate.symm.trans ((pay _ gatePos nr (by omega) cash).symm.trans lower)

theorem decompose {w : Cell} {b : ℕ} (tag : b%w.parent.2=w.parent.1) :
    val (b/w.parent.2) w.parent=b := by
  have e:=Nat.mod_add_div b w.parent.2
  rwa [tag] at e

end CollatzConjecture.PositiveReversalCells
