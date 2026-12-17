import Collatz.Community.Ledger.PositiveReversalCells
import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.ScaledOuterWallet
namespace CollatzConjecture.TernaryEvenDonorBook
open MersenneFiveWords (val Form)
open OriginalSingleCells (upper)
open PositiveReversalCells (Cell decompose)
open TriplingNineStackedThree EvenCoverActualParent
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
def good (w : Cell) := decide (
  0<w.parent.1 ∧ w.parent.1<w.parent.2 ∧ w.parent.1%81=28 ∧ w.parent.2%81=0 ∧
  0<w.donor.1 ∧ w.donor.1%576=244 ∧ w.donor.2%576=0 ∧
  81000*w.donor.1<60831*w.parent.1 ∧ 81000*w.donor.2≤60831*w.parent.2 ∧
  ok w.donor (upper w.parent) w.clock 0=true ∧ ok (upper w.donor) w.parent w.clock 0=true)
def rows : List Cell := [
  ⟨(509834602,31381059609), (314003188,19327352832), 31⟩,
  ⟨(6553913095,31381059609), (4036504564,19327352832), 31⟩,
  ⟨(11437324444,31381059609), (7044159988,19327352832), 31⟩,
  ⟨(28408892779,31381059609), (17496818164,19327352832), 31⟩,
  ⟨(31895677180,94143178827), (13096201204,38654705664), 32⟩,
  ⟨(64678146706,94143178827), (26556514804,38654705664), 32⟩,
  ⟨(69901148854,94143178827), (28701052660,38654705664), 32⟩,
  ⟨(86292383617,94143178827), (35431209460,38654705664), 32⟩,
  ⟨(151503382963,282429536481), (41471007220,77309411328), 33⟩,
  ⟨(211123091548,282429536481), (57790704628,77309411328), 33⟩,
  ⟨(260296795837,282429536481), (71251018228,77309411328), 33⟩,
  ⟨(268131299059,282429536481), (73395556084,77309411328), 33⟩]
def covers (b : ℕ) := rows.any (fun w=>b%w.parent.2==w.parent.1)
def seed : Cell := ⟨(28408892779,31381059609),(17496818164,19327352832),31⟩
theorem seed_mem : seed∈rows := by simp [seed,rows]
theorem checked : rows.all good=true := by decide +kernel
theorem distinct : rows.Pairwise (fun x y=>decide (x.parent.2∣y.parent.2 ∧ y.parent.1%x.parent.2≠x.parent.1)=true) := by decide +kernel
theorem count : rows.length=12 ∧ (rows.map (fun w=>7625597484987/w.parent.2)).sum=1404 := by decide +kernel
theorem phase {b : ℕ} (yes : covers b=true) : b%81=28 := by
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨_,_,base,step,_⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  rw [←beq_iff_eq.mp hit,Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero step)] at base;exact base

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ) (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (yes : covers b=true) : P b ↔ P (9*b-1) := by
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨pos,_,_,_,cpos,row,step,initial,sl,left,right⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  let k:=b/w.parent.2
  have addr : val k w.parent=b := decompose (beq_iff_eq.mp hit)
  have rest : w.donor.2*k%576=0 := by rw [Nat.mul_mod,step,Nat.zero_mul]
  have dy : val k w.donor%576=244 := by unfold val;rw [Nat.add_mod,rest,row]
  have cash : 81000*val k w.donor<60831*val k w.parent := by
    have hs:=Nat.mul_le_mul_right k sl
    unfold val;rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc];omega
  have tariff : W (val k w.donor)=81000*val k w.donor := by
    let d:=val k w.donor
    have hw : d=HeightThreeNormalForm.source (d/576) := by
      change d%576=244 at dy;unfold HeightThreeNormalForm.source;omega
    exact (congrArg W hw).trans ((HeightThreeNormalForm.price _).trans (congrArg (81000*·) hw.symm))
  rw [addr] at cash
  have gate:=below (val k w.donor) (by unfold val;omega) (by omega)
    (by rw [tariff];exact cash.trans_le (ScaledOuterWallet.floor bot))
  have lower:=follow inv k _ _ _ _ left
  have upperGate:=follow inv k _ _ _ _ right
  have uf (x : Form) (h : 0<x.1) : val k (upper x)=9*val k x-1 := by unfold val upper;rw [Nat.mul_add];ring_nf;omega
  rw [uf _ pos,addr] at lower;rw [uf _ cpos,addr] at upperGate
  exact upperGate.symm.trans (gate.symm.trans lower)
#print axioms phase
#print axioms pay
end CollatzConjecture.TernaryEvenDonorBook
