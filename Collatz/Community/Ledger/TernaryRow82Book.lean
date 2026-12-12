import Collatz.Community.Ledger.PositiveReversalCells
import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.ScaledOuterWallet
namespace CollatzConjecture.TernaryRow82Book
open MersenneFiveWords (val Form)
open OriginalSingleCells (upper)
open PositiveReversalCells (Cell decompose)
open TriplingNineStackedThree EvenCoverActualParent
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
def good (w : Cell) := decide (
  0<w.parent.1 ∧ w.parent.1<w.parent.2 ∧ w.parent.1%9=1 ∧ w.parent.2%9=0 ∧
  0<w.donor.1 ∧ w.donor.1%576=82 ∧ w.donor.2%576=0 ∧
  243000*w.donor.1<60831*w.parent.1 ∧ 243000*w.donor.2≤60831*w.parent.2 ∧
  ok w.donor (upper w.parent) w.clock 0=true ∧ ok (upper w.donor) w.parent w.clock 0=true)
def rows : List Cell := [
  ⟨(2533030489,10460353203), (585027730,2415919104), 28⟩,
  ⟨(10190563858,10460353203), (2353608658,2415919104), 28⟩,
  ⟨(21660123520,31381059609), (3335075794,4831838208), 29⟩,
  ⟨(25864353271,31381059609), (3982413970,4831838208), 29⟩,
  ⟨(460410589,94143178827), (94521106,19327352832), 31⟩,
  ⟨(2846934973,94143178827), (584468434,19327352832), 31⟩,
  ⟨(5244973912,94143178827), (1076779666,19327352832), 31⟩,
  ⟨(7483403404,94143178827), (768161746,9663676416), 30⟩,
  ⟨(10204595146,94143178827), (2094977170,19327352832), 31⟩,
  ⟨(12208976776,94143178827), (2506471570,19327352832), 31⟩,
  ⟨(17431978924,94143178827), (3578740498,19327352832), 31⟩,
  ⟨(20913980356,94143178827), (4293586450,19327352832), 31⟩,
  ⟨(36967750084,94143178827), (7589384146,19327352832), 31⟩,
  ⟨(38708750800,94143178827), (7946807122,19327352832), 31⟩,
  ⟨(45720051913,94143178827), (9386209234,19327352832), 31⟩,
  ⟨(47461052629,94143178827), (9743632210,19327352832), 31⟩,
  ⟨(55437450598,94143178827), (11381166226,19327352832), 31⟩,
  ⟨(58048951672,94143178827), (11917300690,19327352832), 31⟩,
  ⟨(58339118458,94143178827), (11976871186,19327352832), 31⟩,
  ⟨(60861337444,94143178827), (6247338130,9663676416), 30⟩,
  ⟨(62691620248,94143178827), (12870428626,19327352832), 31⟩,
  ⟨(77341854295,94143178827), (15878084050,19327352832), 31⟩,
  ⟨(77658806953,94143178827), (15943153618,19327352832), 31⟩,
  ⟨(22755423421,282429536481), (3114419986,38654705664), 32⟩,
  ⟨(26335209997,282429536481), (3604367314,38654705664), 32⟩,
  ⟨(90644885407,282429536481), (12406108114,38654705664), 32⟩,
  ⟨(93256386481,282429536481), (12763531090,38654705664), 32⟩,
  ⟨(138077588980,282429536481), (18897982930,38654705664), 32⟩,
  ⟨(161169445693,282429536481), (22058448850,38654705664), 32⟩,
  ⟨(171147036646,282429536481), (23424031378,38654705664), 32⟩,
  ⟨(174504680884,282429536481), (11941787602,19327352832), 31⟩,
  ⟨(181593040942,282429536481), (24853723282,38654705664), 32⟩,
  ⟨(189427544164,282429536481), (25925992210,38654705664), 32⟩,
  ⟨(194650546312,282429536481), (26640838162,38654705664), 32⟩,
  ⟨(201202896223,282429536481), (27537625234,38654705664), 32⟩,
  ⟨(218731200904,282429536481), (29936635858,38654705664), 32⟩,
  ⟨(221342701978,282429536481), (30294058834,38654705664), 32⟩,
  ⟨(246435751675,282429536481), (33728417938,38654705664), 32⟩,
  ⟨(250353003286,282429536481), (34264552402,38654705664), 32⟩,
  ⟨(250788253465,282429536481), (34324122898,38654705664), 32⟩,
  ⟨(254571581944,282429536481), (17420963986,19327352832), 31⟩,
  ⟨(257317006150,282429536481), (35217680338,38654705664), 32⟩,
  ⟨(87966422767,847288609443), (8026346962,77309411328), 33⟩,
  ⟨(137570594266,847288609443), (12552395410,77309411328), 33⟩,
  ⟨(142607060623,847288609443), (6505969618,38654705664), 32⟩,
  ⟨(153239600710,847288609443), (13982087314,77309411328), 33⟩,
  ⟨(164991355543,847288609443), (15054356242,77309411328), 33⟩,
  ⟨(172825858765,847288609443), (15769202194,77309411328), 33⟩,
  ⟨(208946840653,847288609443), (19064999890,77309411328), 33⟩,
  ⟨(212864092264,847288609443), (19422422866,77309411328), 33⟩,
  ⟨(256379544226,847288609443), (23392916434,77309411328), 33⟩,
  ⟨(262707412213,847288609443), (11985146002,38654705664), 32⟩,
  ⟨(266825548522,847288609443), (24346044370,77309411328), 33⟩,
  ⟨(286435403803,847288609443), (26135312338,77309411328), 33⟩,
  ⟨(338627479150,847288609443), (30897489682,77309411328), 33⟩,
  ⟨(343997159014,847288609443), (31387437010,77309411328), 33⟩,
  ⟨(346485579598,847288609443), (31614488722,77309411328), 33⟩,
  ⟨(440461672129,847288609443), (40189177810,77309411328), 33⟩,
  ⟨(444378923740,847288609443), (40546600786,77309411328), 33⟩,
  ⟨(674147971531,847288609443), (61511487634,77309411328), 33⟩,
  ⟨(680676724216,847288609443), (62107192594,77309411328), 33⟩,
  ⟨(1365693544396,2541865828329), (41536796626,77309411328), 33⟩,
  ⟨(1545844071781,2541865828329), (47015973010,77309411328), 33⟩]
def covers (b : ℕ) := rows.any (fun w=>b%w.parent.2==w.parent.1)
def seed : Cell := ⟨(77341854295,94143178827),(15878084050,19327352832),31⟩
theorem seed_mem : seed∈rows := by simp [seed,rows]
theorem checked : rows.all good=true := by decide +kernel
theorem distinct : rows.Pairwise (fun x y=>decide (x.parent.2∣y.parent.2 ∧ y.parent.1%x.parent.2≠x.parent.1)=true) := by decide +kernel
theorem count : rows.length=63 ∧ (rows.map (fun w=>7625597484987/w.parent.2)).sum=4173 := by decide +kernel
theorem phase {b : ℕ} (yes : covers b=true) : b%9=1 := by
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨_,_,base,step,_⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  rw [←beq_iff_eq.mp hit,Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero step)] at base;exact base

theorem fee82 {x : ℕ} (h : x%576=82) : W x=243000*x := by
  have row : x%288=82 := by omega
  have no224 : x%288≠244 := by omega
  have no303 : x%144≠91 := by omega
  have low : ¬4∣46+162*(x/288) := by omega
  have phase : (3*(x/288))%12≠9 := by omega
  have bot : Bottom x:= Or.inr (Or.inr row)
  have mult : residueMultiplier x=243 := by
    simp [residueMultiplier,weight224,no224,no303,row,phase]
  have ext : ThreeExtendedSkipRank.W x=243*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,high⟩)
      · exact off bot
      · exact no224 bad
      · exact no303 bad
      exact low ((by decide +kernel : (4:ℕ)∣2^22).trans high)),
      ite_eq_right (by rintro ⟨_,four,_⟩;exact low four)]
    unfold residueRank;rw [mult,ThreeOriginalPrices.rank_bottom x bot]
  change ThreeLow224RankWindow.W 1 x=243000*x
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;exact no224 bad)]
  split <;> rw [ext] <;> ring

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ) (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (yes : covers b=true) : P b ↔ P (9*b-1) := by
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨pos,_,_,_,cpos,row,step,initial,sl,left,right⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  let k:=b/w.parent.2
  have addr : val k w.parent=b := decompose (beq_iff_eq.mp hit)
  have rest : w.donor.2*k%576=0 := by rw [Nat.mul_mod,step,Nat.zero_mul]
  have dy : val k w.donor%576=82 := by unfold val;rw [Nat.add_mod,rest,row]
  have cash : 243000*val k w.donor<60831*val k w.parent := by
    have hs:=Nat.mul_le_mul_right k sl
    unfold val;rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc];omega
  have tariff:=fee82 dy
  rw [addr] at cash
  have gate:=below (val k w.donor) (by unfold val;omega) (by omega)
    (by rw [tariff];exact cash.trans_le (ScaledOuterWallet.floor bot))
  have lower:=follow inv k _ _ _ _ left
  have upperGate:=follow inv k _ _ _ _ right
  have uf (x : Form) (h : 0<x.1) : val k (upper x)=9*val k x-1 := by unfold val upper;rw [Nat.mul_add];ring_nf;omega
  rw [uf _ pos,addr] at lower;rw [uf _ cpos,addr] at upperGate
  exact upperGate.symm.trans (gate.symm.trans lower)
#print axioms fee82
#print axioms phase
#print axioms pay
end CollatzConjecture.TernaryRow82Book
