import Collatz.Community.Ledger.TriplingClockEightTransportContract
import Collatz.Community.Ledger.TriplingDepthSevenPriceBank
import Collatz.Community.Ledger.TriplingClockEightOneThirdCover
import Collatz.Community.Ledger.TriplingClockEightThirdMiddle
import Collatz.Community.Ledger.TriplingClockEightThirdHigh
import Collatz.Community.Ledger.TriplingClockEightThirdFifth
import Collatz.Community.Ledger.TriplingClockEightZeroThird

/-! Fixed affine route certificates repriced at the depth-one clock-eight charge.
The trees and words come from the previously checked depth-zero and middle profiles. -/
namespace CollatzConjecture
open TriplingAffineRoute TriplingAffinePairRoute
open TriplingDepthSevenPriceBank (rule)
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
namespace TriplingDepthSevenEightCheckedMiddle.One
open private wallet form interval low high book6 book8 book9 book10 book7 book40 book5 book42 book43 book46 book47 book49 book52 book84 book85 book51 book86 book87 book50 book88 book48 book45 book89 book90 book44 book41 book4 book91 book3 book92 book2 book96 book118 book95 book150 book172 book149 book94 book196 book218 book195 book240 book194 book93 book1 book269 book270 book292 book268 book305 book267 book306 book266 book307 book265 book336 book264 book0 from Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
open private target from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
def test (a s _ : ℕ) : List ℕ → Bool
  | [] => accepts rule (interval low) (wallet a s) (form 1 a s) (1,0) &&
      accepts rule (interval high) (wallet a s) (form 9 a s) (1,0)
  | 0 :: w => accepts rule (interval w) (wallet a s) (form 3 a s) (1,0)
  | _ :: _ => accepts rule target (wallet a s) (105+162*a,162*s) (form 3 a s)
private theorem ok6 : TriplingDescentWords.accepts test 0 book6 0 96=true := by decide +kernel
private theorem ok8 : TriplingDescentWords.accepts test 0 book8 32 288=true := by decide +kernel
private theorem ok9 : TriplingDescentWords.accepts test 0 book9 128 288=true := by decide +kernel
private theorem ok10 : TriplingDescentWords.accepts test 0 book10 224 288=true := by decide +kernel
private theorem ok7 : TriplingDescentWords.accepts test 0 book7 32 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok8,ok9⟩,ok10⟩
private theorem ok40 : TriplingDescentWords.accepts test 0 book40 64 96=true := by decide +kernel
private theorem ok5 : TriplingDescentWords.accepts test 0 book5 0 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok6,ok7⟩,ok40⟩
private theorem ok42 : TriplingDescentWords.accepts test 0 book42 16 96=true := by decide +kernel
private theorem ok43 : TriplingDescentWords.accepts test 0 book43 48 96=true := by decide +kernel
private theorem ok46 : TriplingDescentWords.accepts test 0 book46 80 864=true := by decide +kernel
private theorem ok47 : TriplingDescentWords.accepts test 0 book47 368 864=true := by decide +kernel
private theorem ok49 : TriplingDescentWords.accepts test 0 book49 656 2592=true := by decide +kernel
private theorem ok52 : TriplingDescentWords.accepts test 0 book52 1520 23328=true := by decide +kernel
private theorem ok84 : TriplingDescentWords.accepts test 0 book84 9296 23328=true := by decide +kernel
private theorem ok85 : TriplingDescentWords.accepts test 0 book85 17072 23328=true := by decide +kernel
private theorem ok51 : TriplingDescentWords.accepts test 0 book51 1520 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok52,ok84⟩,ok85⟩
private theorem ok86 : TriplingDescentWords.accepts test 0 book86 4112 7776=true := by decide +kernel
private theorem ok87 : TriplingDescentWords.accepts test 0 book87 6704 7776=true := by decide +kernel
private theorem ok50 : TriplingDescentWords.accepts test 0 book50 1520 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok51,ok86⟩,ok87⟩
private theorem ok88 : TriplingDescentWords.accepts test 0 book88 2384 2592=true := by decide +kernel
private theorem ok48 : TriplingDescentWords.accepts test 0 book48 656 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok49,ok50⟩,ok88⟩
private theorem ok45 : TriplingDescentWords.accepts test 0 book45 80 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok46,ok47⟩,ok48⟩
private theorem ok89 : TriplingDescentWords.accepts test 0 book89 176 288=true := by decide +kernel
private theorem ok90 : TriplingDescentWords.accepts test 0 book90 272 288=true := by decide +kernel
private theorem ok44 : TriplingDescentWords.accepts test 0 book44 80 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok45,ok89⟩,ok90⟩
private theorem ok41 : TriplingDescentWords.accepts test 0 book41 16 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok42,ok43⟩,ok44⟩
private theorem ok4 : TriplingDescentWords.accepts test 0 book4 0 16=true := Bool.and_eq_true_iff.mpr ⟨ok5,ok41⟩
private theorem ok91 : TriplingDescentWords.accepts test 0 book91 8 16=true := by decide +kernel
private theorem ok3 : TriplingDescentWords.accepts test 0 book3 0 8=true := Bool.and_eq_true_iff.mpr ⟨ok4,ok91⟩
private theorem ok92 : TriplingDescentWords.accepts test 0 book92 4 8=true := by decide +kernel
private theorem ok2 : TriplingDescentWords.accepts test 0 book2 0 4=true := Bool.and_eq_true_iff.mpr ⟨ok3,ok92⟩
private theorem ok96 : TriplingDescentWords.accepts test 0 book96 2 32=true := by decide +kernel
private theorem ok118 : TriplingDescentWords.accepts test 0 book118 18 32=true := by decide +kernel
private theorem ok95 : TriplingDescentWords.accepts test 0 book95 2 16=true := Bool.and_eq_true_iff.mpr ⟨ok96,ok118⟩
private theorem ok150 : TriplingDescentWords.accepts test 0 book150 10 32=true := by decide +kernel
private theorem ok172 : TriplingDescentWords.accepts test 0 book172 26 32=true := by decide +kernel
private theorem ok149 : TriplingDescentWords.accepts test 0 book149 10 16=true := Bool.and_eq_true_iff.mpr ⟨ok150,ok172⟩
private theorem ok94 : TriplingDescentWords.accepts test 0 book94 2 8=true := Bool.and_eq_true_iff.mpr ⟨ok95,ok149⟩
private theorem ok196 : TriplingDescentWords.accepts test 0 book196 6 32=true := by decide +kernel
private theorem ok218 : TriplingDescentWords.accepts test 0 book218 22 32=true := by decide +kernel
private theorem ok195 : TriplingDescentWords.accepts test 0 book195 6 16=true := Bool.and_eq_true_iff.mpr ⟨ok196,ok218⟩
private theorem ok240 : TriplingDescentWords.accepts test 0 book240 14 16=true := by decide +kernel
private theorem ok194 : TriplingDescentWords.accepts test 0 book194 6 8=true := Bool.and_eq_true_iff.mpr ⟨ok195,ok240⟩
private theorem ok93 : TriplingDescentWords.accepts test 0 book93 2 4=true := Bool.and_eq_true_iff.mpr ⟨ok94,ok194⟩
private theorem ok1 : TriplingDescentWords.accepts test 0 book1 0 2=true := Bool.and_eq_true_iff.mpr ⟨ok2,ok93⟩
private theorem ok269 : TriplingDescentWords.accepts test 0 book269 1 96=true := by decide +kernel
private theorem ok270 : TriplingDescentWords.accepts test 0 book270 33 96=true := by decide +kernel
private theorem ok292 : TriplingDescentWords.accepts test 0 book292 65 96=true := by decide +kernel
private theorem ok268 : TriplingDescentWords.accepts test 0 book268 1 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok269,ok270⟩,ok292⟩
private theorem ok305 : TriplingDescentWords.accepts test 0 book305 17 32=true := by decide +kernel
private theorem ok267 : TriplingDescentWords.accepts test 0 book267 1 16=true := Bool.and_eq_true_iff.mpr ⟨ok268,ok305⟩
private theorem ok306 : TriplingDescentWords.accepts test 0 book306 9 16=true := by decide +kernel
private theorem ok266 : TriplingDescentWords.accepts test 0 book266 1 8=true := Bool.and_eq_true_iff.mpr ⟨ok267,ok306⟩
private theorem ok307 : TriplingDescentWords.accepts test 0 book307 5 8=true := by decide +kernel
private theorem ok265 : TriplingDescentWords.accepts test 0 book265 1 4=true := Bool.and_eq_true_iff.mpr ⟨ok266,ok307⟩
private theorem ok336 : TriplingDescentWords.accepts test 0 book336 3 4=true := by decide +kernel
private theorem ok264 : TriplingDescentWords.accepts test 0 book264 1 2=true := Bool.and_eq_true_iff.mpr ⟨ok265,ok336⟩
theorem ok0 : TriplingDescentWords.accepts test 0 book0 0 1=true := Bool.and_eq_true_iff.mpr ⟨ok1,ok264⟩
end TriplingDepthSevenEightCheckedMiddle.One

namespace TriplingDepthSevenEightCheckedMiddle.Three
open private book from Collatz.Community.Ledger.TriplingClockEightDepthThreeFifth
def test (a s _ : ℕ) (p : List ℕ) : Bool :=
  accepts rule (.interval p []) (6616+36864*a,36864*s) (785+4374*a,4374*s) (1,0)
theorem checked : TriplingDescentWords.accepts test 0 book 0 1=true := by decide +kernel

end TriplingDepthSevenEightCheckedMiddle.Three

namespace TriplingDepthSevenEightCheckedHigh
open private Certified from Collatz.Community.Ledger.TriplingClockEightHighProfiles
theorem checked : Certified TriplingDepthSevenPriceBank.rule := by decide +kernel

end TriplingDepthSevenEightCheckedHigh

namespace TriplingDepthSevenEightCheckedFifth
open private phaseCell shortBook from Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
def shortTest (k s _ : ℕ) (word : List ℕ) : Bool :=
  decide (phaseCell k s 32 0 ∨ phaseCell k s 16 12 ∨ phaseCell k s 32 8 ∨ phaseCell k s 64 48) ||
  accepts rule (.interval word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (1,0) ||
  accepts rule (.join word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (141+486*k,486*s)
theorem shortChecked : TriplingDescentWords.accepts shortTest 0 shortBook 0 1=true := by decide +kernel

end TriplingDepthSevenEightCheckedFifth

namespace TriplingDepthSevenEightCheckedZero
open TriplingClockEightThirdPriceBank (caps)
open private defaultRoute routes books from Collatz.Community.Ledger.TriplingClockEightZeroThird
def test (fee j h _ : ℕ) : List ℕ → Bool
  | [] => decide (fee=9 ∧ j=26 ∧ h=27)
  | i::_ => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(2323+4608*j),fee*4608*h) (2323+4608*j,4608*h) (20906+41472*j,41472*h)
def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (test (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true := by
  exact (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (test (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i
theorem default_checked :
    accepts rule defaultRoute (25553,50688) (2323,4608) (20906,41472)=true := by decide +kernel

end TriplingDepthSevenEightCheckedZero
namespace TriplingDepthSevenEightCheckedOne
open TriplingClockEightOnePriceBank (caps)
open private defaultRoute routes books from Collatz.Community.Ledger.TriplingClockEightOneThirdCover
def test (fee j h _ : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [i] => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(550+9216*j),fee*9216*h) (550+9216*j,9216*h) (4949+82944*j,82944*h)
  | _ => false
def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (test (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true := by
  exact (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (test (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i
theorem default_checked :
    accepts rule defaultRoute (2750,46080) (550,9216) (4949,82944)=true := by decide +kernel
end TriplingDepthSevenEightCheckedOne
end CollatzConjecture

namespace CollatzConjecture.TriplingDepthSevenEight
open TriplingClockEightTransport TriplingDepthSevenPriceBank
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem certified : Certified rule where
  MiddleOneOk0 := TriplingDepthSevenEightCheckedMiddle.One.ok0
  MiddleThreeChecked := TriplingDepthSevenEightCheckedMiddle.Three.checked
  HighChecked := TriplingDepthSevenEightCheckedHigh.checked
  FifthShortChecked := TriplingDepthSevenEightCheckedFifth.shortChecked
  ZeroChecked := TriplingDepthSevenEightCheckedZero.checked
  ZeroDefault_checked := TriplingDepthSevenEightCheckedZero.default_checked
  OneChecked := TriplingDepthSevenEightCheckedOne.checked
  OneDefault_checked := TriplingDepthSevenEightCheckedOne.default_checked
  checkDeep0 := by unfold Deep.atom0; decide +kernel
  checkDeep1 := by unfold Deep.atom1; decide +kernel
  checkDeep2 := by unfold Deep.atom2; decide +kernel
  checkDeep3 := by unfold Deep.atom3; decide +kernel
  checkDeep4 := by unfold Deep.atom4; decide +kernel
  checkDeep5 := by unfold Deep.atom5; decide +kernel
  checkDeep6 := by unfold Deep.atom6; decide +kernel
  checkDeep7 := by unfold Deep.atom7; decide +kernel
  checkDeep8 := by unfold Deep.atom8; decide +kernel
  checkDeep9 := by unfold Deep.atom9; decide +kernel
  checkShallow0 := by unfold Shallow.atom0; decide +kernel
  checkShallow1 := by unfold Shallow.atom1; decide +kernel
  checkShallow2 := by unfold Shallow.atom2; decide +kernel
  checkShallow3 := by unfold Shallow.atom3; decide +kernel
  checkShallow4 := by unfold Shallow.atom4; decide +kernel
  checkShallow5 := by unfold Shallow.atom5; decide +kernel
  checkShallow6 := by unfold Shallow.atom6; decide +kernel
  checkShallow7 := by unfold Shallow.atom7; decide +kernel
  checkShallow8 := by unfold Shallow.atom8; decide +kernel
  checkShallow9 := by unfold Shallow.atom9; decide +kernel
  checkShallow10 := by unfold Shallow.atom10; decide +kernel
  checkM20 := by unfold M2.atom0; decide +kernel
  checkM21 := by unfold M2.atom1; decide +kernel
  checkZ0 := by unfold Z.atom0; decide +kernel
  checkZ1 := by unfold Z.atom1; decide +kernel
  checkH0 := by unfold H.atom0; decide +kernel
#print axioms certified
end CollatzConjecture.TriplingDepthSevenEight
