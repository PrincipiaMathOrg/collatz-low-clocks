import Collatz.Community.Ledger.TriplingClockEightOnePriceBank
import Collatz.Community.Ledger.TriplingClockEightOneThirdCover
import Collatz.Community.Ledger.TriplingClockEightThirdMiddle
import Collatz.Community.Ledger.TriplingClockEightThirdHigh
import Collatz.Community.Ledger.TriplingClockEightThirdFifth
import Collatz.Community.Ledger.TriplingClockEightZeroThird

/-! Fixed affine route certificates repriced at the depth-one clock-eight charge.
The trees and words come from the previously checked depth-zero and middle profiles. -/
namespace CollatzConjecture
open TriplingAffineRoute TriplingAffinePairRoute
open TriplingAffinePriceBank
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
namespace TriplingClockEightTransportMiddle.One
open private wallet form interval low high book6 book8 book9 book10 book7 book40 book5 book42 book43 book46 book47 book49 book52 book84 book85 book51 book86 book87 book50 book88 book48 book45 book89 book90 book44 book41 book4 book91 book3 book92 book2 book96 book118 book95 book150 book172 book149 book94 book196 book218 book195 book240 book194 book93 book1 book269 book270 book292 book268 book305 book267 book306 book266 book307 book265 book336 book264 book0 from Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
open private target from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
def test (rule : Rule) (a s _ : ℕ) : List ℕ → Bool
  | [] => accepts rule (interval low) (wallet a s) (form 1 a s) (1,0) &&
      accepts rule (interval high) (wallet a s) (form 9 a s) (1,0)
  | 0 :: w => accepts rule (interval w) (wallet a s) (form 3 a s) (1,0)
  | _ :: _ => accepts rule target (wallet a s) (105+162*a,162*s) (form 3 a s)
def ok0Prop (r : Rule) : Prop := TriplingDescentWords.accepts (test r) 0 book0 0 1=true
end TriplingClockEightTransportMiddle.One

namespace TriplingClockEightTransportMiddle.Three
open private book from Collatz.Community.Ledger.TriplingClockEightDepthThreeFifth
def test (rule : Rule) (a s _ : ℕ) (p : List ℕ) : Bool :=
  accepts rule (.interval p []) (6616+36864*a,36864*s) (785+4374*a,4374*s) (1,0)
def checkedProp (r : Rule) : Prop := TriplingDescentWords.accepts (test r) 0 book 0 1=true
end TriplingClockEightTransportMiddle.Three

namespace TriplingClockEightTransportHigh
open private Certified from Collatz.Community.Ledger.TriplingClockEightHighProfiles
def checkedProp (r : Rule) : Prop := Certified r
end TriplingClockEightTransportHigh

namespace TriplingClockEightTransportFifth
open private phaseCell shortBook from Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
def shortTest (rule : Rule) (k s _ : ℕ) (word : List ℕ) : Bool :=
  decide (phaseCell k s 32 0 ∨ phaseCell k s 16 12 ∨ phaseCell k s 32 8 ∨ phaseCell k s 64 48) ||
  accepts rule (.interval word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (1,0) ||
  accepts rule (.join word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (141+486*k,486*s)
def shortCheckedProp (r : Rule) : Prop := TriplingDescentWords.accepts (shortTest r) 0 shortBook 0 1=true
end TriplingClockEightTransportFifth

namespace TriplingClockEightTransportZero
open TriplingClockEightThirdPriceBank (caps)
open private defaultRoute routes books from Collatz.Community.Ledger.TriplingClockEightZeroThird
def test (rule : Rule) (fee j h _ : ℕ) : List ℕ → Bool
  | [] => decide (fee=9 ∧ j=26 ∧ h=27)
  | i::_ => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(2323+4608*j),fee*4608*h) (2323+4608*j,4608*h) (20906+41472*j,41472*h)
def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
def checkedProp (r : Rule) : Prop := ∀ i : Fin caps.length, TriplingDescentWords.accepts (test r (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true
def default_checkedProp (r : Rule) : Prop := accepts r defaultRoute (25553,50688) (2323,4608) (20906,41472)=true
end TriplingClockEightTransportZero

namespace TriplingClockEightTransportOne
open TriplingClockEightOnePriceBank (caps)
open private defaultRoute routes books from Collatz.Community.Ledger.TriplingClockEightOneThirdCover
def test (rule : Rule) (fee j h _ : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [i] => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(550+9216*j),fee*9216*h) (550+9216*j,9216*h) (4949+82944*j,82944*h)
  | _ => false
def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
def checkedProp (r : Rule) : Prop := ∀ i : Fin caps.length, TriplingDescentWords.accepts (test r (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true
def default_checkedProp (r : Rule) : Prop := accepts r defaultRoute (2750,46080) (550,9216) (4949,82944)=true
end TriplingClockEightTransportOne

namespace TriplingClockEightTransport
namespace Deep
open private poleLower poleUpper eLower eUpper aLower aUpper gLower gUpper bLower bUpper from Collatz.Community.Ledger.TriplingClockEightWeakDeep
def atom0 (rule : Rule) : Prop := accepts rule poleLower (234901173484, 417942208512) (18581049855, 33059881728) (1, 0)=true
def atom1 (rule : Rule) : Prop := accepts rule poleUpper (234901173484, 417942208512) (55743149567, 99179645184) (1, 0)=true
def atom2 (rule : Rule) : Prop := accepts rule eLower (226540, 2359296) (84952, 884736) (1, 0)=true
def atom3 (rule : Rule) : Prop := accepts rule eUpper (226540, 2359296) (764567, 7962624) (17919, 186624)=true
def atom4 (rule : Rule) : Prop := accepts rule aLower (226540, 2359296) (169903, 1769472) (17919, 186624)=true
def atom5 (rule : Rule) : Prop := accepts rule aUpper (226540, 2359296) (169903, 1769472) (161275, 1679616)=true
def atom6 (rule : Rule) : Prop := accepts rule gLower (226540, 2359296) (254854, 2654208) (53759, 559872)=true
def atom7 (rule : Rule) : Prop := accepts rule gUpper (226540, 2359296) (2293685, 23887872) (161275, 1679616)=true
def atom8 (rule : Rule) : Prop := accepts rule bLower (226540, 2359296) (226540, 2359296) (17920, 186624)=true
def atom9 (rule : Rule) : Prop := accepts rule bUpper (226540, 2359296) (2038859, 21233664) (53759, 559872)=true
end Deep

namespace Shallow
open private ePriceLo ePriceUp eExceptLow eExceptHigh positive negative direct target neighborM neighborH from Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
open private weak from Collatz.Community.Ledger.TriplingClockEightFundedBase
def atom0 (rule : Rule) : Prop := accepts rule ePriceLo (5356, 36864) (2008, 13824) (111, 768)=true
def atom1 (rule : Rule) : Prop := accepts rule ePriceUp (5356, 36864) (18071, 124416) (423, 2916)=true
def atom2 (rule : Rule) : Prop := accepts rule eExceptLow (6339028204, 6530347008) (501427035, 516560652) (1, 0)=true
def atom3 (rule : Rule) : Prop := accepts rule eExceptHigh (6339028204, 6530347008) (1504281107, 1549681956) (1, 0)=true
def atom4 (rule : Rule) : Prop := accepts rule positive (1769698540, 156728328192) (419957759, 37192366944) (1, 0)=true
def atom5 (rule : Rule) : Prop := accepts rule negative (104947905772, 156728328192) (24904629983, 37192366944) (1, 0)=true
def atom6 (rule : Rule) : Prop := accepts rule direct (226540, 294912) (113266, 147456) (53759, 69984)=true
def atom7 (rule : Rule) : Prop := accepts rule target (226540, 294912) (1019393, 1327104) (322543, 419904)=true
def atom8 (rule : Rule) : Prop := accepts rule neighborM (226540, 294912) (26879, 34992) (17919, 23328)=true
def atom9 (rule : Rule) : Prop := accepts rule neighborH (226540, 294912) (80639, 104976) (53759, 69984)=true
def atom10 (rule : Rule) : Prop := accepts rule weak (5356,18432) (141,486) (1,0)=true
end Shallow

namespace M2
open private fund path1_0 from Collatz.Community.Ledger.TriplingClockEightDepthTwoFourth
def atom0 (rule : Rule) : Prop := accepts rule path1_0 (7876,18432) (207,486) (1,0)=true
def atom1 (rule : Rule) : Prop := accepts rule (fund "IDDDIIIIDDDIIDDIIIRH") (1020366532,3265173504) (80712587,258280326) (1,0)=true
end M2

namespace Z
open private fund join from Collatz.Community.Ledger.TriplingClockEightZeroThird
def atom0 (rule : Rule) : Prop := accepts rule (fund "DDDDIIDIRHOHHHOHH" "") (1099179,1119744) (57965,59049) (1,0)=true
def atom1 (rule : Rule) : Prop := accepts rule (join "IIDGOH" "ODDDDIDIDIIDDGOOHOHHOHHOHOD") (1099179,1119744) (521693,531441) (12881,13122)=true
end Z

namespace H
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
def atom0 (rule : Rule) : Prop := accepts rule (.interval (decode "OOHHHHOH") (decode "IDIDIIDDDIIDIDIDDIIRHHOHHH")) (1428513328,1451188224) (89282083,90699264) (762734045,774840978)=true
end H

/-- The original finite certificate trees and individual paths, interpreted using the proposed rule. -/
structure Certified (r : Rule) : Prop where
  MiddleOneOk0 : TriplingClockEightTransportMiddle.One.ok0Prop r
  MiddleThreeChecked : TriplingClockEightTransportMiddle.Three.checkedProp r
  HighChecked : TriplingClockEightTransportHigh.checkedProp r
  FifthShortChecked : TriplingClockEightTransportFifth.shortCheckedProp r
  ZeroChecked : TriplingClockEightTransportZero.checkedProp r
  ZeroDefault_checked : TriplingClockEightTransportZero.default_checkedProp r
  OneChecked : TriplingClockEightTransportOne.checkedProp r
  OneDefault_checked : TriplingClockEightTransportOne.default_checkedProp r
  checkDeep0 : Deep.atom0 r
  checkDeep1 : Deep.atom1 r
  checkDeep2 : Deep.atom2 r
  checkDeep3 : Deep.atom3 r
  checkDeep4 : Deep.atom4 r
  checkDeep5 : Deep.atom5 r
  checkDeep6 : Deep.atom6 r
  checkDeep7 : Deep.atom7 r
  checkDeep8 : Deep.atom8 r
  checkDeep9 : Deep.atom9 r
  checkShallow0 : Shallow.atom0 r
  checkShallow1 : Shallow.atom1 r
  checkShallow2 : Shallow.atom2 r
  checkShallow3 : Shallow.atom3 r
  checkShallow4 : Shallow.atom4 r
  checkShallow5 : Shallow.atom5 r
  checkShallow6 : Shallow.atom6 r
  checkShallow7 : Shallow.atom7 r
  checkShallow8 : Shallow.atom8 r
  checkShallow9 : Shallow.atom9 r
  checkShallow10 : Shallow.atom10 r
  checkM20 : M2.atom0 r
  checkM21 : M2.atom1 r
  checkZ0 : Z.atom0 r
  checkZ1 : Z.atom1 r
  checkH0 : H.atom0 r

/-- Resources available at the original parent. DirectPrice collects the only helper residue classes whose costs are used outside the finite route checker. -/
structure Wallet (base : ℕ → ℕ) where
  V : ℕ → ℕ
  rule : Rule
  cert : Certified rule
  price : Prices rule V
  floor : ∀ n, TriplingClockEightOnePriceBank.rank base n ≤ V n
  direct : ∀ n, (n%16=2 ∨ n%16=3 ∨ n%16=6 ∨ n%16=8 ∨ n%16=10) →
    V n = TriplingClockEightOnePriceBank.rank base n
  pay : ∀ {P : ℕ → Prop} {B n : ℕ}, (∀ x, P x ↔ P (shortcutStep x)) →
    TriplingAgreementBelowWith V P B → 0<n → 38*n<V B → (P n↔P 1)
end TriplingClockEightTransport
end CollatzConjecture
