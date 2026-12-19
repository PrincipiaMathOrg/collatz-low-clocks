import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53HalfStep13
open Row314RegisteredCarryCharts (FootEntry UsedEntry source buyer)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons
open Row314RegisteredCarryWallet
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

structure Wallet where
  d : Form
  fee : ℕ
  price : ∀ n, stock (val d n) ≤ fee*val d n

private def foot_b81_37_0 : FootEntry :=
  ⟨⟨544690,373248⟩, Row314FootRank.b81_37[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_37, .b81_37, .of81_37, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_384_5 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_384[5]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_384, .breplace729_384, List.getElem_mem (by decide +kernel)⟩⟩

private def w2333 : Wallet := ⟨(4629809325308318913513106,6120186961799060196950016),1073741824,fun n => (original_price foot_b81_37_0 unit_replace729_384_5 (6977311989577785784,9223372036854775808) (425861327488877,562949953421312) (by decide +kernel) n).le⟩

private def foot_b729_238_1 : FootEntry :=
  ⟨⟨4456882,3359232⟩, Row314FootRank.b729_238[1]'(by decide +kernel),
    ⟨Row314FootRank.b729_238, .b729_238, .of729_238, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_24_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_24[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_24, .btickets81_24, List.getElem_mem (by decide +kernel)⟩⟩

private def w4937 : Wallet := ⟨(25625807737404689245906,35860470479291368341504),1073741824,fun n => (original_price foot_b729_238_1 unit_tickets81_24_0 (1609130842885754,2251799813685248) (1145562875452846,1603087953297408) (by decide +kernel) n).le⟩

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_158_7 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_158[7]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_158, .breplace243_158, List.getElem_mem (by decide +kernel)⟩⟩

private def w7843 : Wallet := ⟨(2953683231319840246613650,18360560885397180590850048),1073741824,fun n => (original_price foot_b81_73_0 unit_replace243_158_7 (4451321420657070200,27670116110564327424) (11591982866294452,72057594037927936) (by decide +kernel) n).le⟩

theorem wallet17632 (k : ℕ) : stock (930890822100962182250812210 + 1392682544196052809261514752 * k) = (930890822100962182250812210 + 1392682544196052809261514752 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3082523154222177737 + 4611686018427387904 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_73,.of81_73,Row314FootRank.b81_73[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(3082523154222177737 + 4611686018427387904 * k)) % 663552 = 1263250 % 663552
    omega
  · change (930890822100962182250812210 + 1392682544196052809261514752 * k) = 338088754+301989888*(3082523154222177737 + 4611686018427387904 * k)
    omega


private def w17632 : Wallet := ⟨(930890822100962182250812210,1392682544196052809261514752),1,fun n => by simpa only [val,one_mul] using (wallet17632 n).le⟩

theorem wallet26297 (k : ℕ) : stock (677181554601092682966233650 + 696341272098026404630757376 * k) = (677181554601092682966233650 + 696341272098026404630757376 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_75954,.b124416_75954Path,Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (677181554601092682966233650 + 696341272098026404630757376 * k) % 4831838208 = 7781610034 % 4831838208
  omega


private def w26297 : Wallet := ⟨(677181554601092682966233650,696341272098026404630757376),1,fun n => by simpa only [val,one_mul] using (wallet26297 n).le⟩

structure Entry where
  nativeStart : ℕ
  nativeStride : ℕ
  wallet : Wallet
  index : Form
  sourceClock : ℕ
  donorClock : ℕ
  crossed : Bool

def entries : List Entry := [
  ⟨3020541,3359232,w2333,(920,1024),34,86,false⟩,
  ⟨2699052,3359232,w2333,(822,1024),34,86,false⟩,
  ⟨6427914,7558272,w4937,(217,256),32,75,true⟩,
  ⟨4538346,15116544,w4937,(153,512),33,76,true⟩,
  ⟨5601228,15116544,w4937,(189,512),33,76,true⟩,
  ⟨8494629,15116544,w4937,(287,512),33,76,true⟩,
  ⟨23434026,30233088,w4937,(793,1024),34,77,true⟩,
  ⟨22489242,30233088,w4937,(761,1024),34,77,true⟩,
  ⟨24496908,30233088,w4937,(829,1024),34,77,true⟩,
  ⟨27390309,30233088,w4937,(927,1024),34,77,true⟩,
  ⟨3134346,7558272,w7843,(106,256),32,84,false⟩,
  ⟨12759333,15116544,w7843,(432,512),33,85,false⟩,
  ⟨8803050,15116544,w7843,(298,512),33,85,false⟩,
  ⟨9865932,15116544,w7843,(334,512),33,85,false⟩,
  ⟨16538469,30233088,w7843,(560,1024),34,86,false⟩,
  ⟨11637402,30233088,w7843,(394,1024),34,86,false⟩,
  ⟨12582186,30233088,w7843,(426,1024),34,86,false⟩,
  ⟨13645068,30233088,w7843,(462,1024),34,86,false⟩,
  ⟨17380140,30233088,w17632,(588,1024),34,97,false⟩,
  ⟨905469,30233088,w17632,(30,1024),34,97,false⟩,
  ⟨5608842,7558272,w26297,(189,256),32,94,false⟩,
  ⟨12340428,15116544,w26297,(417,512),33,95,false⟩,
  ⟨11277546,15116544,w26297,(381,512),33,95,false⟩,
  ⟨117285,15116544,w26297,(3,512),33,95,false⟩,
  ⟨16119564,30233088,w26297,(545,1024),34,96,false⟩,
  ⟨14111898,30233088,w26297,(477,1024),34,96,false⟩,
  ⟨15056682,30233088,w26297,(509,1024),34,96,false⟩,
  ⟨19012965,30233088,w26297,(643,1024),34,96,false⟩]

def checked (e : Entry) : Bool :=
  valid (cut source (1+2*e.nativeStart) (2*e.nativeStride))
    (cut e.wallet.d e.index.1 e.index.2) e.sourceClock e.donorClock e.wallet.fee e.crossed

theorem count : entries.length = 28 := by decide +kernel
theorem verified : entries.all checked = true := by decide +kernel

def issued (e : Entry) (k : ℕ) := e.nativeStart+e.nativeStride*k

theorem purchased (e : Entry) (mem : e ∈ entries) (k : ℕ) :
    Bought (val source (1+2*issued e k)) := by
  have v := List.all_eq_true.mp verified e mem
  unfold checked at v
  have addr : 1+2*issued e k = (1+2*e.nativeStart)+(2*e.nativeStride)*k := by unfold issued; ring
  rw [addr,← val_cut]
  apply grant _ v k
  intro j
  rw [val_cut]
  exact e.wallet.price _

def row13 : Guard := ⟨(13,1,2),31307,32768,741705157⟩
private theorem registered : row13 ∈ guards := .head _

theorem original (e : Entry) (mem : e ∈ entries) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer row13 (issued e k))) :
    ThreeLowPairRank.Q P (signedBuyer row13 (issued e k)) := by
  rw [same_buyer row13 registered] at below ⊢
  change Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1+2*issued e k)) at below
  change ThreeLowPairRank.Q P (buyer (1+2*issued e k))
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(1+2*issued e k)) _ inv below
  intro h v parent parameter
  have eqn : v=1+2*issued e k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness parent
    (Row314RunOneSourceOriginalClient.selected_stock _) (purchased e mem k)
#print axioms count
#print axioms verified
#print axioms purchased
#print axioms original
end CollatzConjecture.Row314Raw53HalfStep13
