import Collatz.Community.Ledger.NativeSecondForms
import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

/-! Arithmetic tests and support constructors for the physical helpers of
the depth-17 H1 graph. The buyer and both price limbs stay fixed for every edge. -/
namespace CollatzConjecture.NativeSecondStock
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def buyer (z : ℕ) := 53478636174482770+184884258895036416*z
def Ready (a s : ℕ) : Prop :=
  ∀ z, let c := a+s*z
       Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*buyer z

def ordinary (a s : ℕ) : Prop :=
  a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧
  a<2^30*53478636174482770 ∧ s≤2^30*184884258895036416
instance (a s : ℕ) : Decidable (ordinary a s) := by unfold ordinary;infer_instance

theorem admitFloor {a s : ℕ} (ok : ordinary a s)
    (f : ∀ z, Floor LowDonors (a+s*z)) : Ready a s := by
  obtain ⟨five,step,nr,l,r⟩:=ok
  intro z
  have mul : (s*z)%9437184=0 := by rw [Nat.mul_mod,step];simp
  have lt : a+s*z<2^30*buyer z := by
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  exact ⟨f z,by omega,by unfold Row314OwnThreeFourFive.Raised;omega,lt⟩

theorem interior {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (ok : ordinary a s)
    (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem companion {gs : List Gate} (book : CompanionBook gs)
    (i : ℕ) (hi : i<gs.length) (a s : ℕ)
    (eq : a%gs[i].form.slope=gs[i].form.constant%gs[i].form.slope ∧ s%gs[i].form.slope=0)
    (z : ℕ) : Foot (a+s*z) := by
  refine ⟨gs,book,gs[i],List.getElem_mem _,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem called {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (book : CompanionBook ts) (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=gs[i].form.constant+gs[i].form.slope*u ∧ s=gs[i].form.slope*p ∧
      (f.constant+f.slope*u)%ts[j].form.slope=ts[j].form.constant%ts[j].form.slope ∧
      (f.slope*p)%ts[j].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inl ⟨f,gs,pair,gs[i],List.getElem_mem _,u+p*z,?_,?_⟩)
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact companion book j hj _ _ eq.2.2 z
  · rw [eq.1,eq.2.1];unfold value;ring

theorem from127 {ts : List Gate} (book : CompanionBook ts)
    (i : ℕ) (hi : i<ts.length) (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=36658+82944*u ∧ s=82944*p ∧
      (65170+147456*u)%ts[i].form.slope=ts[i].form.constant%ts[i].form.slope ∧
      (147456*p)%ts[i].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inr (.inl ⟨u+p*z,?_,?_⟩)
  · change a+s*z=82+288*(127+288*(u+p*z))
    rw [eq.1,eq.2.1];ring
  · change Foot (82+288*(226+512*(u+p*z)))
    rw [show 82+288*(226+512*(u+p*z))=65170+147456*u+147456*p*z by ring]
    exact companion book i hi _ _ eq.2.2 z

#print axioms interior
#print axioms called
#print axioms from127
end CollatzConjecture.NativeSecondStock

namespace CollatzConjecture.NativeSecondStockBook
open NativeSecondStock (Ready admitFloor interior called from127)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a0 : Ready 159686351958826763981362 552061438912436417593344 := interior .b41472_23140Path 0 (by decide +kernel) 159686351958826763981362 552061438912436417593344 (by decide +kernel) (by decide +kernel)
private theorem a1 : Ready 141943423963401568050994 490721279033276815638528 := interior .b41472_15538Path 0 (by decide +kernel) 141943423963401568050994 490721279033276815638528 (by decide +kernel) (by decide +kernel)
private theorem a2 : Ready 425830271890204693068850 1472163837099830446915584 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 45122599272219836 155996093442686976 425830271890204693068850 1472163837099830446915584 (by decide +kernel) (by decide +kernel)
private theorem a3 : Ready 3832472447011842234815026 13249474533898474022240256 := interior .b41472_12772Path 0 (by decide +kernel) 3832472447011842234815026 13249474533898474022240256 (by decide +kernel) (by decide +kernel)
private theorem a4 : Ready 10219926525364912710783538 35331932090395930725974016 := interior .b41472_23140Path 0 (by decide +kernel) 10219926525364912710783538 35331932090395930725974016 (by decide +kernel) (by decide +kernel)
private theorem a5 : Ready 20439853050729825248813362 70663864180791861451948032 := interior .b4608_1202Path 2 (by decide +kernel) 20439853050729825248813362 70663864180791861451948032 (by decide +kernel) (by decide +kernel)
private theorem a6 : Ready 13626568700486550148842802 47109242787194574301298688 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 2887846353422069580 9983749980331966464 13626568700486550148842802 47109242787194574301298688 (by decide +kernel) (by decide +kernel)
private theorem a7 : Ready 27253137400973100244046386 94218485574389148602597376 := interior .b41472_23140Path 0 (by decide +kernel) 27253137400973100244046386 94218485574389148602597376 (by decide +kernel) (by decide +kernel)
private theorem a8 : Ready 672916972863533376210994 2326382359861460459323392 := interior .b41472_22194Path 0 (by decide +kernel) 672916972863533376210994 2326382359861460459323392 (by decide +kernel) (by decide +kernel)
private theorem a9 : Ready 2018750918590600015811122 6979147079584381377970176 := interior .b41472_23140Path 0 (by decide +kernel) 2018750918590600015811122 6979147079584381377970176 (by decide +kernel) (by decide +kernel)
private theorem a10 : Ready 54506274801946200720052786 188436971148778297205194752 := interior .b41472_12772Path 0 (by decide +kernel) 54506274801946200720052786 188436971148778297205194752 (by decide +kernel) (by decide +kernel)
private theorem a11 : Ready 1846137099762779915314 6382393305518410039296 := interior .b13824_11442Path 12 (by decide +kernel) 1846137099762779915314 6382393305518410039296 (by decide +kernel) (by decide +kernel)
private theorem a12 : Ready 1345833945727066698927922 4652764719722920918646784 := interior .b41472_37042Path 0 (by decide +kernel) 1345833945727066698927922 4652764719722920918646784 (by decide +kernel) (by decide +kernel)
private theorem a13 : Ready 4037501837181200044017970 13958294159168762755940352 := interior .b41472_10468Path 0 (by decide +kernel) 4037501837181200044017970 13958294159168762755940352 (by decide +kernel) (by decide +kernel)
private theorem a14 : Ready 4037501837181200053176370 13958294159168762755940352 := interior .b41472_22194Path 0 (by decide +kernel) 4037501837181200053176370 13958294159168762755940352 (by decide +kernel) (by decide +kernel)
private theorem a15 : Ready 897222630484711365502258 3101843146481947279097856 := interior .b41472_28338Path 0 (by decide +kernel) 897222630484711365502258 3101843146481947279097856 (by decide +kernel) (by decide +kernel)
private theorem a16 : Ready 8075003674362400155144754 27916588318337525511880704 := interior .b41472_12772Path 0 (by decide +kernel) 8075003674362400155144754 27916588318337525511880704 (by decide +kernel) (by decide +kernel)
private theorem a17 : Ready 5383335782908266482370610 18611058878891683674587136 := interior .b41472_22194Path 0 (by decide +kernel) 5383335782908266482370610 18611058878891683674587136 (by decide +kernel) (by decide +kernel)
private theorem a18 : Ready 16150007348724800282577202 55833176636675051023761408 := interior .b124416_6322Path 19 (by decide +kernel) 16150007348724800282577202 55833176636675051023761408 (by decide +kernel) (by decide +kernel)
private theorem a19 : Ready 1196296840646281074216754 4135790861975929705463808 := called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 10563681219650913 36520347436056576 1196296840646281074216754 4135790861975929705463808 (by decide +kernel) (by decide +kernel)
private theorem a20 : Ready 1196296840646281502968114 4135790861975929705463808 := interior .b124416_23730Path 0 (by decide +kernel) 1196296840646281502968114 4135790861975929705463808 (by decide +kernel) (by decide +kernel)
private theorem a21 : Ready 10766671565816532847988530 37222117757783367349174272 := called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 95073130976858252 328683126924509184 10766671565816532847988530 37222117757783367349174272 (by decide +kernel) (by decide +kernel)
private theorem a22 : Ready 797531227097520950514226 2757193907983953136975872 := interior .b41472_12772Path 0 (by decide +kernel) 797531227097520950514226 2757193907983953136975872 (by decide +kernel) (by decide +kernel)
private theorem a23 : Ready 797531227097520991200562 2757193907983953136975872 := interior .b41472_28338Path 0 (by decide +kernel) 797531227097520991200562 2757193907983953136975872 (by decide +kernel) (by decide +kernel)
private theorem a24 : Ready 7177781043877689036803890 24814745171855578232782848 := called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 63382087317905505 219122084616339456 7177781043877689036803890 24814745171855578232782848 (by decide +kernel) (by decide +kernel)
private theorem a25 : Ready 43066686263266133949777202 148888471031133469396697088 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 9127020573778392780 31553580184752881664 43066686263266133949777202 148888471031133469396697088 (by decide +kernel) (by decide +kernel)
private theorem a26 : Ready 39384258128272641099826 136157723851059414171648 := interior .b41472_22194Path 0 (by decide +kernel) 39384258128272641099826 136157723851059414171648 (by decide +kernel) (by decide +kernel)
private theorem a27 : Ready 3190124908390083934643506 11028775631935812547903488 := interior .b41472_28338Path 0 (by decide +kernel) 3190124908390083934643506 11028775631935812547903488 (by decide +kernel) (by decide +kernel)
private theorem a28 : Ready 236305548769635852915250 816946343106356485029888 := interior .b41472_33508Path 0 (by decide +kernel) 236305548769635852915250 816946343106356485029888 (by decide +kernel) (by decide +kernel)
private theorem a29 : Ready 6380249816780167939236658 22057551263871625095806976 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 1352151196115317436 4674604471815241728 6380249816780167939236658 22057551263871625095806976 (by decide +kernel) (by decide +kernel)
private theorem a30 : Ready 1417833292617815110018354 4901678058638138910179328 := interior .b41472_28338Path 0 (by decide +kernel) 1417833292617815110018354 4901678058638138910179328 (by decide +kernel) (by decide +kernel)
private theorem a31 : Ready 4253499877853445067936306 14705034175914416730537984 := interior .b41472_12772Path 0 (by decide +kernel) 4253499877853445067936306 14705034175914416730537984 (by decide +kernel) (by decide +kernel)
private theorem a32 : Ready 4253499877853445327458866 14705034175914416730537984 := interior .b41472_21682Path 10 (by decide +kernel) 4253499877853445327458866 14705034175914416730537984 (by decide +kernel) (by decide +kernel)
private theorem a33 : Ready 2835666585235630268337970 9803356117276277820358656 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 150239021790590829 519400496868360192 2835666585235630268337970 9803356117276277820358656 (by decide +kernel) (by decide +kernel)
private theorem a34 : Ready 8506999755706889970351154 29410068351828833461075968 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 901434130743544892 3116402981210161152 8506999755706889970351154 29410068351828833461075968 (by decide +kernel) (by decide +kernel)
private theorem a35 : Ready 1890444390157086635102770 6535570744850851880239104 := interior .b41472_12772Path 0 (by decide +kernel) 1890444390157086635102770 6535570744850851880239104 (by decide +kernel) (by decide +kernel)
private theorem a36 : Ready 1890444390157086841601074 6535570744850851880239104 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 200318695720787772 692533995824480256 1890444390157086841601074 6535570744850851880239104 (by decide +kernel) (by decide +kernel)
private theorem a37 : Ready 5671333170471260575726642 19606712234552555640717312 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 600956087162363324 2077601987473440768 5671333170471260575726642 19606712234552555640717312 (by decide +kernel) (by decide +kernel)
private theorem a38 : Ready 5671333170471260973208114 19606712234552555640717312 := interior .b41472_33508Path 0 (by decide +kernel) 5671333170471260973208114 19606712234552555640717312 (by decide +kernel) (by decide +kernel)
private theorem a39 : Ready 17013999511413781269615154 58820136703657666922151936 := interior .b41472_2404Path 0 (by decide +kernel) 17013999511413781269615154 58820136703657666922151936 (by decide +kernel) (by decide +kernel)
private theorem a40 : Ready 1260296260104724539213106 4357047163233901253492736 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 267091594294383692 923378661099307008 1260296260104724539213106 4357047163233901253492736 (by decide +kernel) (by decide +kernel)
private theorem a41 : Ready 1260296260104724547408434 4357047163233901253492736 := interior .b41472_12772Path 0 (by decide +kernel) 1260296260104724547408434 4357047163233901253492736 (by decide +kernel) (by decide +kernel)
private theorem a42 : Ready 3780888780314174106145330 13071141489701703760478208 := interior .b41472_12772Path 0 (by decide +kernel) 3780888780314174106145330 13071141489701703760478208 (by decide +kernel) (by decide +kernel)
private theorem a43 : Ready 34027999022827562400631090 117640273407315333844303872 := interior .b41472_18610Path 0 (by decide +kernel) 34027999022827562400631090 117640273407315333844303872 (by decide +kernel) (by decide +kernel)
private theorem a44 : Ready 34027999022827562740369714 117640273407315333844303872 := interior .b41472_18610Path 0 (by decide +kernel) 34027999022827562740369714 117640273407315333844303872 (by decide +kernel) (by decide +kernel)
private theorem a45 : Ready 34027999022827563164764210 117640273407315333844303872 := interior .b41472_22194Path 0 (by decide +kernel) 34027999022827563164764210 117640273407315333844303872 (by decide +kernel) (by decide +kernel)
private theorem a46 : Ready 280065835578827698115122 968232702940866945220608 := interior .b41472_12772Path 0 (by decide +kernel) 280065835578827698115122 968232702940866945220608 (by decide +kernel) (by decide +kernel)
private theorem a47 : Ready 2520592520209449248913202 8714094326467802506985472 := interior .b124416_60594Path 0 (by decide +kernel) 2520592520209449248913202 8714094326467802506985472 (by decide +kernel) (by decide +kernel)
theorem stock0 {f : Form} (mem : f∈NativeSecondForms.sheet0) : Ready f.a f.s := by
  simp only [NativeSecondForms.sheet0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  · exact a37
  · exact a38
  · exact a39
  · exact a40
  · exact a41
  · exact a42
  · exact a43
  · exact a44
  · exact a45
  · exact a46
  · exact a47
#print axioms stock0
end CollatzConjecture.NativeSecondStockBook

namespace CollatzConjecture.NativeSecondStockBook
open NativeSecondStock (Ready admitFloor interior called from127)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a48 : Ready 7561777560628347840270898 26142282979403407520956416 := interior .b41472_12772Path 0 (by decide +kernel) 7561777560628347840270898 26142282979403407520956416 (by decide +kernel) (by decide +kernel)
private theorem a49 : Ready 22685332681885041609499954 78426848938210222562869248 := interior .b41472_28338Path 0 (by decide +kernel) 22685332681885041609499954 78426848938210222562869248 (by decide +kernel) (by decide +kernel)
private theorem a50 : Ready 22685332681885041730330930 78426848938210222562869248 := interior .b4608_1202Path 2 (by decide +kernel) 22685332681885041730330930 78426848938210222562869248 (by decide +kernel) (by decide +kernel)
private theorem a51 : Ready 186710557052551813007410 645488468627244630147072 := interior .b41472_22194Path 0 (by decide +kernel) 186710557052551813007410 645488468627244630147072 (by decide +kernel) (by decide +kernel)
private theorem a52 : Ready 5041185040418898329418034 17428188652935605013970944 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 133545797147191850 461689330549653504 5041185040418898329418034 17428188652935605013970944 (by decide +kernel) (by decide +kernel)
private theorem a53 : Ready 15123555121256692892602930 52284565958806815041912832 := interior .b41472_12772Path 0 (by decide +kernel) 15123555121256692892602930 52284565958806815041912832 (by decide +kernel) (by decide +kernel)
private theorem a54 : Ready 15123555121256694484977970 52284565958806815041912832 := interior .b41472_10468Path 0 (by decide +kernel) 15123555121256694484977970 52284565958806815041912832 (by decide +kernel) (by decide +kernel)
private theorem a55 : Ready 373421114105103572520754 1290976937254489260294144 := interior .b41472_37042Path 0 (by decide +kernel) 373421114105103572520754 1290976937254489260294144 (by decide +kernel) (by decide +kernel)
private theorem a56 : Ready 373421114105103596943154 1290976937254489260294144 := interior .b124416_60594Path 0 (by decide +kernel) 373421114105103596943154 1290976937254489260294144 (by decide +kernel) (by decide +kernel)
private theorem a57 : Ready 3360790026945932108746546 11618792435290403342647296 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 178061062862922461 615585774066204672 3360790026945932108746546 11618792435290403342647296 (by decide +kernel) (by decide +kernel)
private theorem a58 : Ready 30247110242513389047587122 104569131917613630083825664 := interior .b41472_9394Path 4 (by decide +kernel) 30247110242513389047587122 104569131917613630083825664 (by decide +kernel) (by decide +kernel)
private theorem a59 : Ready 30247110242513389538758450 104569131917613630083825664 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 1602549565766302189 5540271966595842048 30247110242513389538758450 104569131917613630083825664 (by decide +kernel) (by decide +kernel)
private theorem a60 : Ready 248947409403402377722930 860651291502992840196096 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 26379416720432956 91197892454252544 248947409403402377722930 860651291502992840196096 (by decide +kernel) (by decide +kernel)
private theorem a61 : Ready 746842228210207133212978 2581953874508978520588288 := interior .b124416_106674Path 4 (by decide +kernel) 746842228210207133212978 2581953874508978520588288 (by decide +kernel) (by decide +kernel)
private theorem a62 : Ready 2240526684630621396701746 7745861623526935561764864 := interior .b41472_12772Path 0 (by decide +kernel) 2240526684630621396701746 7745861623526935561764864 (by decide +kernel) (by decide +kernel)
private theorem a63 : Ready 6721580053891864352035378 23237584870580806685294592 := interior .b41472_2404Path 0 (by decide +kernel) 6721580053891864352035378 23237584870580806685294592 (by decide +kernel) (by decide +kernel)
private theorem a64 : Ready 20164740161675592705640498 69712754611742420055883776 := interior .b41472_22194Path 0 (by decide +kernel) 20164740161675592705640498 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
private theorem a65 : Ready 20164740161675593056592690 69712754611742420055883776 := from127 .of243_104 12 (by decide +kernel) 243112704495510140053 840479776858391445504 20164740161675593056592690 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
private theorem a66 : Ready 20164740161675593161486898 69712754611742420055883776 := interior .b13824_12978Path 1 (by decide +kernel) 20164740161675593161486898 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
private theorem a67 : Ready 20164740161675593218036274 69712754611742420055883776 := interior .b41472_12772Path 0 (by decide +kernel) 20164740161675593218036274 69712754611742420055883776 (by decide +kernel) (by decide +kernel)
private theorem a68 : Ready 1493684456420414269573426 5163907749017957041176576 := interior .b41472_31204Path 0 (by decide +kernel) 1493684456420414269573426 5163907749017957041176576 (by decide +kernel) (by decide +kernel)
private theorem a69 : Ready 1493684456420414761696306 5163907749017957041176576 := called .of729_220 .of243_212 0 29 (by decide +kernel) (by decide +kernel) 158276500322597795 547187354725515264 1493684456420414761696306 5163907749017957041176576 (by decide +kernel) (by decide +kernel)
private theorem a70 : Ready 4481053369261242922252594 15491723247053871123529728 := called .of729_90 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 118707375241948310 410390516044136448 4481053369261242922252594 15491723247053871123529728 (by decide +kernel) (by decide +kernel)
private theorem a71 : Ready 13443160107783727562526514 46475169741161613370589184 := called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 118707375241948300 410390516044136448 13443160107783727562526514 46475169741161613370589184 (by decide +kernel) (by decide +kernel)
private theorem a72 : Ready 40329480323351184554103346 139425509223484840111767552 := interior .b41472_2404Path 0 (by decide +kernel) 40329480323351184554103346 139425509223484840111767552 (by decide +kernel) (by decide +kernel)
private theorem a73 : Ready 40329480323351185055797042 139425509223484840111767552 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 2136732754355069533 7387029288794456064 40329480323351185055797042 139425509223484840111767552 (by decide +kernel) (by decide +kernel)
private theorem a74 : Ready 40329480323351185451877682 139425509223484840111767552 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 8546931017420278220 29548117155177824256 40329480323351185451877682 139425509223484840111767552 (by decide +kernel) (by decide +kernel)
private theorem a75 : Ready 110643293068178801697586 382511685112441262309376 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 23448370418162620 81064793292668928 110643293068178801697586 382511685112441262309376 (by decide +kernel) (by decide +kernel)
private theorem a76 : Ready 110643293068178874139954 382511685112441262309376 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 23448370418162636 81064793292668928 110643293068178874139954 382511685112441262309376 (by decide +kernel) (by decide +kernel)
private theorem a77 : Ready 331929879204536476125490 1147535055337323786928128 := interior .b41472_18610Path 0 (by decide +kernel) 331929879204536476125490 1147535055337323786928128 (by decide +kernel) (by decide +kernel)
private theorem a78 : Ready 331929879204536506946098 1147535055337323786928128 := interior .b41472_12772Path 0 (by decide +kernel) 331929879204536506946098 1147535055337323786928128 (by decide +kernel) (by decide +kernel)
private theorem a79 : Ready 2987368912840828455668530 10327815498035914082353152 := interior .b41472_28338Path 4 (by decide +kernel) 2987368912840828455668530 10327815498035914082353152 (by decide +kernel) (by decide +kernel)
private theorem a80 : Ready 2987368912840828503969586 10327815498035914082353152 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 158276500322597741 547187354725515264 2987368912840828503969586 10327815498035914082353152 (by decide +kernel) (by decide +kernel)
private theorem a81 : Ready 2987368912840829210235442 10327815498035914082353152 := interior .b41472_12772Path 0 (by decide +kernel) 2987368912840829210235442 10327815498035914082353152 (by decide +kernel) (by decide +kernel)
private theorem a82 : Ready 8962106738522485678707250 30983446494107742247059456 := interior .b41472_12772Path 0 (by decide +kernel) 8962106738522485678707250 30983446494107742247059456 (by decide +kernel) (by decide +kernel)
private theorem a83 : Ready 26886320215567456339966258 92950339482323226741178368 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 712244251451689834 2462343096264818688 26886320215567456339966258 92950339482323226741178368 (by decide +kernel) (by decide +kernel)
private theorem a84 : Ready 26886320215567456896062002 92950339482323226741178368 := interior .b41472_33508Path 0 (by decide +kernel) 26886320215567456896062002 92950339482323226741178368 (by decide +kernel) (by decide +kernel)
private theorem a85 : Ready 26886320215567456978487602 92950339482323226741178368 := interior .b41472_18610Path 0 (by decide +kernel) 26886320215567456978487602 92950339482323226741178368 (by decide +kernel) (by decide +kernel)
private theorem a86 : Ready 26886320215567457022148402 92950339482323226741178368 := from127 .of729_105 5 (by decide +kernel) 324150272660680182076 1120639702477855260672 26886320215567457022148402 92950339482323226741178368 (by decide +kernel) (by decide +kernel)
private theorem a87 : Ready 26886320215567457129482546 92950339482323226741178368 := interior .b41472_100Path 0 (by decide +kernel) 26886320215567457129482546 92950339482323226741178368 (by decide +kernel) (by decide +kernel)
private theorem a88 : Ready 1991579275227219026125618 6885210332023942721568768 := by
  apply admitFloor (by decide +kernel)
  intro z
  refine .inl (.inr (.inr (.inl ?_)))
  exact (show 1991579275227219026125618+6885210332023942721568768*z=14296163122+9663676416*(206089193128381+712483534798848*z) by ring).symm ▸ Row314DirectSupport.Donors.gate5 (206089193128381+712483534798848*z)
private theorem a89 : Ready 17924213477044970985394738 61966892988215484494118912 := interior .b41472_12772Path 0 (by decide +kernel) 17924213477044970985394738 61966892988215484494118912 (by decide +kernel) (by decide +kernel)
private theorem a90 : Ready 17924213477044971191893042 61966892988215484494118912 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1899318003871172924 6566248256706183168 17924213477044971191893042 61966892988215484494118912 (by decide +kernel) (by decide +kernel)
private theorem a91 : Ready 17924213477044971253453618 61966892988215484494118912 := called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 59353687620974153 205195258022068224 17924213477044971253453618 61966892988215484494118912 (by decide +kernel) (by decide +kernel)
private theorem a92 : Ready 17924213477044971369810226 61966892988215484494118912 := interior .b41472_10468Path 0 (by decide +kernel) 17924213477044971369810226 61966892988215484494118912 (by decide +kernel) (by decide +kernel)
private theorem a93 : Ready 17924213477044972393058098 61966892988215484494118912 := interior .b41472_37042Path 0 (by decide +kernel) 17924213477044972393058098 61966892988215484494118912 (by decide +kernel) (by decide +kernel)
private theorem a94 : Ready 53772640431134913423574066 185900678964646453482356736 := interior .b13824_11442Path 12 (by decide +kernel) 53772640431134913423574066 185900678964646453482356736 (by decide +kernel) (by decide +kernel)
private theorem a95 : Ready 53772640431134913619808050 185900678964646453482356736 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 2848977005806759389 9849372385059274752 53772640431134913619808050 185900678964646453482356736 (by decide +kernel) (by decide +kernel)
theorem stock1 {f : Form} (mem : f∈NativeSecondForms.sheet1) : Ready f.a f.s := by
  simp only [NativeSecondForms.sheet1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a48
  · exact a49
  · exact a50
  · exact a51
  · exact a52
  · exact a53
  · exact a54
  · exact a55
  · exact a56
  · exact a57
  · exact a58
  · exact a59
  · exact a60
  · exact a61
  · exact a62
  · exact a63
  · exact a64
  · exact a65
  · exact a66
  · exact a67
  · exact a68
  · exact a69
  · exact a70
  · exact a71
  · exact a72
  · exact a73
  · exact a74
  · exact a75
  · exact a76
  · exact a77
  · exact a78
  · exact a79
  · exact a80
  · exact a81
  · exact a82
  · exact a83
  · exact a84
  · exact a85
  · exact a86
  · exact a87
  · exact a88
  · exact a89
  · exact a90
  · exact a91
  · exact a92
  · exact a93
  · exact a94
  · exact a95
#print axioms stock1
end CollatzConjecture.NativeSecondStockBook

namespace CollatzConjecture.NativeSecondStockBook
open NativeSecondStock (Ready admitFloor interior called from127)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a96 : Ready 53772640431134913722094130 185900678964646453482356736 := interior .b41472_23140Path 0 (by decide +kernel) 53772640431134913722094130 185900678964646453482356736 (by decide +kernel) (by decide +kernel)
private theorem a97 : Ready 1327719516818146160370994 4590140221349295147712512 := interior .b41472_28338Path 0 (by decide +kernel) 1327719516818146160370994 4590140221349295147712512 (by decide +kernel) (by decide +kernel)
private theorem a98 : Ready 3983158550454437814718258 13770420664047885443137536 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 211035333763463645 729583139634020352 3983158550454437814718258 13770420664047885443137536 (by decide +kernel) (by decide +kernel)
private theorem a99 : Ready 3983158550454440589250354 13770420664047885443137536 := by
  apply admitFloor (by decide +kernel)
  intro z
  refine .inl (.inr (.inr (.inl ?_)))
  exact (show 3983158550454440589250354+13770420664047885443137536*z=31129325362+19327352832*(206089193128381+712483534798848*z) by ring).symm ▸ Row314DirectSupport.Donors.gate0 (206089193128381+712483534798848*z)
private theorem a100 : Ready 11949475651363313786783026 41311261992143656329412608 := called .of729_76 .of243_212 0 29 (by decide +kernel) (by decide +kernel) 2532424005161563827 8754997675608244224 11949475651363313786783026 41311261992143656329412608 (by decide +kernel) (by decide +kernel)
private theorem a101 : Ready 11949475651363314214933042 41311261992143656329412608 := interior .b41472_2404Path 0 (by decide +kernel) 11949475651363314214933042 41311261992143656329412608 (by decide +kernel) (by decide +kernel)
private theorem a102 : Ready 11949475651363314508727602 41311261992143656329412608 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 2532424005161563980 8754997675608244224 11949475651363314508727602 41311261992143656329412608 (by decide +kernel) (by decide +kernel)
private theorem a103 : Ready 35848426954089942294333490 123933785976430968988237824 := interior .b41472_22194Path 0 (by decide +kernel) 35848426954089942294333490 123933785976430968988237824 (by decide +kernel) (by decide +kernel)
private theorem a104 : Ready 35848426954089942847415602 123933785976430968988237824 := interior .b41472_28338Path 0 (by decide +kernel) 35848426954089942847415602 123933785976430968988237824 (by decide +kernel) (by decide +kernel)
private theorem a105 : Ready 35848426954089944468081458 123933785976430968988237824 := interior .b41472_28338Path 4 (by decide +kernel) 35848426954089944468081458 123933785976430968988237824 (by decide +kernel) (by decide +kernel)
private theorem a106 : Ready 295048781515144164411442 1020031160299843366158336 := interior .b41472_22194Path 0 (by decide +kernel) 295048781515144164411442 1020031160299843366158336 (by decide +kernel) (by decide +kernel)
private theorem a107 : Ready 2655439033636291909667122 9180280442698590295425024 := interior .b124416_103090Path 20 (by decide +kernel) 2655439033636291909667122 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
private theorem a108 : Ready 2655439033636292029182514 9180280442698590295425024 := interior .b124416_75954Path 1 (by decide +kernel) 2655439033636292029182514 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
private theorem a109 : Ready 2655439033636292073847858 9180280442698590295425024 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 281380445017951548 972777519512027136 2655439033636292073847858 9180280442698590295425024 (by decide +kernel) (by decide +kernel)
private theorem a110 : Ready 7966317100908876065968690 27540841328095770886275072 := interior .b41472_12772Path 0 (by decide +kernel) 7966317100908876065968690 27540841328095770886275072 (by decide +kernel) (by decide +kernel)
private theorem a111 : Ready 23898951302726628303286834 82622523984287312658825216 := interior .b4608_2738Path 1 (by decide +kernel) 23898951302726628303286834 82622523984287312658825216 (by decide +kernel) (by decide +kernel)
private theorem a112 : Ready 23898951302726628332609842 82622523984287312658825216 := interior .b4608_1202Path 2 (by decide +kernel) 23898951302726628332609842 82622523984287312658825216 (by decide +kernel) (by decide +kernel)
private theorem a113 : Ready 590097563030287002424114 2040062320599686732316672 := called .of729_656 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 20842995927255665 72057594037927936 590097563030287002424114 2040062320599686732316672 (by decide +kernel) (by decide +kernel)
private theorem a114 : Ready 590097563030287089017650 2040062320599686732316672 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 125057975563534012 432345564227567616 590097563030287089017650 2040062320599686732316672 (by decide +kernel) (by decide +kernel)
private theorem a115 : Ready 590097563030287210341682 2040062320599686732316672 := interior .b41472_28338Path 0 (by decide +kernel) 590097563030287210341682 2040062320599686732316672 (by decide +kernel) (by decide +kernel)
private theorem a116 : Ready 1770292689090861360710962 6120186961799060196950016 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 375173926690602060 1297036692682702848 1770292689090861360710962 6120186961799060196950016 (by decide +kernel) (by decide +kernel)
private theorem a117 : Ready 1770292689090861368906290 6120186961799060196950016 := interior .b41472_12772Path 0 (by decide +kernel) 1770292689090861368906290 6120186961799060196950016 (by decide +kernel) (by decide +kernel)
private theorem a118 : Ready 5310878067272583799427890 18360560885397180590850048 := called .of729_413 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 187586963345301020 648518346341351424 5310878067272583799427890 18360560885397180590850048 (by decide +kernel) (by decide +kernel)
private theorem a119 : Ready 5310878067272584058243122 18360560885397180590850048 := interior .b41472_22194Path 0 (by decide +kernel) 5310878067272584058243122 18360560885397180590850048 (by decide +kernel) (by decide +kernel)
private theorem a120 : Ready 5310878067272584351074610 18360560885397180590850048 := interior .b41472_10468Path 0 (by decide +kernel) 5310878067272584351074610 18360560885397180590850048 (by decide +kernel) (by decide +kernel)
private theorem a121 : Ready 15932634201817752213310258 55081682656191541772550144 := interior .b41472_28338Path 4 (by decide +kernel) 15932634201817752213310258 55081682656191541772550144 (by decide +kernel) (by decide +kernel)
private theorem a122 : Ready 15932634201817752237737266 55081682656191541772550144 := called .of729_76 .of243_212 0 29 (by decide +kernel) (by decide +kernel) 3376565340215418547 11673330234144325632 15932634201817752237737266 55081682656191541772550144 (by decide +kernel) (by decide +kernel)
private theorem a123 : Ready 15932634201817752283259698 55081682656191541772550144 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 3376565340215418556 11673330234144325632 15932634201817752283259698 55081682656191541772550144 (by decide +kernel) (by decide +kernel)
private theorem a124 : Ready 15932634201817757799715378 55081682656191541772550144 := interior .b41472_12772Path 0 (by decide +kernel) 15932634201817757799715378 55081682656191541772550144 (by decide +kernel) (by decide +kernel)
private theorem a125 : Ready 47797902605453256439236658 165245047968574625317650432 := interior .b41472_22194Path 0 (by decide +kernel) 47797902605453256439236658 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a126 : Ready 47797902605453256951632434 165245047968574625317650432 := interior .b41472_12772Path 0 (by decide +kernel) 47797902605453256951632434 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a127 : Ready 47797902605453257453326130 165245047968574625317650432 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 2532424005161563949 8754997675608244224 47797902605453257453326130 165245047968574625317650432 (by decide +kernel) (by decide +kernel)
private theorem a128 : Ready 3540585378181722750208306 12240373923598120393900032 := interior .b41472_10468Path 0 (by decide +kernel) 3540585378181722750208306 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
private theorem a129 : Ready 3540585378181722829456690 12240373923598120393900032 := called .of729_76 .of2187_20 0 12 (by decide +kernel) (by decide +kernel) 750347853381204144 2594073385365405696 3540585378181722829456690 12240373923598120393900032 (by decide +kernel) (by decide +kernel)
private theorem a130 : Ready 10621756134545168205964594 36721121770794361181700096 := interior .b41472_28338Path 0 (by decide +kernel) 10621756134545168205964594 36721121770794361181700096 (by decide +kernel) (by decide +kernel)
private theorem a131 : Ready 10621756134545168931090994 36721121770794361181700096 := interior .b124416_75954Path 1 (by decide +kernel) 10621756134545168931090994 36721121770794361181700096 (by decide +kernel) (by decide +kernel)
private theorem a132 : Ready 31865268403635504145369138 110163365312383083545100288 := interior .b41472_22194Path 0 (by decide +kernel) 31865268403635504145369138 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a133 : Ready 31865268403635504269766706 110163365312383083545100288 := interior .b13824_4274Path 8 (by decide +kernel) 31865268403635504269766706 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a134 : Ready 31865268403635504347579698 110163365312383083545100288 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 6753130680430837068 23346660468288651264 31865268403635504347579698 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a135 : Ready 31865268403635504959754802 110163365312383083545100288 := interior .b41472_33508Path 0 (by decide +kernel) 31865268403635504959754802 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a136 : Ready 31865268403635505353328690 110163365312383083545100288 := interior .b41472_22194Path 0 (by decide +kernel) 31865268403635505353328690 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a137 : Ready 31865268403635506627364658 110163365312383083545100288 := interior .b41472_40420Path 0 (by decide +kernel) 31865268403635506627364658 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a138 : Ready 31865268403635506985544498 110163365312383083545100288 := interior .b41472_41138Path 3 (by decide +kernel) 31865268403635506985544498 110163365312383083545100288 (by decide +kernel) (by decide +kernel)
private theorem a139 : Ready 786796750707049486273330 2720083094132915643088896 := interior .b41472_28338Path 4 (by decide +kernel) 786796750707049486273330 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
private theorem a140 : Ready 786796750707049534574386 2720083094132915643088896 := interior .b41472_37042Path 0 (by decide +kernel) 786796750707049534574386 2720083094132915643088896 (by decide +kernel) (by decide +kernel)
private theorem a141 : Ready 2360390252121147476507698 8160249282398746929266688 := called .of729_220 .of243_157 0 1 (by decide +kernel) (by decide +kernel) 250115951127067933 864691128455135232 2360390252121147476507698 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
private theorem a142 : Ready 2360390252121148468531762 8160249282398746929266688 := interior .b41472_2404Path 0 (by decide +kernel) 2360390252121148468531762 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
private theorem a143 : Ready 2360390252121148781200690 8160249282398746929266688 := called .of729_76 .of81_25 0 0 (by decide +kernel) (by decide +kernel) 500231902254136144 1729382256910270464 2360390252121148781200690 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
theorem stock2 {f : Form} (mem : f∈NativeSecondForms.sheet2) : Ready f.a f.s := by
  simp only [NativeSecondForms.sheet2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a96
  · exact a97
  · exact a98
  · exact a99
  · exact a100
  · exact a101
  · exact a102
  · exact a103
  · exact a104
  · exact a105
  · exact a106
  · exact a107
  · exact a108
  · exact a109
  · exact a110
  · exact a111
  · exact a112
  · exact a113
  · exact a114
  · exact a115
  · exact a116
  · exact a117
  · exact a118
  · exact a119
  · exact a120
  · exact a121
  · exact a122
  · exact a123
  · exact a124
  · exact a125
  · exact a126
  · exact a127
  · exact a128
  · exact a129
  · exact a130
  · exact a131
  · exact a132
  · exact a133
  · exact a134
  · exact a135
  · exact a136
  · exact a137
  · exact a138
  · exact a139
  · exact a140
  · exact a141
  · exact a142
  · exact a143
#print axioms stock2
end CollatzConjecture.NativeSecondStockBook

namespace CollatzConjecture.NativeSecondStockBook
open NativeSecondStock (Ready admitFloor interior called from127)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a144 : Ready 2360390252121148800075058 8160249282398746929266688 := called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 500231902254136148 1729382256910270464 2360390252121148800075058 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
private theorem a145 : Ready 7081170756363445004231986 24480747847196240787800064 := interior .b41472_28338Path 0 (by decide +kernel) 7081170756363445004231986 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
private theorem a146 : Ready 7081170756363445628445490 24480747847196240787800064 := called .of729_548 .of59049_34521 0 15 (by decide +kernel) (by decide +kernel) 1500695706762408282 5188146770730811392 7081170756363445628445490 24480747847196240787800064 (by decide +kernel) (by decide +kernel)
private theorem a147 : Ready 21243512269090335032572978 73442243541588722363400192 := called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 2251043560143612228 7782220156096217088 21243512269090335032572978 73442243541588722363400192 (by decide +kernel) (by decide +kernel)
private theorem a148 : Ready 1573593501414098893505842 5440166188265831286177792 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 333487934836090700 1152921504606846976 1573593501414098893505842 5440166188265831286177792 (by decide +kernel) (by decide +kernel)
private theorem a149 : Ready 1573593501414098905170994 5440166188265831286177792 := interior .b13824_11442Path 12 (by decide +kernel) 1573593501414098905170994 5440166188265831286177792 (by decide +kernel) (by decide +kernel)
private theorem a150 : Ready 1573593501414098984126770 5440166188265831286177792 := interior .b41472_31204Path 0 (by decide +kernel) 1573593501414098984126770 5440166188265831286177792 (by decide +kernel) (by decide +kernel)
private theorem a151 : Ready 4720780504242296462757682 16320498564797493858533376 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 250115951127068013 864691128455135232 4720780504242296462757682 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
private theorem a152 : Ready 4720780504242296949459250 16320498564797493858533376 := interior .b41472_10468Path 0 (by decide +kernel) 4720780504242296949459250 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
private theorem a153 : Ready 4720780504242297644917042 16320498564797493858533376 := interior .b124416_115378Path 1 (by decide +kernel) 4720780504242297644917042 16320498564797493858533376 (by decide +kernel) (by decide +kernel)
private theorem a154 : Ready 14162341512726891045026866 48961495694392481575600128 := called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 1500695706762408260 5188146770730811392 14162341512726891045026866 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
private theorem a155 : Ready 14162341512726891264724786 48961495694392481575600128 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 750347853381204141 2594073385365405696 14162341512726891264724786 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
private theorem a156 : Ready 14162341512726891286373170 48961495694392481575600128 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 3001391413524816572 10376293541461622784 14162341512726891286373170 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
private theorem a157 : Ready 14162341512726891367010866 48961495694392481575600128 := interior .b41472_33508Path 0 (by decide +kernel) 14162341512726891367010866 48961495694392481575600128 (by decide +kernel) (by decide +kernel)
private theorem a158 : Ready 42487024538180672533449010 146884487083177444726800384 := interior .b41472_10468Path 0 (by decide +kernel) 42487024538180672533449010 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a159 : Ready 42487024538180672744817970 146884487083177444726800384 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 9004174240574449484 31128880624384868352 42487024538180672744817970 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a160 : Ready 42487024538180672800897330 146884487083177444726800384 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 1125521780071806186 3891110078048108544 42487024538180672800897330 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a161 : Ready 42487024538180675410476850 146884487083177444726800384 := interior .b4608_2738Path 5 (by decide +kernel) 42487024538180675410476850 146884487083177444726800384 (by decide +kernel) (by decide +kernel)
private theorem a162 : Ready 3147187002828197431382578 10880332376531662572355584 := interior .b41472_12772Path 0 (by decide +kernel) 3147187002828197431382578 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a163 : Ready 3147187002828197884775218 10880332376531662572355584 := interior .b41472_28338Path 4 (by decide +kernel) 3147187002828197884775218 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a164 : Ready 3147187002828197954724658 10880332376531662572355584 := called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 666975869672181436 2305843009213693952 3147187002828197954724658 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a165 : Ready 3147187002828198126946354 10880332376531662572355584 := interior .b41472_22194Path 0 (by decide +kernel) 3147187002828198126946354 10880332376531662572355584 (by decide +kernel) (by decide +kernel)
private theorem a166 : Ready 9441561008484593957831986 32640997129594987717066752 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 2000927609016544332 6917529027641081856 9441561008484593957831986 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a167 : Ready 9441561008484593966027314 32640997129594987717066752 := interior .b41472_12772Path 0 (by decide +kernel) 9441561008484593966027314 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a168 : Ready 9441561008484594006713650 32640997129594987717066752 := interior .b41472_28338Path 0 (by decide +kernel) 9441561008484594006713650 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a169 : Ready 9441561008484595221870898 32640997129594987717066752 := called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 250115951127068074 864691128455135232 9441561008484595221870898 32640997129594987717066752 (by decide +kernel) (by decide +kernel)
private theorem a170 : Ready 28324683025453781154042418 97922991388784963151200256 := interior .b41472_12772Path 0 (by decide +kernel) 28324683025453781154042418 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a171 : Ready 28324683025453781798708530 97922991388784963151200256 := interior .b41472_28338Path 0 (by decide +kernel) 28324683025453781798708530 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a172 : Ready 28324683025453782284138290 97922991388784963151200256 := interior .b124416_60594Path 0 (by decide +kernel) 28324683025453782284138290 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a173 : Ready 28324683025453785600900658 97922991388784963151200256 := called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 500231902254136148 1729382256910270464 28324683025453785600900658 97922991388784963151200256 (by decide +kernel) (by decide +kernel)
private theorem a174 : Ready 6294374005656395898408754 21760664753063325144711168 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 333487934836090717 1152921504606846976 6294374005656395898408754 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a175 : Ready 6294374005656396152097586 21760664753063325144711168 := interior .b41472_28338Path 4 (by decide +kernel) 6294374005656396152097586 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a176 : Ready 6294374005656396502388530 21760664753063325144711168 := interior .b41472_37042Path 0 (by decide +kernel) 6294374005656396502388530 21760664753063325144711168 (by decide +kernel) (by decide +kernel)
private theorem a177 : Ready 18883122016969187953608754 65281994259189975434133504 := interior .b41472_22194Path 0 (by decide +kernel) 18883122016969187953608754 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a178 : Ready 18883122016969188255598642 65281994259189975434133504 := interior .b41472_22194Path 0 (by decide +kernel) 18883122016969188255598642 65281994259189975434133504 (by decide +kernel) (by decide +kernel)
private theorem a179 : Ready 56649366050907562293277234 195845982777569926302400512 := interior .b124416_37554Path 0 (by decide +kernel) 56649366050907562293277234 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a180 : Ready 56649366050907563135829298 195845982777569926302400512 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 12005565654099265868 41505174165846491136 56649366050907563135829298 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a181 : Ready 56649366050907563144024626 195845982777569926302400512 := interior .b41472_12772Path 0 (by decide +kernel) 56649366050907563144024626 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a182 : Ready 56649366050907563343728434 195845982777569926302400512 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 3001391413524816477 10376293541461622784 56649366050907563343728434 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a183 : Ready 56649366050907563385569074 195845982777569926302400512 := interior .b4608_2738Path 5 (by decide +kernel) 56649366050907563385569074 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a184 : Ready 56649366050907564513817138 195845982777569926302400512 := interior .b124416_75954Path 1 (by decide +kernel) 56649366050907564513817138 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a185 : Ready 56649366050907566382923314 195845982777569926302400512 := called .of729_76 .of81_28 15 0 (by decide +kernel) (by decide +kernel) 1000463804508272212 3458764513820540928 56649366050907566382923314 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
private theorem a186 : Ready 12588748011312787404981298 43521329506126650289422336 := interior .b13824_11442Path 12 (by decide +kernel) 12588748011312787404981298 43521329506126650289422336 (by decide +kernel) (by decide +kernel)
private theorem a187 : Ready 12588748011312791231888434 43521329506126650289422336 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1333951739344362812 4611686018427387904 12588748011312791231888434 43521329506126650289422336 (by decide +kernel) (by decide +kernel)
private theorem a188 : Ready 37766244033938374954548274 130563988518379950868267008 := called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4001855218033088572 13835058055282163712 37766244033938374954548274 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a189 : Ready 37766244033938375105262130 130563988518379950868267008 := interior .b124416_37554Path 0 (by decide +kernel) 37766244033938375105262130 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a190 : Ready 37766244033938375443613746 130563988518379950868267008 := interior .b41472_22194Path 0 (by decide +kernel) 37766244033938375443613746 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a191 : Ready 37766244033938375585450290 130563988518379950868267008 := interior .b41472_100Path 0 (by decide +kernel) 37766244033938375585450290 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
theorem stock3 {f : Form} (mem : f∈NativeSecondForms.sheet3) : Ready f.a f.s := by
  simp only [NativeSecondForms.sheet3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a144
  · exact a145
  · exact a146
  · exact a147
  · exact a148
  · exact a149
  · exact a150
  · exact a151
  · exact a152
  · exact a153
  · exact a154
  · exact a155
  · exact a156
  · exact a157
  · exact a158
  · exact a159
  · exact a160
  · exact a161
  · exact a162
  · exact a163
  · exact a164
  · exact a165
  · exact a166
  · exact a167
  · exact a168
  · exact a169
  · exact a170
  · exact a171
  · exact a172
  · exact a173
  · exact a174
  · exact a175
  · exact a176
  · exact a177
  · exact a178
  · exact a179
  · exact a180
  · exact a181
  · exact a182
  · exact a183
  · exact a184
  · exact a185
  · exact a186
  · exact a187
  · exact a188
  · exact a189
  · exact a190
  · exact a191
#print axioms stock3
end CollatzConjecture.NativeSecondStockBook

namespace CollatzConjecture.NativeSecondStockBook
open NativeSecondStock (Ready admitFloor interior called from127)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a192 : Ready 37766244033938375619042610 130563988518379950868267008 := interior .b41472_31204Path 3 (by decide +kernel) 37766244033938375619042610 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a193 : Ready 37766244033938375947814194 130563988518379950868267008 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 8003710436066177356 27670116110564327424 37766244033938375947814194 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a194 : Ready 37766244033938376600675634 130563988518379950868267008 := interior .b41472_28338Path 0 (by decide +kernel) 37766244033938376600675634 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a195 : Ready 37766244033938377042808626 130563988518379950868267008 := called .of729_212 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 2000927609016544396 6917529027641081856 37766244033938377042808626 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a196 : Ready 37766244033938380051519282 130563988518379950868267008 := interior .b41472_17074Path 4 (by decide +kernel) 37766244033938380051519282 130563988518379950868267008 (by decide +kernel) (by decide +kernel)
private theorem a197 : Ready 25177496022625583792689714 87042659012253300578844672 := interior .b41472_2404Path 0 (by decide +kernel) 25177496022625583792689714 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a198 : Ready 25177496022625584690464050 87042659012253300578844672 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 5335806957377451724 18446744073709551616 25177496022625584690464050 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a199 : Ready 25177496022625585302639154 87042659012253300578844672 := interior .b41472_12772Path 0 (by decide +kernel) 25177496022625585302639154 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a200 : Ready 25177496022625585306108978 87042659012253300578844672 := interior .b13824_11442Path 12 (by decide +kernel) 25177496022625585306108978 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a201 : Ready 50354992045251164751777586 174085318024506601157689344 := by
  apply admitFloor (by decide +kernel)
  intro z
  refine .inl (.inr (.inr (.inl ?_)))
  exact (show 50354992045251164751777586+174085318024506601157689344*z=31129325362+19327352832*(2605374490906957+9007199254740992*z) by ring).symm ▸ Row314DirectSupport.Donors.gate0 (2605374490906957+9007199254740992*z)
private theorem a202 : Ready 50354992045251166155275314 174085318024506601157689344 := called .of729_220 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 5335806957377451382 18446744073709551616 50354992045251166155275314 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a203 : Ready 50354992045251167111073586 174085318024506601157689344 := interior .b41472_37042Path 0 (by decide +kernel) 50354992045251167111073586 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a204 : Ready 50354992045251167809144114 174085318024506601157689344 := called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 10671613914754903116 36893488147419103232 50354992045251167809144114 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a205 : Ready 50354992045251167846892850 174085318024506601157689344 := called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 10671613914754903124 36893488147419103232 50354992045251167846892850 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
private theorem a206 : Ready 50354992045251168319033138 174085318024506601157689344 := called .of729_212 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 2667903478688725805 9223372036854775808 50354992045251168319033138 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
theorem stock4 {f : Form} (mem : f∈NativeSecondForms.sheet4) : Ready f.a f.s := by
  simp only [NativeSecondForms.sheet4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a192
  · exact a193
  · exact a194
  · exact a195
  · exact a196
  · exact a197
  · exact a198
  · exact a199
  · exact a200
  · exact a201
  · exact a202
  · exact a203
  · exact a204
  · exact a205
  · exact a206
#print axioms stock4
end CollatzConjecture.NativeSecondStockBook
