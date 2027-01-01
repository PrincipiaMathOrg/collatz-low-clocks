import Collatz.Community.Ledger.DirectFortyReceipts

namespace CollatzConjecture.RayFortyReceiptCatalogue
open Function
open ThreeHeightSixGateCertificates (Form value)
open Row314FootInterior (Receipt)
open DirectFortyReceipts (buyer helper tOf ix)
open Row314RepriceLower (DirectImages)
open Row314JointInterior (PathData)

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private def books : List (List Receipt) :=
  [Row314JointInterior.b4608_1202, Row314JointInterior.b4608_2738, Row314JointInterior.b13824_178, Row314JointInterior.b13824_10930,
  Row314JointInterior.b13824_12466, Row314JointInterior.b13824_11442, Row314JointInterior.b13824_12978, Row314JointInterior.b13824_4274,
  Row314JointInterior.b13824_8882, Row314JointInterior.b41472_18610, Row314JointInterior.b41472_9394, Row314JointInterior.b41472_23218,
  Row314JointInterior.b41472_37042, Row314JointInterior.b41472_1714, Row314JointInterior.b41472_15538, Row314JointInterior.b41472_17074,
  Row314JointInterior.b41472_7858, Row314JointInterior.b41472_21682, Row314JointInterior.b41472_35506, Row314JointInterior.b41472_28338,
  Row314JointInterior.b41472_16050, Row314JointInterior.b41472_29874, Row314JointInterior.b41472_6834, Row314JointInterior.b41472_3762,
  Row314JointInterior.b41472_17586, Row314JointInterior.b41472_22194, Row314JointInterior.b41472_13490, Row314JointInterior.b41472_41138,
  Row314JointInterior.b124416_46258, Row314JointInterior.b124416_73906, Row314JointInterior.b124416_115378, Row314JointInterior.b124416_6322,
  Row314JointInterior.b124416_89266, Row314JointInterior.b124416_20146, Row314JointInterior.b124416_103090, Row314JointInterior.b124416_33970,
  Row314JointInterior.b124416_44722, Row314JointInterior.b124416_86194, Row314JointInterior.b124416_113842, Row314JointInterior.b124416_42162,
  Row314JointInterior.b124416_60594, Row314JointInterior.b124416_32946, Row314JointInterior.b124416_9906, Row314JointInterior.b124416_51378,
  Row314JointInterior.b124416_23730, Row314JointInterior.b124416_65202, Row314JointInterior.b124416_106674, Row314JointInterior.b124416_37554,
  Row314JointInterior.b124416_79026, Row314JointInterior.b124416_20658, Row314JointInterior.b124416_103602, Row314JointInterior.b124416_75954,
  Row314JointInterior.b124416_31410, Row314JointInterior.b124416_114354, Row314JointInterior.b124416_8370, Row314JointInterior.b124416_49842,
  Row314JointInterior.b124416_77490, Row314JointInterior.b124416_27314, Row314JointInterior.b41472_100, Row314JointInterior.b41472_9316,
  Row314JointInterior.b41472_23140, Row314JointInterior.b41472_2404, Row314JointInterior.b41472_30052, Row314JointInterior.b41472_34660,
  Row314JointInterior.b41472_19684, Row314JointInterior.b41472_33508, Row314JointInterior.b41472_10468, Row314JointInterior.b41472_31204,
  Row314JointInterior.b41472_12772, Row314JointInterior.b41472_26596, Row314JointInterior.b41472_40420]

private theorem pathData_iff_book {rs : List Receipt} : PathData rs ↔ rs∈books := by
  constructor
  · intro tag
    cases tag with
    | b4608_1202Path => exact List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩
    | b4608_2738Path => exact List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩
    | b13824_178Path => exact List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩
    | b13824_10930Path => exact List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩
    | b13824_12466Path => exact List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩
    | b13824_11442Path => exact List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩
    | b13824_12978Path => exact List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩
    | b13824_4274Path => exact List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩
    | b13824_8882Path => exact List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩
    | b41472_18610Path => exact List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩
    | b41472_9394Path => exact List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩
    | b41472_23218Path => exact List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩
    | b41472_37042Path => exact List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩
    | b41472_1714Path => exact List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩
    | b41472_15538Path => exact List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩
    | b41472_17074Path => exact List.mem_iff_getElem.mpr ⟨15,by decide,rfl⟩
    | b41472_7858Path => exact List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩
    | b41472_21682Path => exact List.mem_iff_getElem.mpr ⟨17,by decide,rfl⟩
    | b41472_35506Path => exact List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩
    | b41472_28338Path => exact List.mem_iff_getElem.mpr ⟨19,by decide,rfl⟩
    | b41472_16050Path => exact List.mem_iff_getElem.mpr ⟨20,by decide,rfl⟩
    | b41472_29874Path => exact List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩
    | b41472_6834Path => exact List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩
    | b41472_3762Path => exact List.mem_iff_getElem.mpr ⟨23,by decide,rfl⟩
    | b41472_17586Path => exact List.mem_iff_getElem.mpr ⟨24,by decide,rfl⟩
    | b41472_22194Path => exact List.mem_iff_getElem.mpr ⟨25,by decide,rfl⟩
    | b41472_13490Path => exact List.mem_iff_getElem.mpr ⟨26,by decide,rfl⟩
    | b41472_41138Path => exact List.mem_iff_getElem.mpr ⟨27,by decide,rfl⟩
    | b124416_46258Path => exact List.mem_iff_getElem.mpr ⟨28,by decide,rfl⟩
    | b124416_73906Path => exact List.mem_iff_getElem.mpr ⟨29,by decide,rfl⟩
    | b124416_115378Path => exact List.mem_iff_getElem.mpr ⟨30,by decide,rfl⟩
    | b124416_6322Path => exact List.mem_iff_getElem.mpr ⟨31,by decide,rfl⟩
    | b124416_89266Path => exact List.mem_iff_getElem.mpr ⟨32,by decide,rfl⟩
    | b124416_20146Path => exact List.mem_iff_getElem.mpr ⟨33,by decide,rfl⟩
    | b124416_103090Path => exact List.mem_iff_getElem.mpr ⟨34,by decide,rfl⟩
    | b124416_33970Path => exact List.mem_iff_getElem.mpr ⟨35,by decide,rfl⟩
    | b124416_44722Path => exact List.mem_iff_getElem.mpr ⟨36,by decide,rfl⟩
    | b124416_86194Path => exact List.mem_iff_getElem.mpr ⟨37,by decide,rfl⟩
    | b124416_113842Path => exact List.mem_iff_getElem.mpr ⟨38,by decide,rfl⟩
    | b124416_42162Path => exact List.mem_iff_getElem.mpr ⟨39,by decide,rfl⟩
    | b124416_60594Path => exact List.mem_iff_getElem.mpr ⟨40,by decide,rfl⟩
    | b124416_32946Path => exact List.mem_iff_getElem.mpr ⟨41,by decide,rfl⟩
    | b124416_9906Path => exact List.mem_iff_getElem.mpr ⟨42,by decide,rfl⟩
    | b124416_51378Path => exact List.mem_iff_getElem.mpr ⟨43,by decide,rfl⟩
    | b124416_23730Path => exact List.mem_iff_getElem.mpr ⟨44,by decide,rfl⟩
    | b124416_65202Path => exact List.mem_iff_getElem.mpr ⟨45,by decide,rfl⟩
    | b124416_106674Path => exact List.mem_iff_getElem.mpr ⟨46,by decide,rfl⟩
    | b124416_37554Path => exact List.mem_iff_getElem.mpr ⟨47,by decide,rfl⟩
    | b124416_79026Path => exact List.mem_iff_getElem.mpr ⟨48,by decide,rfl⟩
    | b124416_20658Path => exact List.mem_iff_getElem.mpr ⟨49,by decide,rfl⟩
    | b124416_103602Path => exact List.mem_iff_getElem.mpr ⟨50,by decide,rfl⟩
    | b124416_75954Path => exact List.mem_iff_getElem.mpr ⟨51,by decide,rfl⟩
    | b124416_31410Path => exact List.mem_iff_getElem.mpr ⟨52,by decide,rfl⟩
    | b124416_114354Path => exact List.mem_iff_getElem.mpr ⟨53,by decide,rfl⟩
    | b124416_8370Path => exact List.mem_iff_getElem.mpr ⟨54,by decide,rfl⟩
    | b124416_49842Path => exact List.mem_iff_getElem.mpr ⟨55,by decide,rfl⟩
    | b124416_77490Path => exact List.mem_iff_getElem.mpr ⟨56,by decide,rfl⟩
    | b124416_27314Path => exact List.mem_iff_getElem.mpr ⟨57,by decide,rfl⟩
    | b41472_100Path => exact List.mem_iff_getElem.mpr ⟨58,by decide,rfl⟩
    | b41472_9316Path => exact List.mem_iff_getElem.mpr ⟨59,by decide,rfl⟩
    | b41472_23140Path => exact List.mem_iff_getElem.mpr ⟨60,by decide,rfl⟩
    | b41472_2404Path => exact List.mem_iff_getElem.mpr ⟨61,by decide,rfl⟩
    | b41472_30052Path => exact List.mem_iff_getElem.mpr ⟨62,by decide,rfl⟩
    | b41472_34660Path => exact List.mem_iff_getElem.mpr ⟨63,by decide,rfl⟩
    | b41472_19684Path => exact List.mem_iff_getElem.mpr ⟨64,by decide,rfl⟩
    | b41472_33508Path => exact List.mem_iff_getElem.mpr ⟨65,by decide,rfl⟩
    | b41472_10468Path => exact List.mem_iff_getElem.mpr ⟨66,by decide,rfl⟩
    | b41472_31204Path => exact List.mem_iff_getElem.mpr ⟨67,by decide,rfl⟩
    | b41472_12772Path => exact List.mem_iff_getElem.mpr ⟨68,by decide,rfl⟩
    | b41472_26596Path => exact List.mem_iff_getElem.mpr ⟨69,by decide,rfl⟩
    | b41472_40420Path => exact List.mem_iff_getElem.mpr ⟨70,by decide,rfl⟩
  · intro hit
    simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .b4608_1202Path
    · exact .b4608_2738Path
    · exact .b13824_178Path
    · exact .b13824_10930Path
    · exact .b13824_12466Path
    · exact .b13824_11442Path
    · exact .b13824_12978Path
    · exact .b13824_4274Path
    · exact .b13824_8882Path
    · exact .b41472_18610Path
    · exact .b41472_9394Path
    · exact .b41472_23218Path
    · exact .b41472_37042Path
    · exact .b41472_1714Path
    · exact .b41472_15538Path
    · exact .b41472_17074Path
    · exact .b41472_7858Path
    · exact .b41472_21682Path
    · exact .b41472_35506Path
    · exact .b41472_28338Path
    · exact .b41472_16050Path
    · exact .b41472_29874Path
    · exact .b41472_6834Path
    · exact .b41472_3762Path
    · exact .b41472_17586Path
    · exact .b41472_22194Path
    · exact .b41472_13490Path
    · exact .b41472_41138Path
    · exact .b124416_46258Path
    · exact .b124416_73906Path
    · exact .b124416_115378Path
    · exact .b124416_6322Path
    · exact .b124416_89266Path
    · exact .b124416_20146Path
    · exact .b124416_103090Path
    · exact .b124416_33970Path
    · exact .b124416_44722Path
    · exact .b124416_86194Path
    · exact .b124416_113842Path
    · exact .b124416_42162Path
    · exact .b124416_60594Path
    · exact .b124416_32946Path
    · exact .b124416_9906Path
    · exact .b124416_51378Path
    · exact .b124416_23730Path
    · exact .b124416_65202Path
    · exact .b124416_106674Path
    · exact .b124416_37554Path
    · exact .b124416_79026Path
    · exact .b124416_20658Path
    · exact .b124416_103602Path
    · exact .b124416_75954Path
    · exact .b124416_31410Path
    · exact .b124416_114354Path
    · exact .b124416_8370Path
    · exact .b124416_49842Path
    · exact .b124416_77490Path
    · exact .b124416_27314Path
    · exact .b41472_100Path
    · exact .b41472_9316Path
    · exact .b41472_23140Path
    · exact .b41472_2404Path
    · exact .b41472_30052Path
    · exact .b41472_34660Path
    · exact .b41472_19684Path
    · exact .b41472_33508Path
    · exact .b41472_10468Path
    · exact .b41472_31204Path
    · exact .b41472_12772Path
    · exact .b41472_26596Path
    · exact .b41472_40420Path

def interiorForms : List Form := books.flatMap fun rs => rs.map (·.gate.form)

theorem interior_iff {b : ℕ} : Row314JointInterior.Donors b ↔
    ∃ f∈interiorForms, b%f.slope=f.constant%f.slope := by
  constructor
  · rintro ⟨rs,tag,r,member,hit⟩
    refine ⟨r.gate.form, List.mem_flatMap.mpr ⟨rs,pathData_iff_book.mp tag,?_⟩,hit⟩
    exact List.mem_map.mpr ⟨r,member,rfl⟩
  · rintro ⟨f,member,hit⟩
    obtain ⟨rs,book,receipt⟩ := List.mem_flatMap.mp member
    obtain ⟨r,inBook,rfl⟩ := List.mem_map.mp receipt
    exact ⟨rs,pathData_iff_book.mpr book,r,inBook,hit⟩

def directForms : List Form :=
  [⟨169400530,143327232⟩, ⟨217176274,143327232⟩, ⟨301156498,254803968⟩, ⟨386091154,254803968⟩,
  ⟨5086988434,4831838208⟩, ⟨5144340754,2579890176⟩, ⟨23149533394,11609505792⟩, ⟨41154726034,20639121408⟩,
  ⟨94931992018,77309411328⟩, ⟨136744552594,77309411328⟩, ⟨154156157074,77309411328⟩, ⟨161728380370,154618822656⟩,
  ⟨173067324562,97844723712⟩, ⟨200822465746,173946175488⟩, ⟨280554874066,173946175488⟩, ⟨357017716882,309237645312⟩,
  ⟨498764220562,309237645312⟩, ⟨1112012375698,660451885056⟩, ⟨1387729143442,1174136684544⟩, ⟨1451960903314,1391569403904⟩,
  ⟨1471344879250,1391569403904⟩, ⟨1625963701906,1391569403904⟩, ⟨1761198548626,1391569403904⟩, ⟨1779108038290,1174136684544⟩,
  ⟨1779342873490,1391569403904⟩, ⟨2089820169874,1391569403904⟩, ⟨2225055016594,1391569403904⟩, ⟨2379673839250,1391569403904⟩,
  ⟨2399057815186,1391569403904⟩, ⟨5004055690642,2972033482752⟩, ⟨6005282197906,4696546738176⟩, ⟨6244781145490,5283615080448⟩,
  ⟨6728384849554,4174708211712⟩, ⟨7346860140178,4174708211712⟩, ⟨7482094986898,4174708211712⟩, ⟨8005986172306,5283615080448⟩,
  ⟨8100570277522,4174708211712⟩, ⟨8896099005586,5283615080448⟩, ⟨11101833147538,9393093476352⟩, ⟨14232864306322,9393093476352⟩,
  ⟨27023769890578,21134460321792⟩, ⟨189640977565330,95105071448064⟩, ⟨853384399043986,427972821516288⟩, ⟨1517127820522642,760840571584512⟩]

theorem direct_iff {b : ℕ} : DirectImages b ↔ ∃ f∈directForms, ∃ t, b=value f t := by
  constructor
  · intro hit
    cases hit with
    | ray0 t => exact ⟨⟨169400530,143327232⟩,List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,t,rfl⟩
    | ray1 t => exact ⟨⟨217176274,143327232⟩,List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩,t,rfl⟩
    | ray2 t => exact ⟨⟨301156498,254803968⟩,List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩,t,rfl⟩
    | ray3 t => exact ⟨⟨386091154,254803968⟩,List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩,t,rfl⟩
    | ray4 t => exact ⟨⟨5086988434,4831838208⟩,List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩,t,rfl⟩
    | ray5 t => exact ⟨⟨5144340754,2579890176⟩,List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩,t,rfl⟩
    | ray6 t => exact ⟨⟨23149533394,11609505792⟩,List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩,t,rfl⟩
    | ray7 t => exact ⟨⟨41154726034,20639121408⟩,List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩,t,rfl⟩
    | ray8 t => exact ⟨⟨94931992018,77309411328⟩,List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩,t,rfl⟩
    | ray9 t => exact ⟨⟨136744552594,77309411328⟩,List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩,t,rfl⟩
    | ray10 t => exact ⟨⟨154156157074,77309411328⟩,List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩,t,rfl⟩
    | ray11 t => exact ⟨⟨161728380370,154618822656⟩,List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩,t,rfl⟩
    | ray12 t => exact ⟨⟨173067324562,97844723712⟩,List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩,t,rfl⟩
    | ray13 t => exact ⟨⟨200822465746,173946175488⟩,List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩,t,rfl⟩
    | ray14 t => exact ⟨⟨280554874066,173946175488⟩,List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩,t,rfl⟩
    | ray15 t => exact ⟨⟨357017716882,309237645312⟩,List.mem_iff_getElem.mpr ⟨15,by decide,rfl⟩,t,rfl⟩
    | ray16 t => exact ⟨⟨498764220562,309237645312⟩,List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,t,rfl⟩
    | ray17 t => exact ⟨⟨1112012375698,660451885056⟩,List.mem_iff_getElem.mpr ⟨17,by decide,rfl⟩,t,rfl⟩
    | ray18 t => exact ⟨⟨1387729143442,1174136684544⟩,List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩,t,rfl⟩
    | ray19 t => exact ⟨⟨1451960903314,1391569403904⟩,List.mem_iff_getElem.mpr ⟨19,by decide,rfl⟩,t,rfl⟩
    | ray20 t => exact ⟨⟨1471344879250,1391569403904⟩,List.mem_iff_getElem.mpr ⟨20,by decide,rfl⟩,t,rfl⟩
    | ray21 t => exact ⟨⟨1625963701906,1391569403904⟩,List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩,t,rfl⟩
    | ray22 t => exact ⟨⟨1761198548626,1391569403904⟩,List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩,t,rfl⟩
    | ray23 t => exact ⟨⟨1779108038290,1174136684544⟩,List.mem_iff_getElem.mpr ⟨23,by decide,rfl⟩,t,rfl⟩
    | ray24 t => exact ⟨⟨1779342873490,1391569403904⟩,List.mem_iff_getElem.mpr ⟨24,by decide,rfl⟩,t,rfl⟩
    | ray25 t => exact ⟨⟨2089820169874,1391569403904⟩,List.mem_iff_getElem.mpr ⟨25,by decide,rfl⟩,t,rfl⟩
    | ray26 t => exact ⟨⟨2225055016594,1391569403904⟩,List.mem_iff_getElem.mpr ⟨26,by decide,rfl⟩,t,rfl⟩
    | ray27 t => exact ⟨⟨2379673839250,1391569403904⟩,List.mem_iff_getElem.mpr ⟨27,by decide,rfl⟩,t,rfl⟩
    | ray28 t => exact ⟨⟨2399057815186,1391569403904⟩,List.mem_iff_getElem.mpr ⟨28,by decide,rfl⟩,t,rfl⟩
    | ray29 t => exact ⟨⟨5004055690642,2972033482752⟩,List.mem_iff_getElem.mpr ⟨29,by decide,rfl⟩,t,rfl⟩
    | ray30 t => exact ⟨⟨6005282197906,4696546738176⟩,List.mem_iff_getElem.mpr ⟨30,by decide,rfl⟩,t,rfl⟩
    | ray31 t => exact ⟨⟨6244781145490,5283615080448⟩,List.mem_iff_getElem.mpr ⟨31,by decide,rfl⟩,t,rfl⟩
    | ray32 t => exact ⟨⟨6728384849554,4174708211712⟩,List.mem_iff_getElem.mpr ⟨32,by decide,rfl⟩,t,rfl⟩
    | ray33 t => exact ⟨⟨7346860140178,4174708211712⟩,List.mem_iff_getElem.mpr ⟨33,by decide,rfl⟩,t,rfl⟩
    | ray34 t => exact ⟨⟨7482094986898,4174708211712⟩,List.mem_iff_getElem.mpr ⟨34,by decide,rfl⟩,t,rfl⟩
    | ray35 t => exact ⟨⟨8005986172306,5283615080448⟩,List.mem_iff_getElem.mpr ⟨35,by decide,rfl⟩,t,rfl⟩
    | ray36 t => exact ⟨⟨8100570277522,4174708211712⟩,List.mem_iff_getElem.mpr ⟨36,by decide,rfl⟩,t,rfl⟩
    | ray37 t => exact ⟨⟨8896099005586,5283615080448⟩,List.mem_iff_getElem.mpr ⟨37,by decide,rfl⟩,t,rfl⟩
    | ray38 t => exact ⟨⟨11101833147538,9393093476352⟩,List.mem_iff_getElem.mpr ⟨38,by decide,rfl⟩,t,rfl⟩
    | ray39 t => exact ⟨⟨14232864306322,9393093476352⟩,List.mem_iff_getElem.mpr ⟨39,by decide,rfl⟩,t,rfl⟩
    | ray40 t => exact ⟨⟨27023769890578,21134460321792⟩,List.mem_iff_getElem.mpr ⟨40,by decide,rfl⟩,t,rfl⟩
    | ray41 t => exact ⟨⟨189640977565330,95105071448064⟩,List.mem_iff_getElem.mpr ⟨41,by decide,rfl⟩,t,rfl⟩
    | ray42 t => exact ⟨⟨853384399043986,427972821516288⟩,List.mem_iff_getElem.mpr ⟨42,by decide,rfl⟩,t,rfl⟩
    | ray43 t => exact ⟨⟨1517127820522642,760840571584512⟩,List.mem_iff_getElem.mpr ⟨43,by decide,rfl⟩,t,rfl⟩
  · rintro ⟨f,member,t,rfl⟩
    simp only [directForms,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .ray0 t
    · exact .ray1 t
    · exact .ray2 t
    · exact .ray3 t
    · exact .ray4 t
    · exact .ray5 t
    · exact .ray6 t
    · exact .ray7 t
    · exact .ray8 t
    · exact .ray9 t
    · exact .ray10 t
    · exact .ray11 t
    · exact .ray12 t
    · exact .ray13 t
    · exact .ray14 t
    · exact .ray15 t
    · exact .ray16 t
    · exact .ray17 t
    · exact .ray18 t
    · exact .ray19 t
    · exact .ray20 t
    · exact .ray21 t
    · exact .ray22 t
    · exact .ray23 t
    · exact .ray24 t
    · exact .ray25 t
    · exact .ray26 t
    · exact .ray27 t
    · exact .ray28 t
    · exact .ray29 t
    · exact .ray30 t
    · exact .ray31 t
    · exact .ray32 t
    · exact .ray33 t
    · exact .ray34 t
    · exact .ray35 t
    · exact .ray36 t
    · exact .ray37 t
    · exact .ray38 t
    · exact .ray39 t
    · exact .ray40 t
    · exact .ray41 t
    · exact .ray42 t
    · exact .ray43 t


structure Phase where
  residue : ℕ
  modulus : ℕ
  deriving DecidableEq

def Phase.Holds (p : Phase) (v : ℕ) : Prop := v%p.modulus=p.residue
instance (p : Phase) (v : ℕ) : Decidable (p.Holds v) := by unfold Phase.Holds; infer_instance

def Covered (ps : List Phase) (v : ℕ) : Prop := ∃ p∈ps, p.Holds v

private abbrev base : ℕ := 8938342108
private abbrev slope : ℕ := 31381059609

private def rawPhase (f : Form) : Option Phase :=
  let g := Nat.gcd f.slope slope
  let d := f.slope/g
  if base%g=f.constant%g then
    some ⟨((((f.constant:ℤ)-base)/g * Nat.gcdA (slope/g) d) % d).toNat,d⟩
  else none

private def Match (f : Form) (v : ℕ) : Prop :=
  helper v % f.slope = f.constant % f.slope

private def RawOK (f : Form) : Prop := 0<f.slope ∧
  match rawPhase f with
  | none => base%(Nat.gcd f.slope slope) ≠ f.constant%(Nat.gcd f.slope slope)
  | some p => p.modulus=f.slope/Nat.gcd f.slope slope ∧ p.residue<p.modulus ∧
      Match f p.residue ∧ f.slope∣slope*p.modulus

private instance (f : Form) : Decidable (RawOK f) := by
  unfold RawOK Match
  cases rawPhase f <;> infer_instance

private theorem periodic {m v r : ℕ} (p : Phase)
    (hit : p.Holds v) (atRoot : p.residue=r) (bounded : r<p.modulus)
    (period : m∣slope*p.modulus) : helper v%m=helper r%m := by
  have phase : v ≡ r [MOD p.modulus] := by
    change v%p.modulus=r%p.modulus
    rwa [Nat.mod_eq_of_lt bounded,←atRoot]
  exact ((phase.mul_left' slope).of_dvd period).add_left base

private theorem raw_none {f : Form} (valid : RawOK f)
    (missing : rawPhase f=none) (v : ℕ) : ¬Match f v := by
  unfold RawOK at valid
  rw [missing] at valid
  intro eq
  let g := Nat.gcd f.slope slope
  have joined : helper v ≡ f.constant [MOD g] :=
    (show helper v ≡ f.constant [MOD f.slope] from eq).of_dvd (Nat.gcd_dvd_left _ _)
  have anchor : helper v ≡ base [MOD g] := by
    change base+slope*v ≡ base [MOD g]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) v)
  exact valid.2 (anchor.symm.trans joined)

private theorem raw_some {f : Form} {p : Phase} (valid : RawOK f)
    (hr : rawPhase f=some p) (v : ℕ) : Match f v ↔ p.Holds v := by
  unfold RawOK at valid
  rw [hr] at valid
  obtain ⟨positive,modulus,root,baseHit,period⟩ := valid
  constructor
  · intro hit
    have matchRoot : helper v ≡ helper p.residue [MOD f.slope] :=
      (show helper v ≡ f.constant [MOD f.slope] from hit).trans
      (show helper p.residue ≡ f.constant [MOD f.slope] from baseHit).symm
    have scaled : slope*v ≡ slope*p.residue [MOD f.slope] :=
      Nat.ModEq.add_left_cancel' base matchRoot
    have residue := scaled.cancel_left_div_gcd positive
    rw [←modulus] at residue
    change v%p.modulus=p.residue%p.modulus at residue
    rwa [Nat.mod_eq_of_lt root] at residue
  · intro hit
    exact (periodic p hit rfl root period).trans baseHit

private def FloorOK (f : Form) : Prop := RawOK f ∧
  match rawPhase f with
  | none => True
  | some p => 2304∣slope*p.modulus ∧ (helper p.residue%2304=2098 →
      ¬Row314OwnThreeFourFive.Raised (helper p.residue) ∧
      4608∣slope*p.modulus ∧ 9216∣slope*p.modulus ∧ 9437184∣slope*p.modulus)

private instance (f : Form) : Decidable (FloorOK f) := by
  unfold FloorOK
  cases rawPhase f <;> infer_instance

private theorem floor_certified : interiorForms.all (fun f=>decide (FloorOK f))=true := by
  decide +kernel

private def floorPhase (f : Form) : Option Phase :=
  match rawPhase f with
  | none => none
  | some p => if helper p.residue%2304=2098 then some p else none

def floorPhases : List Phase := interiorForms.filterMap floorPhase

private theorem floor_phase_iff {f : Form} (hf : f∈interiorForms) (v : ℕ) :
    (Match f v ∧ helper v%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (helper v)) ↔
    ∃ p, floorPhase f=some p ∧ p.Holds v := by
  have valid : FloorOK f := of_decide_eq_true (List.all_eq_true.mp floor_certified f hf)
  have raw := valid.1
  cases hr : rawPhase f with
  | none => simp [floorPhase,hr,raw_none raw hr v]
  | some p =>
    have equiv := raw_some raw hr v
    have root : p.residue<p.modulus := by
      unfold RawOK at raw
      rw [hr] at raw
      exact raw.2.2.1
    unfold FloorOK at valid
    rw [hr] at valid
    by_cases row : helper p.residue%2304=2098
    · have choose : floorPhase f=some p := by simp [floorPhase,hr,row]
      rw [choose]
      refine ⟨fun h => ⟨p,rfl,equiv.mp h.1⟩,?_⟩
      rintro ⟨q,e,hv⟩
      cases e
      obtain ⟨ordinary,d46,d92,d94⟩ := valid.2.2 row
      have p23 := periodic p hv rfl root valid.2.1
      have p46 := periodic p hv rfl root d46
      have p92 := periodic p hv rfl root d92
      have p94 := periodic p hv rfl root d94
      refine ⟨equiv.mpr hv,p23.trans row,?_⟩
      unfold Row314OwnThreeFourFive.Raised at ordinary ⊢
      rwa [p23,p46,p92,p94]
    · have choose : floorPhase f=none := by simp [floorPhase,hr,row]
      rw [choose]
      constructor
      · intro h
        exact (row ((periodic p (equiv.mp h.1) rfl root valid.2.1).symm.trans h.2.1)).elim
      · rintro ⟨_,h,_⟩
        cases h

theorem floor_exact (v : ℕ) : Covered floorPhases v ↔
    helper v%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (helper v) ∧
      Row314JointInterior.Donors (helper v) := by
  constructor
  · rintro ⟨p,hp,matchPhase⟩
    obtain ⟨f,hf,code⟩ := List.mem_filterMap.mp hp
    have h := (floor_phase_iff hf v).mpr ⟨p,code,matchPhase⟩
    exact ⟨h.2.1,h.2.2,interior_iff.mpr ⟨f,hf,h.1⟩⟩
  · rintro ⟨row,ordinary,hit⟩
    obtain ⟨f,hf,matchForm⟩ := interior_iff.mp hit
    obtain ⟨p,code,matchPhase⟩ := (floor_phase_iff hf v).mp ⟨matchForm,row,ordinary⟩
    exact ⟨p,List.mem_filterMap.mpr ⟨f,hf,code⟩,matchPhase⟩

private def DirectOK (f : Form) : Prop := RawOK f ∧
  match rawPhase f with
  | none => True
  | some p => f.constant≤helper p.residue ∧ helper p.residue%576=82 ∧ 576∣slope*p.modulus

private instance (f : Form) : Decidable (DirectOK f) := by
  unfold DirectOK
  cases rawPhase f <;> infer_instance

private theorem direct_certified : directForms.all (fun f=>decide (DirectOK f))=true := by
  decide +kernel

def directPhases : List Phase := directForms.filterMap rawPhase

private theorem lower_bound_of_phase {p : Phase} {v : ℕ} (hit : p.Holds v) :
    helper p.residue≤helper v := by
  have first : p.residue≤v := hit.symm.trans_le (Nat.mod_le ..)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ first) _

private theorem value_from_match {f : Form} {v : ℕ} (hit : Match f v)
    (first : f.constant≤helper v) : ∃ t, helper v=value f t := by
  have congruence : f.constant ≡ helper v [MOD f.slope] :=
    (show helper v ≡ f.constant [MOD f.slope] from hit).symm
  obtain ⟨t,eq⟩ := congruence.dvd'
  exact ⟨t,by unfold value; omega⟩

theorem direct_exact (v : ℕ) : Covered directPhases v ↔ DirectImages (helper v) := by
  constructor
  · rintro ⟨p,mem,hit⟩
    obtain ⟨f,hf,code⟩ := List.mem_filterMap.mp mem
    have valid : DirectOK f := of_decide_eq_true (List.all_eq_true.mp direct_certified f hf)
    unfold DirectOK at valid
    rw [code] at valid
    have eq := (raw_some valid.1 code v).mpr hit
    exact direct_iff.mpr ⟨f,hf,value_from_match eq (valid.2.1.trans (lower_bound_of_phase hit))⟩
  · intro hit
    obtain ⟨f,hf,t,e⟩ := direct_iff.mp hit
    have eq : Match f v := by unfold Match; rw [e]; unfold value; exact Nat.add_mul_mod_self_left ..
    have valid : DirectOK f := of_decide_eq_true (List.all_eq_true.mp direct_certified f hf)
    cases hr : rawPhase f with
    | none => exact (raw_none valid.1 hr v eq).elim
    | some p =>
      exact ⟨p,List.mem_filterMap.mpr ⟨f,hf,hr⟩,(raw_some valid.1 hr v).mp eq⟩

open FifthBatchPhysical (cost)

theorem paid_floor_covered (extra : ℕ → Prop) {v : ℕ} (hit : Covered floorPhases v) :
    Row314CommonRank.Paid (cost extra) (ix (tOf v)) := by
  obtain ⟨row,ordinary,donor⟩ := (floor_exact v).mp hit
  exact DirectFortyReceipts.paid_floor extra v row ordinary (Or.inl (Or.inr (Or.inl donor)))

theorem paid_direct_covered (extra : ℕ → Prop) {v : ℕ} (hit : Covered directPhases v) :
    Row314CommonRank.Paid (cost extra) (ix (tOf v)) := by
  have genuine := (direct_exact v).mp hit
  have row : helper v%576=82 := by
    obtain ⟨p,mem,inPhase⟩ := hit
    obtain ⟨f,hf,code⟩ := List.mem_filterMap.mp mem
    have valid : DirectOK f := of_decide_eq_true (List.all_eq_true.mp direct_certified f hf)
    unfold DirectOK at valid
    rw [code] at valid
    have raw := valid.1
    unfold RawOK at raw
    rw [code] at raw
    exact (periodic p inPhase rfl raw.2.2.1 valid.2.2.2).trans valid.2.2.1
  exact DirectFortyReceipts.paid_shield extra v row (Row314CarrySixShield.direct genuine)

theorem catalogue_counts :
    interiorForms.length=576 ∧ interiorForms.eraseDups.length=576 ∧
    floorPhases.length=106 ∧ directForms.length=44 ∧ directPhases.length=9 := by
  decide +kernel

#print axioms interior_iff
#print axioms direct_exact
#print axioms floor_exact
#print axioms paid_floor_covered
#print axioms paid_direct_covered
#print axioms catalogue_counts

end CollatzConjecture.RayFortyReceiptCatalogue
