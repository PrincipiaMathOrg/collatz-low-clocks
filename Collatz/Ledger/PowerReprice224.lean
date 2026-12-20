import Collatz.Community.Ledger.Row314PhysicalTariff

/-!
# A selective tariff for the third height of row 224

Prices below are in units of K times 2^519. Unchanged rows still
use the complete table. Every exception is proved by a checked chain
with references only to lower original indices.
-/
namespace CollatzConjecture.PowerReprice224
open Row314CriticalTransfer (Inv)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
open Row224HeightThreeComplete (headers)
open Row224HeightThreeDAG (Edge Node)
open Row314PhysicalTariff (charge)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form Gate value Avoids Safe safe_at endpoint upper connects)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Rebases offset stride rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 140000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R i j k b c : ℕ} {x y f : Form} {es : List Edge}
  {e : Edge} {n : Node}

abbrev coin := K*2^519

structure Patch where
  cost : ℕ
  trace : List Edge

def digits : Array ℕ := #[87,86,87,100,87,82,87,91,87,87,87,100,86,87,81,93]

private def update0 : Patch := ⟨667192925771109,[⟨⟨⟨345020338,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨2760162706,9663676416⟩,30,false⟩,none⟩,
  ⟨⟨⟨13973323762,48922361856⟩,26,true⟩,none⟩,
  ⟨⟨⟨3493330930,12230590464⟩,24,false⟩,none⟩,
  ⟨⟨⟨2070121906,7247757312⟩,28,true⟩,none⟩,
  ⟨⟨⟨172510066,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨72777682,254803968⟩,20,false⟩,none⟩,
  ⟨⟨⟨2760160978,9663676416⟩,30,true⟩,none⟩,
  ⟨⟨⟨1380083122,4831838208⟩,29,true⟩,none⟩]⟩

private def update1 : Patch := ⟨263585114131292,[⟨⟨⟨4691890,18874368⟩,21,false⟩,none⟩,
  ⟨⟨⟨37535122,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨675632530,2717908992⟩,25,true⟩,none⟩,
  ⟨⟨⟨300281266,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨1201126546,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨150140818,603979776⟩,26,true⟩,none⟩,
  ⟨⟨⟨855099154,3439853568⟩,19,true⟩,none⟩,
  ⟨⟨⟨2402253874,9663676416⟩,30,true⟩,none⟩]⟩

private def update8 : Patch := ⟨1544444027565,[⟨⟨⟨97714,110592⟩,12,false⟩,none⟩,
  ⟨⟨⟨100059058,113246208⟩,22,false⟩,none⟩,
  ⟨⟨⟨800472466,905969664⟩,25,false⟩,none⟩,
  ⟨⟨⟨533648242,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨8904178,10077696⟩,9,false⟩,none⟩,
  ⟨⟨⟨200118034,226492416⟩,23,false⟩,none⟩]⟩

private def update20 : Patch := ⟨202433405472807150,[⟨⟨⟨4572878770,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨36583030162,38654705664⟩,32,false⟩,none⟩,
  ⟨⟨⟨106676116002226,112717121716224⟩,34,true⟩,none⟩,
  ⟨⟨⟨17779352667058,18786186952704⟩,33,true⟩,none⟩,
  ⟨⟨⟨27437272498,28991029248⟩,30,true⟩,none⟩,
  ⟨⟨⟨18291512242,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨643060594,679477248⟩,23,false⟩,none⟩,
  ⟨⟨⟨2893773106,3057647616⟩,22,false⟩,none⟩,
  ⟨⟨⟨5926447329202,6262062317568⟩,33,true⟩,none⟩,
  ⟨⟨⟨120573874,127401984⟩,19,true⟩,none⟩]⟩

private def update28 : Patch := ⟨1501192617416726,[⟨⟨⟨502642,884736⟩,15,false⟩,none⟩,
  ⟨⟨⟨212050,373248⟩,9,false⟩,none⟩,
  ⟨⟨⟨8042194,14155776⟩,19,true⟩,none⟩,
  ⟨⟨⟨24705175474,43486543872⟩,29,false⟩,none⟩,
  ⟨⟨⟨3557545269490,6262062317568⟩,33,false⟩,none⟩,
  ⟨⟨⟨10672635806002,18786186952704⟩,33,true⟩,none⟩,
  ⟨⟨⟨81425746,143327232⟩,16,false⟩,none⟩,
  ⟨⟨⟨10980077554,19327352832⟩,31,true⟩,none⟩,
  ⟨⟨⟨16470114706,28991029248⟩,30,false⟩,none⟩,
  ⟨⟨⟨24705172018,43486543872⟩,29,true⟩,none⟩]⟩

private def update47 : Patch := ⟨1000722854233871,[⟨⟨⟨575794,2359296⟩,18,false⟩,none⟩,
  ⟨⟨⟨18867437362,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨71637301234,293534171136⟩,27,false⟩,none⟩,
  ⟨⟨⟨14150577970,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨4716855154,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨14150564722,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨56602396594,231928233984⟩,33,true⟩,none⟩,
  ⟨⟨⟨589608370,2415919104⟩,28,true⟩,none⟩,
  ⟨⟨⟨1151506,4718592⟩,19,false⟩,none⟩,
  ⟨⟨⟨41454226,169869312⟩,21,true⟩,none⟩]⟩

private def update122 : Patch := ⟨10675199116730064,[⟨⟨⟨31474,147456⟩,14,false⟩,none⟩,
  ⟨⟨⟨326325682,1528823808⟩,21,false⟩,none⟩,
  ⟨⟨⟨16501603186,77309411328⟩,33,true⟩,none⟩,
  ⟨⟨⟨64459378,301989888⟩,25,false⟩,none⟩,
  ⟨⟨⟨251794,1179648⟩,17,true⟩,none⟩,
  ⟨⟨⟨4125492082,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨33003936658,154618822656⟩,34,false⟩,none⟩,
  ⟨⟨⟨49505904946,231928233984⟩,33,false⟩,none⟩,
  ⟨⟨⟨13923535762,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨891106294546,4174708211712⟩,34,true⟩,none⟩,
  ⟨⟨⟨8250984370,38654705664⟩,32,true⟩,none⟩]⟩

private def update275 : Patch := ⟨11728115435774,[⟨⟨⟨14770,36864⟩,12,false⟩,none⟩,
  ⟨⟨⟨15124402,37748736⟩,22,false⟩,none⟩,
  ⟨⟨⟨120995218,301989888⟩,25,false⟩,none⟩]⟩

private def update277 : Patch := ⟨3002399019678107,[⟨⟨⟨72082,82944⟩,10,false⟩,none⟩,
  ⟨⟨⟨787327858,905969664⟩,25,false⟩,none⟩,
  ⟨⟨⟨630573490,725594112⟩,12,false⟩,none⟩,
  ⟨⟨⟨21257851762,24461180928⟩,25,false⟩,none⟩,
  ⟨⟨⟨573961997746,660451885056⟩,25,true⟩,none⟩,
  ⟨⟨⟨4723967026,5435817984⟩,26,true⟩,none⟩,
  ⟨⟨⟨98416018,113246208⟩,22,true⟩,none⟩,
  ⟨⟨⟨973108,1119744⟩,9,true⟩,some 0⟩,
  ⟨⟨⟨4100626,4718592⟩,19,false⟩,none⟩,
  ⟨⟨⟨147622546,169869312⟩,21,true⟩,none⟩]⟩

private def update278 : Patch := ⟨12652086887730673,[⟨⟨⟨14770,18432⟩,11,false⟩,none⟩,
  ⟨⟨⟨15124402,18874368⟩,21,false⟩,none⟩,
  ⟨⟨⟨120995218,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨11343250,14155776⟩,19,false⟩,none⟩,
  ⟨⟨⟨362984050,452984832⟩,24,true⟩,none⟩,
  ⟨⟨⟨408357298,509607936⟩,21,true⟩,none⟩,
  ⟨⟨⟨544476466,679477248⟩,23,false⟩,none⟩,
  ⟨⟨⟨2903874418,3623878656⟩,27,true⟩,none⟩,
  ⟨⟨⟨19601165746,24461180928⟩,25,true⟩,none⟩,
  ⟨⟨⟨17423258482,21743271936⟩,28,true⟩,none⟩,
  ⟨⟨⟨26134887826,32614907904⟩,27,true⟩,none⟩,
  ⟨⟨⟨3266860978,4076863488⟩,24,true⟩,none⟩]⟩

private def update284 : Patch := ⟨1266636371275640,[⟨⟨⟨116146,221184⟩,13,false⟩,none⟩,
  ⟨⟨⟨118933426,226492416⟩,23,false⟩,none⟩,
  ⟨⟨⟨12844810162,24461180928⟩,25,false⟩,none⟩,
  ⟨⟨⟨308275444018,587068342272⟩,28,false⟩,none⟩,
  ⟨⟨⟨34252827058,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨10583794,20155392⟩,10,false⟩,none⟩,
  ⟨⟨⟨237866770,452984832⟩,24,false⟩,none⟩]⟩

private def update285 : Patch := ⟨6787064691,[⟨⟨⟨42418,221184⟩,13,false⟩,none⟩,
  ⟨⟨⟨43435954,226492416⟩,23,false⟩,none⟩,
  ⟨⟨⟨347487634,1811939328⟩,26,false⟩,none⟩,
  ⟨⟨⟨231658354,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨3865330,20155392⟩,10,false⟩,none⟩,
  ⟨⟨⟨86871826,452984832⟩,24,false⟩,none⟩]⟩

private def update286 : Patch := ⟨868749382825,[⟨⟨⟨189874,221184⟩,13,false⟩,none⟩,
  ⟨⟨⟨194430898,226492416⟩,23,false⟩,none⟩,
  ⟨⟨⟨20998537138,24461180928⟩,25,false⟩,none⟩,
  ⟨⟨⟨503964891442,587068342272⟩,28,false⟩,none⟩,
  ⟨⟨⟨55996098994,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨17302258,20155392⟩,10,false⟩,none⟩,
  ⟨⟨⟨388861714,452984832⟩,24,false⟩,none⟩]⟩

private def update293 : Patch := ⟨1303076085197,[⟨⟨⟨79282,442368⟩,14,false⟩,none⟩,
  ⟨⟨⟨81184690,452984832⟩,24,false⟩,none⟩,
  ⟨⟨⟨649477522,3623878656⟩,27,false⟩,none⟩]⟩

private def update296 : Patch := ⟨393530467330449889842,[⟨⟨⟨117539218,301989888⟩,25,false⟩,none⟩,
  ⟨⟨⟨940313746,2415919104⟩,28,true⟩,none⟩,
  ⟨⟨⟨528926482,1358954496⟩,24,false⟩,none⟩,
  ⟨⟨⟨42843048850,110075314176⟩,24,false⟩,none⟩,
  ⟨⟨⟨16925648914,43486543872⟩,29,false⟩,none⟩,
  ⟨⟨⟨38082709684,97844723712⟩,27,false⟩,some 277⟩,
  ⟨⟨⟨96396858802,247669456896⟩,22,false⟩,none⟩,
  ⟨⟨⟨4231412146,10871635968⟩,27,true⟩,none⟩]⟩

private def update329 : Patch := ⟨3316668665097269763588,[⟨⟨⟨193269682,301989888⟩,25,false⟩,none⟩,
  ⟨⟨⟨2935283410,4586471424⟩,21,true⟩,none⟩,
  ⟨⟨⟨11741133682,18345885696⟩,23,true⟩,none⟩,
  ⟨⟨⟨9276945202,14495514624⟩,29,true⟩,none⟩,
  ⟨⟨⟨125238760948,195689447424⟩,28,true⟩,some 278⟩,
  ⟨⟨⟨31309688242,48922361856⟩,26,true⟩,none⟩,
  ⟨⟨⟨489213874,764411904⟩,20,true⟩,none⟩]⟩

private def update345 : Patch := ⟨1180591272471660003317,[⟨⟨⟨982794034,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨53070878098,65229815808⟩,28,true⟩,none⟩,
  ⟨⟨⟨26535440692,32614907904⟩,27,false⟩,some 3⟩,
  ⟨⟨⟨477637932466,587068342272⟩,28,true⟩,none⟩,
  ⟨⟨⟨1105643314,1358954496⟩,24,false⟩,none⟩,
  ⟨⟨⟨318425274676,391378894848⟩,29,true⟩,some 284⟩]⟩

private def update355 : Patch := ⟨455471184158012366,[⟨⟨⟨98897842,301989888⟩,25,false⟩,none⟩,
  ⟨⟨⟨48064353202,146767085568⟩,26,false⟩,none⟩,
  ⟨⟨⟨791182738,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨16021450162,48922361856⟩,26,true⟩,none⟩,
  ⟨⟨⟨6008043826,18345885696⟩,23,true⟩,none⟩,
  ⟨⟨⟨356434228,1088391168⟩,11,false⟩,some 286⟩,
  ⟨⟨⟨1582365394,4831838208⟩,29,true⟩,none⟩,
  ⟨⟨⟨250335154,764411904⟩,20,true⟩,none⟩]⟩

private def update379 : Patch := ⟨341606121421733215,[⟨⟨⟨813552562,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨7321972852,21743271936⟩,28,false⟩,some 275⟩,
  ⟨⟨⟨4881315250,14495514624⟩,29,true⟩,none⟩,
  ⟨⟨⟨21965919634,65229815808⟩,28,true⟩,none⟩,
  ⟨⟨⟨14300722,42467328⟩,19,false⟩,none⟩]⟩

private def update385 : Patch := ⟨1821900649255264357,[⟨⟨⟨16055218,18874368⟩,21,false⟩,none⟩,
  ⟨⟨⟨2055066994,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨332920853362,391378894848⟩,29,true⟩,none⟩,
  ⟨⟨⟨411477490,483729408⟩,13,false⟩,none⟩,
  ⟨⟨⟨374535955378,440301256704⟩,26,true⟩,none⟩,
  ⟨⟨⟨4389093172,5159780352⟩,18,false⟩,some 1⟩,
  ⟨⟨⟨421352944498,495338913792⟩,23,false⟩,none⟩,
  ⟨⟨⟨5399407558450,6347497291776⟩,14,false⟩,none⟩,
  ⟨⟨⟨68259177035218,80244904034304⟩,24,false⟩,none⟩,
  ⟨⟨⟨749071901620,880602513408⟩,27,true⟩,some 8⟩]⟩

private def update406 : Patch := ⟨1366425467588348255,[⟨⟨⟨28828594,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨760114,3981312⟩,14,false⟩,none⟩,
  ⟨⟨⟨345923506,1811939328⟩,26,false⟩,none⟩,
  ⟨⟨⟨2767388050,14495514624⟩,29,false⟩,none⟩,
  ⟨⟨⟨2075540914,10871635968⟩,27,false⟩,none⟩,
  ⟨⟨⟨224158423348,1174136684544⟩,29,true⟩,some 286⟩]⟩

private def update461 : Patch := ⟨221360928884514619392,[⟨⟨⟨687330226,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨187898910130,330225942528⟩,24,false⟩,none⟩,
  ⟨⟨⟨3092986162,5435817984⟩,26,true⟩,none⟩,
  ⟨⟨⟨7645618,13436928⟩,11,false⟩,none⟩,
  ⟨⟨⟨343664434,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨37115758900,65229815808⟩,28,false⟩,some 0⟩,
  ⟨⟨⟨222694553458,391378894848⟩,29,true⟩,none⟩,
  ⟨⟨⟨111347277202,195689447424⟩,28,true⟩,none⟩,
  ⟨⟨⟨13918409650,24461180928⟩,25,true⟩,none⟩]⟩

private def update479 : Patch := ⟨151825054104605363,[⟨⟨⟨162514,497664⟩,11,false⟩,none⟩,
  ⟨⟨⟨1577853874,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨110942866,339738624⟩,22,true⟩,none⟩,
  ⟨⟨⟨62405362,191102976⟩,18,false⟩,none⟩,
  ⟨⟨⟨31951545652,97844723712⟩,27,true⟩,some 285⟩,
  ⟨⟨⟨13867858,42467328⟩,19,true⟩,none⟩,
  ⟨⟨⟨49307698,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨127805554738,391378894848⟩,29,false⟩,none⟩,
  ⟨⟨⟨2588062483378,7925422620672⟩,27,true⟩,none⟩,
  ⟨⟨⟨17059982194,52242776064⟩,15,true⟩,none⟩,
  ⟨⟨⟨394461586,1207959552⟩,27,true⟩,none⟩]⟩

private def update508 : Patch := ⟨4835703278458516698824704,[⟨⟨⟨60274,442368⟩,14,false⟩,none⟩,
  ⟨⟨⟨25426,186624⟩,8,false⟩,none⟩,
  ⟨⟨⟨964306,7077888⟩,18,true⟩,none⟩,
  ⟨⟨⟨2961903538,21743271936⟩,28,false⟩,none⟩,
  ⟨⟨⟨179935640308,1320903770112⟩,26,false⟩,some 355⟩,
  ⟨⟨⟨1152888414130,8463329722368⟩,16,true⟩,none⟩,
  ⟨⟨⟨719742561202,5283615080448⟩,28,true⟩,none⟩,
  ⟨⟨⟨9762130,71663616⟩,15,false⟩,none⟩,
  ⟨⟨⟨1316401138,9663676416⟩,30,true⟩,none⟩,
  ⟨⟨⟨1974600082,14495514624⟩,29,false⟩,none⟩,
  ⟨⟨⟨2961900082,21743271936⟩,28,true⟩,none⟩]⟩

private def update530 : Patch := ⟨5337344473031214,[⟨⟨⟨1903474,2654208⟩,15,false⟩,none⟩,
  ⟨⟨⟨803026,1119744⟩,9,false⟩,none⟩,
  ⟨⟨⟨1949152114,2717908992⟩,25,true⟩,none⟩,
  ⟨⟨⟨365466034,509607936⟩,21,true⟩,none⟩,
  ⟨⟨⟨27071506,37748736⟩,22,false⟩,none⟩,
  ⟨⟨⟨187118227378,260919263232⟩,30,false⟩,none⟩,
  ⟨⟨⟨3465152434,4831838208⟩,29,true⟩,none⟩,
  ⟨⟨⟨1299428722,1811939328⟩,26,false⟩,none⟩,
  ⟨⟨⟨7796572498,10871635968⟩,27,true⟩,none⟩,
  ⟨⟨⟨15156536966002,21134460321792⟩,30,false⟩,none⟩,
  ⟨⟨⟨15156536965426,21134460321792⟩,30,false⟩,none⟩,
  ⟨⟨⟨31186290034,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨31186290322,43486543872⟩,29,true⟩,none⟩]⟩

private def update534 : Patch := ⟨27670110510285492602,[⟨⟨⟨144658,294912⟩,15,false⟩,none⟩,
  ⟨⟨⟨9258130,18874368⟩,21,true⟩,none⟩,
  ⟨⟨⟨1157266,2359296⟩,18,true⟩,none⟩,
  ⟨⟨⟨15998221108,32614907904⟩,27,false⟩,some 284⟩,
  ⟨⟨⟨161981988724,330225942528⟩,24,true⟩,some 275⟩,
  ⟨⟨⟨287967979954,587068342272⟩,28,false⟩,none⟩,
  ⟨⟨⟨444395026,905969664⟩,25,false⟩,none⟩,
  ⟨⟨⟨2370106162,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨287967906226,587068342272⟩,28,false⟩,none⟩,
  ⟨⟨⟨7999108498,16307453952⟩,26,true⟩,none⟩,
  ⟨⟨⟨4629106,9437184⟩,20,true⟩,none⟩]⟩

private def update553 : Patch := ⟨10675133261925841,[⟨⟨⟨319763890,452984832⟩,24,false⟩,none⟩,
  ⟨⟨⟨34534500850,48922361856⟩,26,false⟩,none⟩,
  ⟨⟨⟨27286519186,38654705664⟩,32,false⟩,none⟩,
  ⟨⟨⟨3410814898,4831838208⟩,29,true⟩,none⟩,
  ⟨⟨⟨119911474,169869312⟩,21,true⟩,none⟩,
  ⟨⟨⟨13643265970,19327352832⟩,31,true⟩,none⟩,
  ⟨⟨⟨8633637298,12230590464⟩,24,false⟩,none⟩,
  ⟨⟨⟨7284631474,10319560704⟩,19,true⟩,none⟩,
  ⟨⟨⟨479646514,679477248⟩,23,true⟩,none⟩,
  ⟨⟨⟨2558099314,3623878656⟩,27,false⟩,none⟩,
  ⟨⟨⟨46045787698,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨3410799058,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨119910898,169869312⟩,21,false⟩,none⟩,
  ⟨⟨⟨1438930738,2038431744⟩,23,false⟩,none⟩,
  ⟨⟨⟨414412052788,587068342272⟩,28,true⟩,some 285⟩]⟩

private def update554 : Patch := ⟨889585852490354,[⟨⟨⟨41848372,254803968⟩,20,false⟩,some 293⟩,
  ⟨⟨⟨4761414802,28991029248⟩,30,false⟩,none⟩,
  ⟨⟨⟨42852734002,260919263232⟩,30,true⟩,none⟩,
  ⟨⟨⟨4628095286194,28179280429056⟩,32,true⟩,none⟩,
  ⟨⟨⟨4017443698,24461180928⟩,25,false⟩,none⟩,
  ⟨⟨⟨1162450,7077888⟩,18,false⟩,none⟩,
  ⟨⟨⟨13949362,84934656⟩,20,false⟩,none⟩,
  ⟨⟨⟨11769778,71663616⟩,15,true⟩,none⟩,
  ⟨⟨⟨793553842,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨42851908018,260919263232⟩,30,true⟩,none⟩,
  ⟨⟨⟨85703816242,521838526464⟩,31,true⟩,none⟩,
  ⟨⟨⟨4017366514,24461180928⟩,25,true⟩,none⟩,
  ⟨⟨⟨13558612114,82556485632⟩,22,true⟩,none⟩,
  ⟨⟨⟨9522646642,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨396776242,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨198388018,1207959552⟩,27,false⟩,none⟩]⟩

private def update567 : Patch := ⟨4835703278458516698824704,[⟨⟨⟨2530424242,3623878656⟩,27,false⟩,none⟩,
  ⟨⟨⟨153723273778,220150628352⟩,25,false⟩,none⟩,
  ⟨⟨⟨29514868561972,42268920643584⟩,31,false⟩,some 0⟩,
  ⟨⟨⟨8540181874,12230590464⟩,24,true⟩,none⟩,
  ⟨⟨⟨177920434,254803968⟩,20,false⟩,none⟩,
  ⟨⟨⟨150120370,214990848⟩,15,true⟩,none⟩,
  ⟨⟨⟨3373895602,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨614892484018,880602513408⟩,27,false⟩,none⟩,
  ⟨⟨⟨30365060914,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨40486745746,57982058496⟩,31,false⟩,none⟩,
  ⟨⟨⟨12810259378,18345885696⟩,23,true⟩,none⟩,
  ⟨⟨⟨421736914,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨9607694068,13759414272⟩,21,false⟩,some 296⟩,
  ⟨⟨⟨5060842354,7247757312⟩,28,false⟩,none⟩,
  ⟨⟨⟨45547581556,65229815808⟩,28,true⟩,some 16⟩]⟩

private def update619 : Patch := ⟨1267650600228229401496703205376,[⟨⟨⟨362386,419904⟩,6,false⟩,none⟩,
  ⟨⟨⟨18764892082,21743271936⟩,28,false⟩,none⟩,
  ⟨⟨⟨24319300138804,28179280429056⟩,32,false⟩,some 286⟩,
  ⟨⟨⟨47498633074,55037657088⟩,23,true⟩,none⟩,
  ⟨⟨⟨4169975698,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨31665753010,36691771392⟩,24,true⟩,none⟩,
  ⟨⟨⟨37529780626,43486543872⟩,29,false⟩,none⟩,
  ⟨⟨⟨738698672091700,855945643032576⟩,29,false⟩,some 329⟩,
  ⟨⟨⟨738698672089396,855945643032576⟩,29,true⟩,some 0⟩,
  ⟨⟨⟨6839802519346,7925422620672⟩,27,true⟩,none⟩,
  ⟨⟨⟨4691222578,5435817984⟩,26,true⟩,none⟩,
  ⟨⟨⟨2345611186,2717908992⟩,25,false⟩,none⟩,
  ⟨⟨⟨3039912139060,3522410053632⟩,29,true⟩,some 285⟩]⟩

private def update634 : Patch := ⟨2798431366427830215107,[⟨⟨⟨1772434,9437184⟩,20,false⟩,none⟩,
  ⟨⟨⟨49004288308,260919263232⟩,30,true⟩,some 47⟩,
  ⟨⟨⟨28358578,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨17945650,95551488⟩,17,false⟩,none⟩,
  ⟨⟨⟨453736882,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨14179186,75497472⟩,23,false⟩,none⟩,
  ⟨⟨⟨63803314,339738624⟩,22,false⟩,none⟩,
  ⟨⟨⟨4083398578,21743271936⟩,28,false⟩,none⟩,
  ⟨⟨⟨363378610,1934917632⟩,15,true⟩,none⟩,
  ⟨⟨⟨861342130,4586471424⟩,21,true⟩,none⟩,
  ⟨⟨⟨907422130,4831838208⟩,29,true⟩,none⟩,
  ⟨⟨⟨31008329650,165112971264⟩,23,false⟩,none⟩,
  ⟨⟨⟨294004902322,1565515579392⟩,31,false⟩,none⟩,
  ⟨⟨⟨4593826612,24461180928⟩,25,true⟩,some 553⟩]⟩

private def update636 : Patch := ⟨2417851639229258349412352,[⟨⟨⟨13797298,18874368⟩,21,false⟩,none⟩,
  ⟨⟨⟨110378386,150994944⟩,24,false⟩,none⟩,
  ⟨⟨⟨71525345140,97844723712⟩,27,false⟩,some 375⟩,
  ⟨⟨⟨17380658869714,23776267862016⟩,27,false⟩,none⟩,
  ⟨⟨⟨30898949101876,42268920643584⟩,31,true⟩,some 286⟩,
  ⟨⟨⟨5298173650,7247757312⟩,28,false⟩,none⟩,
  ⟨⟨⟨139697938,191102976⟩,18,true⟩,none⟩,
  ⟨⟨⟨3532115890,4831838208⟩,29,true⟩,none⟩]⟩

private def update646 : Patch := ⟨2417851639229258349412352,[⟨⟨⟨4333078450,14495514624⟩,29,false⟩,none⟩,
  ⟨⟨⟨12635256776500,42268920643584⟩,31,true⟩,some 530⟩,
  ⟨⟨⟨8226078580,27518828544⟩,22,false⟩,some 414⟩,
  ⟨⟨⟨1403917406002,4696546738176⟩,31,false⟩,none⟩,
  ⟨⟨⟨1403917406578,4696546738176⟩,31,true⟩,none⟩,
  ⟨⟨⟨541634482,1811939328⟩,26,false⟩,none⟩,
  ⟨⟨⟨264466,884736⟩,15,false⟩,none⟩,
  ⟨⟨⟨5355442,17915904⟩,13,true⟩,none⟩,
  ⟨⟨⟨101552050,339738624⟩,22,false⟩,none⟩,
  ⟨⟨⟨180536626,603979776⟩,26,true⟩,none⟩,
  ⟨⟨⟨175481663410,587068342272⟩,28,true⟩,none⟩,
  ⟨⟨⟨4332880594,14495514624⟩,29,true⟩,none⟩]⟩

private def update650 : Patch := ⟨2417851639229258349412352,[⟨⟨⟨1899442,2359296⟩,18,false⟩,none⟩,
  ⟨⟨⟨972510130,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨7780081042,9663676416⟩,30,false⟩,none⟩,
  ⟨⟨⟨236319962356,293534171136⟩,27,true⟩,some 384⟩,
  ⟨⟨⟨438123700,544195584⟩,10,false⟩,some 8⟩,
  ⟨⟨⟨5835060658,7247757312⟩,28,true⟩,none⟩,
  ⟨⟨⟨11670115762,14495514624⟩,29,false⟩,none⟩,
  ⟨⟨⟨2077029874,2579890176⟩,17,false⟩,none⟩,
  ⟨⟨⟨531719647732,660451885056⟩,25,true⟩,some 379⟩,
  ⟨⟨⟨23340231442,28991029248⟩,30,true⟩,none⟩,
  ⟨⟨⟨46680464818,57982058496⟩,31,true⟩,none⟩]⟩

private def update659 : Patch := ⟨1865621938293972322443,[⟨⟨⟨39712114,75497472⟩,23,false⟩,none⟩,
  ⟨⟨⟨30498904882,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨205867608436,391378894848⟩,29,true⟩,some 554⟩,
  ⟨⟨⟨5083150834,9663676416⟩,30,true⟩,none⟩,
  ⟨⟨⟨635393458,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨2792242,5308416⟩,16,false⟩,none⟩,
  ⟨⟨⟨2541561778,4831838208⟩,29,true⟩,none⟩,
  ⟨⟨⟨34311128050,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨22874085298,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨10166175154,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨1852785427762,3522410053632⟩,29,true⟩,none⟩,
  ⟨⟨⟨2084383606258,3962711310336⟩,26,true⟩,none⟩,
  ⟨⟨⟨45747788338,86973087744⟩,30,true⟩,none⟩]⟩

private def update660 : Patch := ⟨28334198818275655172147,[⟨⟨⟨2344523698,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨5127473336914,5283615080448⟩,28,false⟩,none⟩,
  ⟨⟨⟨3418315557940,3522410053632⟩,29,true⟩,some 28⟩,
  ⟨⟨⟨1519251359122,1565515579392⟩,31,true⟩,none⟩,
  ⟨⟨⟨879196402,905969664⟩,25,true⟩,none⟩,
  ⟨⟨⟨92727730,95551488⟩,17,true⟩,none⟩,
  ⟨⟨⟨63302157298,65229815808⟩,28,false⟩,none⟩,
  ⟨⟨⟨42201438130,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨18756113266,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨586128466,603979776⟩,26,true⟩,none⟩,
  ⟨⟨⟨4557735038386,4696546738176⟩,31,true⟩,none⟩,
  ⟨⟨⟨120174654322,123834728448⟩,21,false⟩,none⟩,
  ⟨⟨⟨28134166834,28991029248⟩,30,true⟩,none⟩]⟩

private def update671 : Patch := ⟨4835703278458516698824704,[⟨⟨⟨111226420,509607936⟩,21,false⟩,some 48⟩,
  ⟨⟨⟨24024906802,110075314176⟩,24,true⟩,none⟩,
  ⟨⟨⟨64066416436,293534171136⟩,27,false⟩,some 553⟩,
  ⟨⟨⟨6327547282,28991029248⟩,30,true⟩,none⟩,
  ⟨⟨⟨527295538,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨12655093042,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨217234,995328⟩,12,false⟩,none⟩,
  ⟨⟨⟨1581798322,7247757312⟩,28,false⟩,none⟩,
  ⟨⟨⟨64062832564,293534171136⟩,27,false⟩,some 1⟩,
  ⟨⟨⟨162159044914,743008370688⟩,22,true⟩,none⟩,
  ⟨⟨⟨9490789810,43486543872⟩,29,true⟩,none⟩]⟩

private def update693 : Patch := ⟨2417851639229258349412352,[⟨⟨⟨604506034,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨4836048274,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨36723742354,146767085568⟩,26,false⟩,none⟩,
  ⟨⟨⟨10576437798322,42268920643584⟩,31,true⟩,none⟩,
  ⟨⟨⟨4590467794,18345885696⟩,23,true⟩,none⟩,
  ⟨⟨⟨3060311860,12230590464⟩,24,true⟩,some 461⟩,
  ⟨⟨⟨286904242,1146617856⟩,19,true⟩,none⟩]⟩

private def update734 : Patch := ⟨77371252455336267181195264,[⟨⟨⟨116155190836,260919263232⟩,30,false⟩,some 0⟩,
  ⟨⟨⟨84677134119634,190210142896128⟩,30,false⟩,none⟩,
  ⟨⟨⟨120565685103922,270826551115776⟩,21,false⟩,none⟩,
  ⟨⟨⟨26792374467538,60183678025728⟩,22,true⟩,none⟩,
  ⟨⟨⟨95261775884596,213986410758144⟩,27,true⟩,some 3⟩,
  ⟨⟨⟨254031402359026,570630428688384⟩,30,false⟩,none⟩,
  ⟨⟨⟨127015701179572,285315214344192⟩,29,true⟩,some 317⟩,
  ⟨⟨⟨254031402360178,570630428688384⟩,30,true⟩,none⟩,
  ⟨⟨⟨190523551770100,427972821516288⟩,28,true⟩,some 20⟩,
  ⟨⟨⟨2090793435058,4696546738176⟩,31,true⟩,none⟩,
  ⟨⟨⟨1075511026,2415919104⟩,28,true⟩,none⟩,
  ⟨⟨⟨25207282,56623104⟩,21,false⟩,none⟩]⟩

private def update758 : Patch := ⟨2417851639229258349412352,[⟨⟨⟨369852274,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨4438227250,7247757312⟩,28,false⟩,none⟩,
  ⟨⟨⟨739704466,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨5917635730,9663676416⟩,30,true⟩,none⟩,
  ⟨⟨⟨539244565426,880602513408⟩,27,false⟩,none⟩,
  ⟨⟨⟨35505814834,57982058496⟩,31,false⟩,none⟩,
  ⟨⟨⟨131651506,214990848⟩,15,true⟩,none⟩,
  ⟨⟨⟨59915994292,97844723712⟩,27,false⟩,some 534⟩,
  ⟨⟨⟨33702746770,55037657088⟩,23,false⟩,none⟩,
  ⟨⟨⟨159775978996,260919263232⟩,30,false⟩,some 5⟩,
  ⟨⟨⟨19412781544882,31701690482688⟩,29,false⟩,none⟩,
  ⟨⟨⟨479327939380,782757789696⟩,30,true⟩,some 3⟩]⟩

private def update808 : Patch := ⟨77371252455336267181195264,[⟨⟨⟨2056097332,4076863488⟩,24,false⟩,some 48⟩,
  ⟨⟨⟨105391051570,208971104256⟩,17,true⟩,none⟩,
  ⟨⟨⟨23982319308916,47552535724032⟩,28,false⟩,some 385⟩,
  ⟨⟨⟨1776468096946,3522410053632⟩,29,true⟩,none⟩,
  ⟨⟨⟨685365778,1358954496⟩,24,true⟩,none⟩,
  ⟨⟨⟨65795116402,130459631616⟩,29,true⟩,none⟩,
  ⟨⟨⟨1542073042,3057647616⟩,22,true⟩,none⟩]⟩

private def update914 : Patch := ⟨154742504910672534362390528,[⟨⟨⟨300813202,301989888⟩,25,false⟩,none⟩,
  ⟨⟨⟨43317101458,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨97463478196,97844723712⟩,27,false⟩,some 3⟩,
  ⟨⟨⟨86634202834,86973087744⟩,30,true⟩,none⟩,
  ⟨⟨⟨86634202546,86973087744⟩,30,false⟩,none⟩,
  ⟨⟨⟨507622258,509607936⟩,21,false⟩,none⟩,
  ⟨⟨⟨601626034,603979776⟩,26,false⟩,none⟩,
  ⟨⟨⟨146195130484,146767085568⟩,26,false⟩,some 345⟩,
  ⟨⟨⟨2030487922,2038431744⟩,23,true⟩,none⟩,
  ⟨⟨⟨451219474,452984832⟩,24,false⟩,none⟩]⟩

private def update955 : Patch := ⟨154742504910672534362390528,[⟨⟨⟨2297989522,2415919104⟩,28,false⟩,none⟩,
  ⟨⟨⟨55151748658,57982058496⟩,31,true⟩,none⟩,
  ⟨⟨⟨363549106,382205952⟩,19,true⟩,none⟩,
  ⟨⟨⟨18383915314,19327352832⟩,31,false⟩,none⟩,
  ⟨⟨⟨969464242,1019215872⟩,22,false⟩,none⟩,
  ⟨⟨⟨817985458,859963392⟩,17,true⟩,none⟩,
  ⟨⟨⟨73535643442,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨279205646194,293534171136⟩,27,false⟩,none⟩,
  ⟨⟨⟨482467356624052,507227047723008⟩,33,false⟩,some 406⟩,
  ⟨⟨⟨54338865168178,57127475625984⟩,14,true⟩,none⟩,
  ⟨⟨⟨4467290338450,4696546738176⟩,31,false⟩,none⟩,
  ⟨⟨⟨165455197714,173946175488⟩,31,true⟩,none⟩]⟩

private def update961 : Patch := ⟨2475880078570760549798248448,[⟨⟨⟨4718683954,4831838208⟩,29,false⟩,none⟩,
  ⟨⟨⟨18346243220596,18786186952704⟩,33,false⟩,some 654⟩,
  ⟨⟨⟨191106700210,195689447424⟩,28,true⟩,none⟩,
  ⟨⟨⟨339745246066,347892350976⟩,32,true⟩,none⟩,
  ⟨⟨⟨286660057204,293534171136⟩,27,true⟩,some 660⟩]⟩

private def update972 : Patch := ⟨1267650600228229401496703205376,[⟨⟨⟨49918547890,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨27292966059826,42268920643584⟩,31,false⟩,none⟩,
  ⟨⟨⟨30704586817330,47552535724032⟩,28,true⟩,none⟩,
  ⟨⟨⟨12130207129522,18786186952704⟩,33,false⟩,none⟩,
  ⟨⟨⟨2947640332528756,4565043429507072⟩,33,false⟩,some 659⟩,
  ⟨⟨⟨54585932083858,84537841287168⟩,32,true⟩,none⟩]⟩

private def update984 : Patch := ⟨4835703278458516698824704,[⟨⟨⟨3317554,37748736⟩,22,false⟩,none⟩,
  ⟨⟨⟨955455922,10871635968⟩,27,false⟩,none⟩,
  ⟨⟨⟨6794352946,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨849289618,9663676416⟩,30,false⟩,none⟩,
  ⟨⟨⟨11465409844,130459631616⟩,29,true⟩,some 0⟩,
  ⟨⟨⟨1273934386,14495514624⟩,29,true⟩,none⟩,
  ⟨⟨⟨6794312626,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨159241618,1811939328⟩,26,false⟩,none⟩,
  ⟨⟨⟨85024756,967458816⟩,14,false⟩,some 634⟩,
  ⟨⟨⟨619131383668,7044820107264⟩,30,true⟩,some 2⟩,
  ⟨⟨⟨318482866,3623878656⟩,27,false⟩,none⟩,
  ⟨⟨⟨268719922,3057647616⟩,22,false⟩,none⟩,
  ⟨⟨⟨77391337780,880602513408⟩,27,true⟩,some 286⟩]⟩

private def update1038 : Patch := ⟨4835703278458516698824704,[⟨⟨⟨34699425202,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨87832920052,195689447424⟩,28,false⟩,some 495⟩,
  ⟨⟨⟨37943821463284,84537841287168⟩,32,true⟩,some 122⟩,
  ⟨⟨⟨1778616631090,3962711310336⟩,26,true⟩,none⟩,
  ⟨⟨⟨542178514,1207959552⟩,27,false⟩,none⟩,
  ⟨⟨⟨702663354676,1565515579392⟩,31,true⟩,some 286⟩,
  ⟨⟨⟨2058584050,4586471424⟩,21,false⟩,none⟩,
  ⟨⟨⟨14638819762,32614907904⟩,27,false⟩,none⟩,
  ⟨⟨⟨8674856434,19327352832⟩,31,true⟩,none⟩,
  ⟨⟨⟨7319410804,16307453952⟩,26,true⟩,some 30⟩]⟩

private def update1044 : Patch := ⟨1267650600228229401496703205376,[⟨⟨⟨9874,139968⟩,6,false⟩,none⟩,
  ⟨⟨⟨1022562226,14495514624⟩,29,false⟩,none⟩,
  ⟨⟨⟨3067686802,43486543872⟩,29,true⟩,none⟩,
  ⟨⟨⟨5453665426,77309411328⟩,33,false⟩,none⟩,
  ⟨⟨⟨3370258,47775744⟩,16,false⟩,none⟩,
  ⟨⟨⟨26962066,382205952⟩,19,true⟩,none⟩,
  ⟨⟨⟨8180476786,115964116992⟩,32,false⟩,none⟩,
  ⟨⟨⟨2726822962,38654705664⟩,32,false⟩,none⟩,
  ⟨⟨⟨147248438194,2087354105856⟩,33,false⟩,none⟩,
  ⟨⟨⟨2045116018,28991029248⟩,30,false⟩,none⟩,
  ⟨⟨⟨63909874,905969664⟩,25,true⟩,none⟩,
  ⟨⟨⟨147248373682,2087354105856⟩,33,false⟩,none⟩,
  ⟨⟨⟨35781354859636,507227047723008⟩,33,false⟩,some 659⟩,
  ⟨⟨⟨662617682578,9393093476352⟩,32,true⟩,none⟩]⟩

private def update1057 : Patch := ⟨77371252455336267181195264,[⟨⟨⟨164473572916,260919263232⟩,30,false⟩,some 280⟩,
  ⟨⟨⟨359703703967860,570630428688384⟩,30,false⟩,some 479⟩,
  ⟨⟨⟨8881572937330,14089640214528⟩,31,false⟩,none⟩,
  ⟨⟨⟨17763145871860,28179280429056⟩,32,true⟩,some 6⟩,
  ⟨⟨⟨1973682874162,3131031158784⟩,32,false⟩,none⟩,
  ⟨⟨⟨123355179442,195689447424⟩,28,false⟩,none⟩,
  ⟨⟨⟨5139799156,8153726976⟩,25,true⟩,some 275⟩,
  ⟨⟨⟨61677590644,97844723712⟩,27,true⟩,some 291⟩]⟩

private def block0 : Array (Option Patch) := #[
  some update0,some update1,none,none,none,none,none,none,
  some update8,none,none,none,none,none,none,none,
  none,none,none,none,some update20,none,none,none,
  none,none,none,none,some update28,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,some update47]

private def block1 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block2 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,some update122,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block3 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block4 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block5 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,some update275,none,some update277,some update278,none,
  none,none,none,none,some update284,some update285,some update286,none]

private def block6 : Array (Option Patch) := #[
  none,none,none,none,none,some update293,none,none,
  some update296,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,some update329,none,none,none,none,none,none]

private def block7 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,some update345,none,none,none,none,none,none,
  none,none,none,some update355,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,some update379,none,none,none,none]

private def block8 : Array (Option Patch) := #[
  none,some update385,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,some update406,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block9 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,some update461,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,some update479]

private def block10 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,some update508,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block11 : Array (Option Patch) := #[
  none,none,some update530,none,none,none,some update534,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,some update553,some update554,none,none,none,none,none,
  none,none,none,none,none,none,none,some update567,
  none,none,none,none,none,none,none,none]

private def block12 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,some update619,none,none,none,none]

private def block13 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,some update634,none,some update636,none,none,none,
  none,none,none,none,none,none,some update646,none,
  none,none,some update650,none,none,none,none,none,
  none,none,none,some update659,some update660,none,none,none,
  none,none,none,none,none,none,none,some update671]

private def block14 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,some update693,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block15 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,some update734,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,some update758,none,
  none,none,none,none,none,none,none,none]

private def block16 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  some update808,none,none,none,none,none,none,none]

private def block17 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block18 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block19 : Array (Option Patch) := #[
  none,none,some update914,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,some update955,none,none,none,none]

private def block20 : Array (Option Patch) := #[
  none,some update961,none,none,none,none,none,none,
  none,none,none,none,some update972,none,none,none,
  none,none,none,none,none,none,none,none,
  some update984,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none]

private def block21 : Array (Option Patch) := #[
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,none,none,
  none,none,none,none,none,none,some update1038,none,
  none,none,none,none,some update1044,none,none,none,
  none,none,none,none,none,none,none,none]

private def block22 : Array (Option Patch) := #[
  none,some update1057,none]

def patches := #[block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22]

def slot (i : ℕ) := (patches.getD (i/48) #[]).getD (i%48) none

def tariff (i : ℕ) (n : Node) : ℕ :=
  match slot i with
  | none => 2^32*n.fee
  | some p => p.cost

def rate (r : ℕ) : ℕ := 2^(digits.getD r 100)

def primitive (f : Form) : ℕ :=
  if Avoids f.constant f.slope 9216 2674 then 1 else 2^32

/-- The source and its linear coefficient are both charged. -/
def Fits (f g : Form) (cost fee : ℕ) : Prop :=
  cost*g.constant ≤ fee*f.constant ∧ cost*g.slope ≤ fee*f.slope

instance (f g : Form) (cost fee : ℕ) : Decidable (Fits f g cost fee) := by
  unfold Fits
  infer_instance

def Ref (i : ℕ) (f : Form) (fee : ℕ) (e : Edge) : Prop :=
  match e.ref with
  | none =>
    Safe e.gate.form ∧ e.gate.form.constant%288=82 ∧ e.gate.form.slope%288=0 ∧
    Fits f e.gate.form (primitive e.gate.form) fee
  | some j =>
    match headers[j]? with
    | none => False
    | some m => j < i ∧ Rebases m.source e.gate.form ∧
      Fits f e.gate.form (tariff j m) fee

instance (i : ℕ) (f : Form) (fee : ℕ) (e : Edge) : Decidable (Ref i f fee e) := by
  unfold Ref
  split
  · infer_instance
  · split
    · infer_instance
    · unfold Rebases
      infer_instance

def Allowed (i : ℕ) (f : Form) (fee : ℕ) (e : Edge) : Prop :=
  0 < e.gate.form.constant ∧ 2^e.gate.clocks ∣ e.gate.form.slope ∧ Ref i f fee e

instance (i : ℕ) (f : Form) (fee : ℕ) (e : Edge) : Decidable (Allowed i f fee e) := by
  unfold Allowed
  infer_instance

def Local (i : ℕ) (n : Node) : Prop :=
  match slot i with
  | none => True
  | some p => 2^n.clock ∣ n.source.slope ∧
    p.trace.all (fun e => decide (Allowed i n.source p.cost e))=true ∧
    connects (endpoint n.source n.clock) (p.trace.map Edge.gate)
      (endpoint (upper n.source) n.clock)=true

instance (i : ℕ) (n : Node) : Decidable (Local i n) := by
  unfold Local
  split <;> infer_instance

def Account (i : ℕ) (n : Node) : Prop :=
  Local i n ∧ (tariff i n ≤ 2^81 ∨ (List.range 16).all (fun r =>
    decide (tariff i n ≤ rate r ∨ Avoids n.seed n.period 16 r))=true)

instance (i : ℕ) (n : Node) : Decidable (Account i n) := by
  unfold Account
  infer_instance

def inspect (i : ℕ) :=
  match headers[i]? with
  | none => false
  | some n => decide (Account i n)

def group (q : ℕ) :=
  (List.range 48).all fun k => decide (q*48+k ≥ 1059) || inspect (q*48+k)

private theorem part0 : group 0=true := by decide +kernel
private theorem part1 : group 1=true := by decide +kernel
private theorem part2 : group 2=true := by decide +kernel
private theorem part3 : group 3=true := by decide +kernel
private theorem part4 : group 4=true := by decide +kernel
private theorem part5 : group 5=true := by decide +kernel
private theorem part6 : group 6=true := by decide +kernel
private theorem part7 : group 7=true := by decide +kernel
private theorem part8 : group 8=true := by decide +kernel
private theorem part9 : group 9=true := by decide +kernel
private theorem part10 : group 10=true := by decide +kernel
private theorem part11 : group 11=true := by decide +kernel
private theorem part12 : group 12=true := by decide +kernel
private theorem part13 : group 13=true := by decide +kernel
private theorem part14 : group 14=true := by decide +kernel
private theorem part15 : group 15=true := by decide +kernel
private theorem part16 : group 16=true := by decide +kernel
private theorem part17 : group 17=true := by decide +kernel
private theorem part18 : group 18=true := by decide +kernel
private theorem part19 : group 19=true := by decide +kernel
private theorem part20 : group 20=true := by decide +kernel
private theorem part21 : group 21=true := by decide +kernel
private theorem part22 : group 22=true := by decide +kernel

theorem audited (q : Fin 23) : group q.val=true := by
  fin_cases q
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22

theorem count : headers.size=1059 := by decide +kernel

theorem floor {r : ℕ} (le : r < 16) : 2^81 ≤ rate r := by
  have every : ∀ i : Fin 16, 2^81 ≤ rate i.val := by decide +kernel
  exact every ⟨r,le⟩

theorem account (h : headers[i]?=some n) : Account i n := by
  have le : i < headers.size := (Array.getElem?_eq_some_iff.mp h).choose
  rw [count] at le
  have ok:=audited ⟨i/48,by omega⟩
  have e : i/48*48+i%48=i := by omega
  have a : inspect i=true := by
    unfold group at ok
    have eq := List.all_eq_true.mp ok (i%48) (List.mem_range.mpr (by omega))
    change (decide (i/48*48+i%48 ≥ 1059) || inspect (i/48*48+i%48))=true at eq
    rw [e] at eq
    rcases Bool.or_eq_true_iff.mp eq with x|x
    · exact (le.not_ge (of_decide_eq_true x)).elim
    exact x
  rw [inspect,h] at a
  exact of_decide_eq_true a

theorem scaled (off : b%9216≠2674) : charge b ≤ 2^519 := by
  rw [charge,Row314OwnThreeFourFive.price,Row314OwnFourFive.price,ite_eq_right off]
  split_ifs <;> decide +kernel

theorem low (u : ℕ) : charge (value f u) ≤ 2^519*primitive f := by
  unfold primitive
  split
  next off =>
    rw [Nat.mul_one]
    exact scaled (avoids_at off u)
  exact (Row314PhysicalTariff.high _).trans (by decide +kernel)

def Pays (P : ℕ → Prop) (R i : ℕ) (n : Node) :=
  ∀ u, coin*(tariff i n*value n.source u) < R → Q P (value n.source u)

def Prior (P : ℕ → Prop) (R i : ℕ) :=
  ∀ j, j < i → ∀ m, headers[j]?=some m → Pays P R j m

theorem spend {a d : ℕ} (pair : Fits f x a d) (u : ℕ)
    (room : coin*(d*value f u) < R) : coin*(a*value x u) < R :=
  (Nat.mul_le_mul_left _ (cost_at (f:=f) (g:=x) (cost:=a) (fee:=d) u pair.1 pair.2)).trans_lt room

theorem edge (inv : Inv P) (pool : Pool P R) (old : Prior P R i)
    (ok : Allowed i f k e) (u : ℕ) (room : coin*(k*value f u) < R) :
    P (value e.gate.entry u) ↔ P (value e.gate.exit u) := by
  obtain ⟨p,d,cost⟩:=ok
  have pay : Q P (value e.gate.form u) := by
    cases r : e.ref with
    | none =>
      have raw : Safe e.gate.form ∧ e.gate.form.constant%288=82 ∧
          e.gate.form.slope%288=0 ∧ Fits f e.gate.form (primitive e.gate.form) k := by
        simpa only [Ref,r] using cost
      obtain ⟨s,a,b,h⟩:=raw
      have tag:=mod_val e.gate.form u 288 82 a b
      have live:=ThreeRow224Price.live_of_cheap (safe_at s u).1 (.inr tag)
      apply Row314PhysicalTariff.pay inv pool live tag
      apply lt_of_le_of_lt _ (spend h u room)
      rw [show coin=K*2^519 from rfl,Nat.mul_assoc K,←Nat.mul_assoc (2^519)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (low u))
    | some j =>
      cases h : headers[j]? with
      | none => simp [Ref,r,h] at cost
      | some m =>
        have claim : j < i ∧ Rebases m.source e.gate.form ∧
            Fits f e.gate.form (tariff j m) k := by
          simpa only [Ref,r,h] using cost
        obtain ⟨l,t,pair⟩:=claim
        have a:=old j l m h (offset m.source e.gate.form+stride m.source e.gate.form*u)
        rw [rebase_at t u] at a
        exact a (spend pair u room)
  obtain ⟨a,b⟩:=endpoints_labels inv (k:=u) p d
  have j:=a.symm.trans (pay.trans b)
  cases r : e.gate.backwards
  · simpa [Gate.entry,Gate.exit,r] using j
  · simpa [Gate.entry,Gate.exit,r] using j.symm

theorem walk (inv : Inv P) (pool : Pool P R) (old : Prior P R i)
    (ok : es.all (fun e => decide (Allowed i f k e))=true)
    (link : connects x (es.map Edge.gate) y=true)
    (u : ℕ) (room : coin*(k*value f u) < R) : P (value x u) ↔ P (value y u) := by
  induction es generalizing x with
  | nil => rw [show x=y from of_decide_eq_true link]
  | cons e es ih =>
    obtain ⟨due,tail⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨start,rest⟩:=Bool.and_eq_true_iff.mp link
    rw [show x=e.gate.entry from of_decide_eq_true start]
    exact (edge inv pool old (of_decide_eq_true due) u room).trans (ih tail rest)

set_option linter.constructorNameAsVariable false in
theorem row (inv : Inv P) (pool : Pool P R) (index : headers[i]?=some n) : Pays P R i n := by
  induction i using Nat.strong_induction_on generalizing n with
  | _ i ih =>
    intro u room
    have good:=(account index).1
    cases h : slot i with
    | none =>
      rw [tariff,h] at room
      apply Row224HeightThreeTable.table_paid inv i n index u
      intro c cheap tag _ _ le
      apply Row314PhysicalTariff.pay inv pool (ThreeRow224Price.live_of_cheap cheap (.inr tag)) tag
      apply lt_of_le_of_lt _ room
      have bound:=Nat.mul_le_mul (Row314PhysicalTariff.high c) le
      rw [show coin=K*2^519 from rfl,Nat.mul_assoc K,
        Nat.mul_assoc (2^32),←Nat.mul_assoc (2^519),show (2:ℕ)^519*2^32=2^551 by decide +kernel]
      exact Nat.mul_le_mul_left _ bound
    | some a =>
      rw [Local,h] at good
      rw [tariff,h] at room
      obtain ⟨div,fees,link⟩:=good
      have pos : 0 < n.source.constant := by change 0 < 244+576*n.seed;omega
      obtain ⟨l,r⟩:=endpoints_labels inv (k:=u) pos div
      have before : Prior P R i := fun j lt _ h => ih j lt h
      exact l.trans ((walk inv pool before fees link u room).trans r.symm)

theorem price {t : ℕ} (index : headers[i]?=some n) (phase : t%n.period=n.seed) :
    tariff i n ≤ rate (t%16) := by
  rcases (account index).2 with low|detail
  · exact low.trans (floor (Nat.mod_lt _ (by decide)))
  have a:=List.all_eq_true.mp detail (t%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rcases of_decide_eq_true a with small|skip
  · exact small
  have e : n.seed+n.period*(t/n.period)=t := by
    simpa only [phase] using Nat.mod_add_div t n.period
  exact (avoids_at skip (t/n.period) (by rw [e])).elim

theorem three (inv : Inv P) (pool : Pool P R) {t : ℕ}
    (room : coin*(rate (t%16)*(244+576*t)) < R) : Q P (244+576*t) := by
  obtain ⟨i,n,index,phase,-⟩:=Row224HeightThreeComplete.select t
  have e : n.seed+n.period*(t/n.period)=t := by
    simpa only [phase] using Nat.mod_add_div t n.period
  have f : value n.source (t/n.period)=244+576*t := by
    change 244+576*n.seed+576*n.period*(t/n.period)=_
    conv_rhs => rw [←e]
    ring
  have a:=row inv pool index (t/n.period)
  rw [f] at a
  exact a ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (price index phase))).trans_lt room)

#print axioms audited
#print axioms count
#print axioms floor
#print axioms account
#print axioms scaled
#print axioms low
#print axioms spend
#print axioms edge
#print axioms walk
#print axioms row
#print axioms price
#print axioms three
end CollatzConjecture.PowerReprice224
