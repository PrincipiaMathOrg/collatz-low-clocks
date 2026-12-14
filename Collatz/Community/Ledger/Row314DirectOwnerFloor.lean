import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.RebookedCrossedCuts

/-! A permissive source test for the typed Floor branches, following
@kelvinleung's n-10cfef8a8b. The 127-image retains the required Foot
predecessor. For the other Image we use its full congruence class. -/
namespace CollatzConjecture.Row314DirectOwner

open ThreeHeightSixGateCertificates (Form Gate)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open RebookedCrossedCuts (separated excludes)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

private def address (f : Form) : ℕ × ℕ := (f.constant, f.slope)

private def jointBooks : List (List Gate) := [
  Row314JointCheap.book243_123, Row314JointCheap.book729_13, Row314JointCheap.book729_48, Row314JointCheap.book729_67,
  Row314JointCheap.book729_76, Row314JointCheap.book729_87, Row314JointCheap.book729_90, Row314JointCheap.book729_114,
  Row314JointCheap.book729_131, Row314JointCheap.book729_170, Row314JointCheap.book729_185, Row314JointCheap.book729_212,
  Row314JointCheap.book729_218, Row314JointCheap.book729_220, Row314JointCheap.book729_222, Row314JointCheap.book729_256,
  Row314JointCheap.book729_259, Row314JointCheap.book729_357, Row314JointCheap.book729_413, Row314JointCheap.book729_548,
  Row314JointCheap.book729_600, Row314JointCheap.book729_653, Row314JointCheap.book729_656, Row314JointCheap.book729_110,
  Row314JointCheap.book6561_3669, Row314JointCheap.book19683_6061, Row314JointCheap.book19683_9545, Row314JointCheap.book19683_11339,
  Row314JointCheap.book19683_19383, Row314JointCheap.book59049_1907, Row314JointCheap.book59049_11040, Row314JointCheap.book59049_13283,
  Row314JointCheap.book59049_17342, Row314JointCheap.book59049_28383, Row314JointCheap.book59049_30996, Row314JointCheap.book59049_34558,
  Row314JointCheap.book59049_35429, Row314JointCheap.book59049_39862, Row314JointCheap.book59049_49315, Row314JointCheap.book59049_49883,
  Row314JointCheap.book59049_50163, Row314JointCheap.book177147_1320, Row314JointCheap.book177147_26511, Row314JointCheap.book177147_31299,
  Row314JointCheap.book177147_31725, Row314JointCheap.book177147_36158, Row314JointCheap.book177147_36368, Row314JointCheap.book177147_40591,
  Row314JointCheap.book177147_45450, Row314JointCheap.book177147_77120, Row314JointCheap.book177147_90211, Row314JointCheap.book177147_90845,
  Row314JointCheap.book177147_90950, Row314JointCheap.book177147_95065, Row314JointCheap.book177147_95485, Row314JointCheap.book177147_118716,
  Row314JointCheap.book177147_125374, Row314JointCheap.book177147_139886, Row314JointCheap.book177147_142709, Row314JointCheap.book177147_161154,
  Row314JointCheap.book531441_12771, Row314JointCheap.book531441_39815, Row314JointCheap.book531441_58166, Row314JointCheap.book531441_60007,
  Row314JointCheap.book531441_70251, Row314JointCheap.book531441_106812, Row314JointCheap.book531441_132630, Row314JointCheap.book531441_139064,
  Row314JointCheap.book531441_152207, Row314JointCheap.book531441_194351, Row314JointCheap.book531441_234304, Row314JointCheap.book531441_243024,
  Row314JointCheap.book531441_247398, Row314JointCheap.book531441_258515, Row314JointCheap.book531441_287941, Row314JointCheap.book531441_288392,
  Row314JointCheap.book531441_301344, Row314JointCheap.book531441_347801, Row314JointCheap.book531441_372923, Row314JointCheap.book531441_375931,
  Row314JointCheap.book531441_422386, Row314JointCheap.book531441_469824, Row314JointCheap.book531441_469972, Row314JointCheap.book531441_486890,
  Row314JointCheap.book531441_508794, Row314JointCheap.book1594323_58757, Row314JointCheap.book1594323_69704, Row314JointCheap.book1594323_125617,
  Row314JointCheap.book1594323_136727, Row314JointCheap.book1594323_180467, Row314JointCheap.book1594323_190718, Row314JointCheap.book1594323_216465,
  Row314JointCheap.book1594323_229703, Row314JointCheap.book1594323_240337, Row314JointCheap.book1594323_251573, Row314JointCheap.book1594323_253554,
  Row314JointCheap.book1594323_306827, Row314JointCheap.book1594323_314753, Row314JointCheap.book1594323_405728, Row314JointCheap.book1594323_541942,
  Row314JointCheap.book1594323_617193, Row314JointCheap.book1594323_629924, Row314JointCheap.book1594323_937169, Row314JointCheap.book1594323_1025998,
  Row314JointCheap.book1594323_1086558, Row314JointCheap.book1594323_1103357, Row314JointCheap.book1594323_1161365, Row314JointCheap.book1594323_1181938,
  Row314JointCheap.book1594323_1184577, Row314JointCheap.book1594323_1188499, Row314JointCheap.book1594323_1229472, Row314JointCheap.book1594323_1269418,
  Row314JointCheap.book1594323_1274867, Row314JointCheap.book1594323_1411052, Row314JointCheap.book1594323_1471500, Row314JointCheap.book1594323_1516895,
  Row314JointCheap.book1594323_1522138, Row314JointCheap.book1594323_1592632, Row314JointCheap.book4782969_57311, Row314JointCheap.book4782969_125118,
  Row314JointCheap.book4782969_167965, Row314JointCheap.book4782969_245322, Row314JointCheap.book4782969_290717, Row314JointCheap.book4782969_426902,
  Row314JointCheap.book4782969_608482, Row314JointCheap.book4782969_944609, Row314JointCheap.book4782969_971487, Row314JointCheap.book4782969_1062834,
  Row314JointCheap.book4782969_1157301, Row314JointCheap.book4782969_1197733, Row314JointCheap.book4782969_1202696, Row314JointCheap.book4782969_1204686,
  Row314JointCheap.book4782969_1250081, Row314JointCheap.book4782969_1338881, Row314JointCheap.book4782969_1386266, Row314JointCheap.book4782969_1520461,
  Row314JointCheap.book4782969_1567846, Row314JointCheap.book4782969_1719441, Row314JointCheap.book4782969_1762288, Row314JointCheap.book4782969_1839645,
  Row314JointCheap.book4782969_1885040, Row314JointCheap.book4782969_2021225, Row314JointCheap.book4782969_2202805, Row314JointCheap.book4782969_2270373,
  Row314JointCheap.book4782969_2425103, Row314JointCheap.book4782969_2447239, Row314JointCheap.book4782969_2536109, Row314JointCheap.book4782969_2766275,
  Row314JointCheap.book4782969_3023717, Row314JointCheap.book4782969_3050817, Row314JointCheap.book4782969_3116427, Row314JointCheap.book4782969_3160862,
  Row314JointCheap.book4782969_3305967, Row314JointCheap.book4782969_3532383, Row314JointCheap.book4782969_3553441, Row314JointCheap.book4782969_3577778,
  Row314JointCheap.book4782969_3586246, Row314JointCheap.book4782969_3612644, Row314JointCheap.book4782969_3681016, Row314JointCheap.book4782969_3713963,
  Row314JointCheap.book4782969_3895543, Row314JointCheap.book4782969_4251480, Row314JointCheap.book4782969_4360598, Row314JointCheap.book4782969_4698510,
  Row314JointCheap.book14348907_1677078, Row314JointCheap.book14348907_1866921, Row314JointCheap.book14348907_3082198, Row314JointCheap.book14348907_3236409,
  Row314JointCheap.book14348907_4625800, Row314JointCheap.book14348907_5076476, Row314JointCheap.book14348907_6614446, Row314JointCheap.book14348907_6823207,
  Row314JointCheap.book14348907_7744462, Row314JointCheap.book14348907_8382538, Row314JointCheap.book14348907_9978504, Row314JointCheap.book14348907_10652795,
  Row314JointCheap.book14348907_11288411, Row314JointCheap.book14348907_11424596, Row314JointCheap.book14348907_11865029, Row314JointCheap.book14348907_12418919,
  Row314JointCheap.book14348907_12748091, Row314JointCheap.book14348907_12847742, Row314JointCheap.book14348907_12983927, Row314JointCheap.book14348907_13030595,
  Row314JointCheap.book43046721_664615, Row314JointCheap.book43046721_3274398, Row314JointCheap.book43046721_3355236, Row314JointCheap.book43046721_5129819,
  Row314JointCheap.book43046721_5915555, Row314JointCheap.book43046721_6657523, Row314JointCheap.book43046721_7982116, Row314JointCheap.book43046721_13102754,
  Row314JointCheap.book43046721_16346087, Row314JointCheap.book43046721_22850272, Row314JointCheap.book43046721_24216300, Row314JointCheap.book43046721_27315476,
  Row314JointCheap.book43046721_28390857, Row314JointCheap.book43046721_31040043, Row314JointCheap.book43046721_33963818]

private theorem jointBooks_complete {rs : List Gate} (book : Row314JointCheap.Known rs) :
    rs ∈ jointBooks := by
  cases book with
  | of243_123 => exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  | of729_13 => exact List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  | of729_48 => exact List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  | of729_67 => exact List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  | of729_76 => exact List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  | of729_87 => exact List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  | of729_90 => exact List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  | of729_114 => exact List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  | of729_131 => exact List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  | of729_170 => exact List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  | of729_185 => exact List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  | of729_212 => exact List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  | of729_218 => exact List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  | of729_220 => exact List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  | of729_222 => exact List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  | of729_256 => exact List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  | of729_259 => exact List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
  | of729_357 => exact List.mem_iff_getElem.mpr ⟨17, by decide, rfl⟩
  | of729_413 => exact List.mem_iff_getElem.mpr ⟨18, by decide, rfl⟩
  | of729_548 => exact List.mem_iff_getElem.mpr ⟨19, by decide, rfl⟩
  | of729_600 => exact List.mem_iff_getElem.mpr ⟨20, by decide, rfl⟩
  | of729_653 => exact List.mem_iff_getElem.mpr ⟨21, by decide, rfl⟩
  | of729_656 => exact List.mem_iff_getElem.mpr ⟨22, by decide, rfl⟩
  | of729_110 => exact List.mem_iff_getElem.mpr ⟨23, by decide, rfl⟩
  | of6561_3669 => exact List.mem_iff_getElem.mpr ⟨24, by decide, rfl⟩
  | of19683_6061 => exact List.mem_iff_getElem.mpr ⟨25, by decide, rfl⟩
  | of19683_9545 => exact List.mem_iff_getElem.mpr ⟨26, by decide, rfl⟩
  | of19683_11339 => exact List.mem_iff_getElem.mpr ⟨27, by decide, rfl⟩
  | of19683_19383 => exact List.mem_iff_getElem.mpr ⟨28, by decide, rfl⟩
  | of59049_1907 => exact List.mem_iff_getElem.mpr ⟨29, by decide, rfl⟩
  | of59049_11040 => exact List.mem_iff_getElem.mpr ⟨30, by decide, rfl⟩
  | of59049_13283 => exact List.mem_iff_getElem.mpr ⟨31, by decide, rfl⟩
  | of59049_17342 => exact List.mem_iff_getElem.mpr ⟨32, by decide, rfl⟩
  | of59049_28383 => exact List.mem_iff_getElem.mpr ⟨33, by decide, rfl⟩
  | of59049_30996 => exact List.mem_iff_getElem.mpr ⟨34, by decide, rfl⟩
  | of59049_34558 => exact List.mem_iff_getElem.mpr ⟨35, by decide, rfl⟩
  | of59049_35429 => exact List.mem_iff_getElem.mpr ⟨36, by decide, rfl⟩
  | of59049_39862 => exact List.mem_iff_getElem.mpr ⟨37, by decide, rfl⟩
  | of59049_49315 => exact List.mem_iff_getElem.mpr ⟨38, by decide, rfl⟩
  | of59049_49883 => exact List.mem_iff_getElem.mpr ⟨39, by decide, rfl⟩
  | of59049_50163 => exact List.mem_iff_getElem.mpr ⟨40, by decide, rfl⟩
  | of177147_1320 => exact List.mem_iff_getElem.mpr ⟨41, by decide, rfl⟩
  | of177147_26511 => exact List.mem_iff_getElem.mpr ⟨42, by decide, rfl⟩
  | of177147_31299 => exact List.mem_iff_getElem.mpr ⟨43, by decide, rfl⟩
  | of177147_31725 => exact List.mem_iff_getElem.mpr ⟨44, by decide, rfl⟩
  | of177147_36158 => exact List.mem_iff_getElem.mpr ⟨45, by decide, rfl⟩
  | of177147_36368 => exact List.mem_iff_getElem.mpr ⟨46, by decide, rfl⟩
  | of177147_40591 => exact List.mem_iff_getElem.mpr ⟨47, by decide, rfl⟩
  | of177147_45450 => exact List.mem_iff_getElem.mpr ⟨48, by decide, rfl⟩
  | of177147_77120 => exact List.mem_iff_getElem.mpr ⟨49, by decide, rfl⟩
  | of177147_90211 => exact List.mem_iff_getElem.mpr ⟨50, by decide, rfl⟩
  | of177147_90845 => exact List.mem_iff_getElem.mpr ⟨51, by decide, rfl⟩
  | of177147_90950 => exact List.mem_iff_getElem.mpr ⟨52, by decide, rfl⟩
  | of177147_95065 => exact List.mem_iff_getElem.mpr ⟨53, by decide, rfl⟩
  | of177147_95485 => exact List.mem_iff_getElem.mpr ⟨54, by decide, rfl⟩
  | of177147_118716 => exact List.mem_iff_getElem.mpr ⟨55, by decide, rfl⟩
  | of177147_125374 => exact List.mem_iff_getElem.mpr ⟨56, by decide, rfl⟩
  | of177147_139886 => exact List.mem_iff_getElem.mpr ⟨57, by decide, rfl⟩
  | of177147_142709 => exact List.mem_iff_getElem.mpr ⟨58, by decide, rfl⟩
  | of177147_161154 => exact List.mem_iff_getElem.mpr ⟨59, by decide, rfl⟩
  | of531441_12771 => exact List.mem_iff_getElem.mpr ⟨60, by decide, rfl⟩
  | of531441_39815 => exact List.mem_iff_getElem.mpr ⟨61, by decide, rfl⟩
  | of531441_58166 => exact List.mem_iff_getElem.mpr ⟨62, by decide, rfl⟩
  | of531441_60007 => exact List.mem_iff_getElem.mpr ⟨63, by decide, rfl⟩
  | of531441_70251 => exact List.mem_iff_getElem.mpr ⟨64, by decide, rfl⟩
  | of531441_106812 => exact List.mem_iff_getElem.mpr ⟨65, by decide, rfl⟩
  | of531441_132630 => exact List.mem_iff_getElem.mpr ⟨66, by decide, rfl⟩
  | of531441_139064 => exact List.mem_iff_getElem.mpr ⟨67, by decide, rfl⟩
  | of531441_152207 => exact List.mem_iff_getElem.mpr ⟨68, by decide, rfl⟩
  | of531441_194351 => exact List.mem_iff_getElem.mpr ⟨69, by decide, rfl⟩
  | of531441_234304 => exact List.mem_iff_getElem.mpr ⟨70, by decide, rfl⟩
  | of531441_243024 => exact List.mem_iff_getElem.mpr ⟨71, by decide, rfl⟩
  | of531441_247398 => exact List.mem_iff_getElem.mpr ⟨72, by decide, rfl⟩
  | of531441_258515 => exact List.mem_iff_getElem.mpr ⟨73, by decide, rfl⟩
  | of531441_287941 => exact List.mem_iff_getElem.mpr ⟨74, by decide, rfl⟩
  | of531441_288392 => exact List.mem_iff_getElem.mpr ⟨75, by decide, rfl⟩
  | of531441_301344 => exact List.mem_iff_getElem.mpr ⟨76, by decide, rfl⟩
  | of531441_347801 => exact List.mem_iff_getElem.mpr ⟨77, by decide, rfl⟩
  | of531441_372923 => exact List.mem_iff_getElem.mpr ⟨78, by decide, rfl⟩
  | of531441_375931 => exact List.mem_iff_getElem.mpr ⟨79, by decide, rfl⟩
  | of531441_422386 => exact List.mem_iff_getElem.mpr ⟨80, by decide, rfl⟩
  | of531441_469824 => exact List.mem_iff_getElem.mpr ⟨81, by decide, rfl⟩
  | of531441_469972 => exact List.mem_iff_getElem.mpr ⟨82, by decide, rfl⟩
  | of531441_486890 => exact List.mem_iff_getElem.mpr ⟨83, by decide, rfl⟩
  | of531441_508794 => exact List.mem_iff_getElem.mpr ⟨84, by decide, rfl⟩
  | of1594323_58757 => exact List.mem_iff_getElem.mpr ⟨85, by decide, rfl⟩
  | of1594323_69704 => exact List.mem_iff_getElem.mpr ⟨86, by decide, rfl⟩
  | of1594323_125617 => exact List.mem_iff_getElem.mpr ⟨87, by decide, rfl⟩
  | of1594323_136727 => exact List.mem_iff_getElem.mpr ⟨88, by decide, rfl⟩
  | of1594323_180467 => exact List.mem_iff_getElem.mpr ⟨89, by decide, rfl⟩
  | of1594323_190718 => exact List.mem_iff_getElem.mpr ⟨90, by decide, rfl⟩
  | of1594323_216465 => exact List.mem_iff_getElem.mpr ⟨91, by decide, rfl⟩
  | of1594323_229703 => exact List.mem_iff_getElem.mpr ⟨92, by decide, rfl⟩
  | of1594323_240337 => exact List.mem_iff_getElem.mpr ⟨93, by decide, rfl⟩
  | of1594323_251573 => exact List.mem_iff_getElem.mpr ⟨94, by decide, rfl⟩
  | of1594323_253554 => exact List.mem_iff_getElem.mpr ⟨95, by decide, rfl⟩
  | of1594323_306827 => exact List.mem_iff_getElem.mpr ⟨96, by decide, rfl⟩
  | of1594323_314753 => exact List.mem_iff_getElem.mpr ⟨97, by decide, rfl⟩
  | of1594323_405728 => exact List.mem_iff_getElem.mpr ⟨98, by decide, rfl⟩
  | of1594323_541942 => exact List.mem_iff_getElem.mpr ⟨99, by decide, rfl⟩
  | of1594323_617193 => exact List.mem_iff_getElem.mpr ⟨100, by decide, rfl⟩
  | of1594323_629924 => exact List.mem_iff_getElem.mpr ⟨101, by decide, rfl⟩
  | of1594323_937169 => exact List.mem_iff_getElem.mpr ⟨102, by decide, rfl⟩
  | of1594323_1025998 => exact List.mem_iff_getElem.mpr ⟨103, by decide, rfl⟩
  | of1594323_1086558 => exact List.mem_iff_getElem.mpr ⟨104, by decide, rfl⟩
  | of1594323_1103357 => exact List.mem_iff_getElem.mpr ⟨105, by decide, rfl⟩
  | of1594323_1161365 => exact List.mem_iff_getElem.mpr ⟨106, by decide, rfl⟩
  | of1594323_1181938 => exact List.mem_iff_getElem.mpr ⟨107, by decide, rfl⟩
  | of1594323_1184577 => exact List.mem_iff_getElem.mpr ⟨108, by decide, rfl⟩
  | of1594323_1188499 => exact List.mem_iff_getElem.mpr ⟨109, by decide, rfl⟩
  | of1594323_1229472 => exact List.mem_iff_getElem.mpr ⟨110, by decide, rfl⟩
  | of1594323_1269418 => exact List.mem_iff_getElem.mpr ⟨111, by decide, rfl⟩
  | of1594323_1274867 => exact List.mem_iff_getElem.mpr ⟨112, by decide, rfl⟩
  | of1594323_1411052 => exact List.mem_iff_getElem.mpr ⟨113, by decide, rfl⟩
  | of1594323_1471500 => exact List.mem_iff_getElem.mpr ⟨114, by decide, rfl⟩
  | of1594323_1516895 => exact List.mem_iff_getElem.mpr ⟨115, by decide, rfl⟩
  | of1594323_1522138 => exact List.mem_iff_getElem.mpr ⟨116, by decide, rfl⟩
  | of1594323_1592632 => exact List.mem_iff_getElem.mpr ⟨117, by decide, rfl⟩
  | of4782969_57311 => exact List.mem_iff_getElem.mpr ⟨118, by decide, rfl⟩
  | of4782969_125118 => exact List.mem_iff_getElem.mpr ⟨119, by decide, rfl⟩
  | of4782969_167965 => exact List.mem_iff_getElem.mpr ⟨120, by decide, rfl⟩
  | of4782969_245322 => exact List.mem_iff_getElem.mpr ⟨121, by decide, rfl⟩
  | of4782969_290717 => exact List.mem_iff_getElem.mpr ⟨122, by decide, rfl⟩
  | of4782969_426902 => exact List.mem_iff_getElem.mpr ⟨123, by decide, rfl⟩
  | of4782969_608482 => exact List.mem_iff_getElem.mpr ⟨124, by decide, rfl⟩
  | of4782969_944609 => exact List.mem_iff_getElem.mpr ⟨125, by decide, rfl⟩
  | of4782969_971487 => exact List.mem_iff_getElem.mpr ⟨126, by decide, rfl⟩
  | of4782969_1062834 => exact List.mem_iff_getElem.mpr ⟨127, by decide, rfl⟩
  | of4782969_1157301 => exact List.mem_iff_getElem.mpr ⟨128, by decide, rfl⟩
  | of4782969_1197733 => exact List.mem_iff_getElem.mpr ⟨129, by decide, rfl⟩
  | of4782969_1202696 => exact List.mem_iff_getElem.mpr ⟨130, by decide, rfl⟩
  | of4782969_1204686 => exact List.mem_iff_getElem.mpr ⟨131, by decide, rfl⟩
  | of4782969_1250081 => exact List.mem_iff_getElem.mpr ⟨132, by decide, rfl⟩
  | of4782969_1338881 => exact List.mem_iff_getElem.mpr ⟨133, by decide, rfl⟩
  | of4782969_1386266 => exact List.mem_iff_getElem.mpr ⟨134, by decide, rfl⟩
  | of4782969_1520461 => exact List.mem_iff_getElem.mpr ⟨135, by decide, rfl⟩
  | of4782969_1567846 => exact List.mem_iff_getElem.mpr ⟨136, by decide, rfl⟩
  | of4782969_1719441 => exact List.mem_iff_getElem.mpr ⟨137, by decide, rfl⟩
  | of4782969_1762288 => exact List.mem_iff_getElem.mpr ⟨138, by decide, rfl⟩
  | of4782969_1839645 => exact List.mem_iff_getElem.mpr ⟨139, by decide, rfl⟩
  | of4782969_1885040 => exact List.mem_iff_getElem.mpr ⟨140, by decide, rfl⟩
  | of4782969_2021225 => exact List.mem_iff_getElem.mpr ⟨141, by decide, rfl⟩
  | of4782969_2202805 => exact List.mem_iff_getElem.mpr ⟨142, by decide, rfl⟩
  | of4782969_2270373 => exact List.mem_iff_getElem.mpr ⟨143, by decide, rfl⟩
  | of4782969_2425103 => exact List.mem_iff_getElem.mpr ⟨144, by decide, rfl⟩
  | of4782969_2447239 => exact List.mem_iff_getElem.mpr ⟨145, by decide, rfl⟩
  | of4782969_2536109 => exact List.mem_iff_getElem.mpr ⟨146, by decide, rfl⟩
  | of4782969_2766275 => exact List.mem_iff_getElem.mpr ⟨147, by decide, rfl⟩
  | of4782969_3023717 => exact List.mem_iff_getElem.mpr ⟨148, by decide, rfl⟩
  | of4782969_3050817 => exact List.mem_iff_getElem.mpr ⟨149, by decide, rfl⟩
  | of4782969_3116427 => exact List.mem_iff_getElem.mpr ⟨150, by decide, rfl⟩
  | of4782969_3160862 => exact List.mem_iff_getElem.mpr ⟨151, by decide, rfl⟩
  | of4782969_3305967 => exact List.mem_iff_getElem.mpr ⟨152, by decide, rfl⟩
  | of4782969_3532383 => exact List.mem_iff_getElem.mpr ⟨153, by decide, rfl⟩
  | of4782969_3553441 => exact List.mem_iff_getElem.mpr ⟨154, by decide, rfl⟩
  | of4782969_3577778 => exact List.mem_iff_getElem.mpr ⟨155, by decide, rfl⟩
  | of4782969_3586246 => exact List.mem_iff_getElem.mpr ⟨156, by decide, rfl⟩
  | of4782969_3612644 => exact List.mem_iff_getElem.mpr ⟨157, by decide, rfl⟩
  | of4782969_3681016 => exact List.mem_iff_getElem.mpr ⟨158, by decide, rfl⟩
  | of4782969_3713963 => exact List.mem_iff_getElem.mpr ⟨159, by decide, rfl⟩
  | of4782969_3895543 => exact List.mem_iff_getElem.mpr ⟨160, by decide, rfl⟩
  | of4782969_4251480 => exact List.mem_iff_getElem.mpr ⟨161, by decide, rfl⟩
  | of4782969_4360598 => exact List.mem_iff_getElem.mpr ⟨162, by decide, rfl⟩
  | of4782969_4698510 => exact List.mem_iff_getElem.mpr ⟨163, by decide, rfl⟩
  | of14348907_1677078 => exact List.mem_iff_getElem.mpr ⟨164, by decide, rfl⟩
  | of14348907_1866921 => exact List.mem_iff_getElem.mpr ⟨165, by decide, rfl⟩
  | of14348907_3082198 => exact List.mem_iff_getElem.mpr ⟨166, by decide, rfl⟩
  | of14348907_3236409 => exact List.mem_iff_getElem.mpr ⟨167, by decide, rfl⟩
  | of14348907_4625800 => exact List.mem_iff_getElem.mpr ⟨168, by decide, rfl⟩
  | of14348907_5076476 => exact List.mem_iff_getElem.mpr ⟨169, by decide, rfl⟩
  | of14348907_6614446 => exact List.mem_iff_getElem.mpr ⟨170, by decide, rfl⟩
  | of14348907_6823207 => exact List.mem_iff_getElem.mpr ⟨171, by decide, rfl⟩
  | of14348907_7744462 => exact List.mem_iff_getElem.mpr ⟨172, by decide, rfl⟩
  | of14348907_8382538 => exact List.mem_iff_getElem.mpr ⟨173, by decide, rfl⟩
  | of14348907_9978504 => exact List.mem_iff_getElem.mpr ⟨174, by decide, rfl⟩
  | of14348907_10652795 => exact List.mem_iff_getElem.mpr ⟨175, by decide, rfl⟩
  | of14348907_11288411 => exact List.mem_iff_getElem.mpr ⟨176, by decide, rfl⟩
  | of14348907_11424596 => exact List.mem_iff_getElem.mpr ⟨177, by decide, rfl⟩
  | of14348907_11865029 => exact List.mem_iff_getElem.mpr ⟨178, by decide, rfl⟩
  | of14348907_12418919 => exact List.mem_iff_getElem.mpr ⟨179, by decide, rfl⟩
  | of14348907_12748091 => exact List.mem_iff_getElem.mpr ⟨180, by decide, rfl⟩
  | of14348907_12847742 => exact List.mem_iff_getElem.mpr ⟨181, by decide, rfl⟩
  | of14348907_12983927 => exact List.mem_iff_getElem.mpr ⟨182, by decide, rfl⟩
  | of14348907_13030595 => exact List.mem_iff_getElem.mpr ⟨183, by decide, rfl⟩
  | of43046721_664615 => exact List.mem_iff_getElem.mpr ⟨184, by decide, rfl⟩
  | of43046721_3274398 => exact List.mem_iff_getElem.mpr ⟨185, by decide, rfl⟩
  | of43046721_3355236 => exact List.mem_iff_getElem.mpr ⟨186, by decide, rfl⟩
  | of43046721_5129819 => exact List.mem_iff_getElem.mpr ⟨187, by decide, rfl⟩
  | of43046721_5915555 => exact List.mem_iff_getElem.mpr ⟨188, by decide, rfl⟩
  | of43046721_6657523 => exact List.mem_iff_getElem.mpr ⟨189, by decide, rfl⟩
  | of43046721_7982116 => exact List.mem_iff_getElem.mpr ⟨190, by decide, rfl⟩
  | of43046721_13102754 => exact List.mem_iff_getElem.mpr ⟨191, by decide, rfl⟩
  | of43046721_16346087 => exact List.mem_iff_getElem.mpr ⟨192, by decide, rfl⟩
  | of43046721_22850272 => exact List.mem_iff_getElem.mpr ⟨193, by decide, rfl⟩
  | of43046721_24216300 => exact List.mem_iff_getElem.mpr ⟨194, by decide, rfl⟩
  | of43046721_27315476 => exact List.mem_iff_getElem.mpr ⟨195, by decide, rfl⟩
  | of43046721_28390857 => exact List.mem_iff_getElem.mpr ⟨196, by decide, rfl⟩
  | of43046721_31040043 => exact List.mem_iff_getElem.mpr ⟨197, by decide, rfl⟩
  | of43046721_33963818 => exact List.mem_iff_getElem.mpr ⟨198, by decide, rfl⟩

private def interiorBooks : List (List Row314FootInterior.Receipt) := [
  Row314JointInterior.b4608_1202, Row314JointInterior.b4608_2738, Row314JointInterior.b13824_178, Row314JointInterior.b13824_10930,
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

private theorem interiorBooks_complete {rs : List Row314FootInterior.Receipt} (book : Row314JointInterior.PathData rs) :
    rs ∈ interiorBooks := by
  cases book with
  | b4608_1202Path => exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  | b4608_2738Path => exact List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  | b13824_178Path => exact List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  | b13824_10930Path => exact List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  | b13824_12466Path => exact List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  | b13824_11442Path => exact List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  | b13824_12978Path => exact List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  | b13824_4274Path => exact List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  | b13824_8882Path => exact List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  | b41472_18610Path => exact List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  | b41472_9394Path => exact List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  | b41472_23218Path => exact List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  | b41472_37042Path => exact List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  | b41472_1714Path => exact List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  | b41472_15538Path => exact List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  | b41472_17074Path => exact List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  | b41472_7858Path => exact List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
  | b41472_21682Path => exact List.mem_iff_getElem.mpr ⟨17, by decide, rfl⟩
  | b41472_35506Path => exact List.mem_iff_getElem.mpr ⟨18, by decide, rfl⟩
  | b41472_28338Path => exact List.mem_iff_getElem.mpr ⟨19, by decide, rfl⟩
  | b41472_16050Path => exact List.mem_iff_getElem.mpr ⟨20, by decide, rfl⟩
  | b41472_29874Path => exact List.mem_iff_getElem.mpr ⟨21, by decide, rfl⟩
  | b41472_6834Path => exact List.mem_iff_getElem.mpr ⟨22, by decide, rfl⟩
  | b41472_3762Path => exact List.mem_iff_getElem.mpr ⟨23, by decide, rfl⟩
  | b41472_17586Path => exact List.mem_iff_getElem.mpr ⟨24, by decide, rfl⟩
  | b41472_22194Path => exact List.mem_iff_getElem.mpr ⟨25, by decide, rfl⟩
  | b41472_13490Path => exact List.mem_iff_getElem.mpr ⟨26, by decide, rfl⟩
  | b41472_41138Path => exact List.mem_iff_getElem.mpr ⟨27, by decide, rfl⟩
  | b124416_46258Path => exact List.mem_iff_getElem.mpr ⟨28, by decide, rfl⟩
  | b124416_73906Path => exact List.mem_iff_getElem.mpr ⟨29, by decide, rfl⟩
  | b124416_115378Path => exact List.mem_iff_getElem.mpr ⟨30, by decide, rfl⟩
  | b124416_6322Path => exact List.mem_iff_getElem.mpr ⟨31, by decide, rfl⟩
  | b124416_89266Path => exact List.mem_iff_getElem.mpr ⟨32, by decide, rfl⟩
  | b124416_20146Path => exact List.mem_iff_getElem.mpr ⟨33, by decide, rfl⟩
  | b124416_103090Path => exact List.mem_iff_getElem.mpr ⟨34, by decide, rfl⟩
  | b124416_33970Path => exact List.mem_iff_getElem.mpr ⟨35, by decide, rfl⟩
  | b124416_44722Path => exact List.mem_iff_getElem.mpr ⟨36, by decide, rfl⟩
  | b124416_86194Path => exact List.mem_iff_getElem.mpr ⟨37, by decide, rfl⟩
  | b124416_113842Path => exact List.mem_iff_getElem.mpr ⟨38, by decide, rfl⟩
  | b124416_42162Path => exact List.mem_iff_getElem.mpr ⟨39, by decide, rfl⟩
  | b124416_60594Path => exact List.mem_iff_getElem.mpr ⟨40, by decide, rfl⟩
  | b124416_32946Path => exact List.mem_iff_getElem.mpr ⟨41, by decide, rfl⟩
  | b124416_9906Path => exact List.mem_iff_getElem.mpr ⟨42, by decide, rfl⟩
  | b124416_51378Path => exact List.mem_iff_getElem.mpr ⟨43, by decide, rfl⟩
  | b124416_23730Path => exact List.mem_iff_getElem.mpr ⟨44, by decide, rfl⟩
  | b124416_65202Path => exact List.mem_iff_getElem.mpr ⟨45, by decide, rfl⟩
  | b124416_106674Path => exact List.mem_iff_getElem.mpr ⟨46, by decide, rfl⟩
  | b124416_37554Path => exact List.mem_iff_getElem.mpr ⟨47, by decide, rfl⟩
  | b124416_79026Path => exact List.mem_iff_getElem.mpr ⟨48, by decide, rfl⟩
  | b124416_20658Path => exact List.mem_iff_getElem.mpr ⟨49, by decide, rfl⟩
  | b124416_103602Path => exact List.mem_iff_getElem.mpr ⟨50, by decide, rfl⟩
  | b124416_75954Path => exact List.mem_iff_getElem.mpr ⟨51, by decide, rfl⟩
  | b124416_31410Path => exact List.mem_iff_getElem.mpr ⟨52, by decide, rfl⟩
  | b124416_114354Path => exact List.mem_iff_getElem.mpr ⟨53, by decide, rfl⟩
  | b124416_8370Path => exact List.mem_iff_getElem.mpr ⟨54, by decide, rfl⟩
  | b124416_49842Path => exact List.mem_iff_getElem.mpr ⟨55, by decide, rfl⟩
  | b124416_77490Path => exact List.mem_iff_getElem.mpr ⟨56, by decide, rfl⟩
  | b124416_27314Path => exact List.mem_iff_getElem.mpr ⟨57, by decide, rfl⟩
  | b41472_100Path => exact List.mem_iff_getElem.mpr ⟨58, by decide, rfl⟩
  | b41472_9316Path => exact List.mem_iff_getElem.mpr ⟨59, by decide, rfl⟩
  | b41472_23140Path => exact List.mem_iff_getElem.mpr ⟨60, by decide, rfl⟩
  | b41472_2404Path => exact List.mem_iff_getElem.mpr ⟨61, by decide, rfl⟩
  | b41472_30052Path => exact List.mem_iff_getElem.mpr ⟨62, by decide, rfl⟩
  | b41472_34660Path => exact List.mem_iff_getElem.mpr ⟨63, by decide, rfl⟩
  | b41472_19684Path => exact List.mem_iff_getElem.mpr ⟨64, by decide, rfl⟩
  | b41472_33508Path => exact List.mem_iff_getElem.mpr ⟨65, by decide, rfl⟩
  | b41472_10468Path => exact List.mem_iff_getElem.mpr ⟨66, by decide, rfl⟩
  | b41472_31204Path => exact List.mem_iff_getElem.mpr ⟨67, by decide, rfl⟩
  | b41472_12772Path => exact List.mem_iff_getElem.mpr ⟨68, by decide, rfl⟩
  | b41472_26596Path => exact List.mem_iff_getElem.mpr ⟨69, by decide, rfl⟩
  | b41472_40420Path => exact List.mem_iff_getElem.mpr ⟨70, by decide, rfl⟩

private def foot127Sources : List (ℕ × ℕ) := [
  (741322571410, 521838526464), (45058490002, 24461180928), (2588950162, 1811939328),
  (529334222482, 293534171136), (14031830674, 13060694016), (1727017565842, 1565515579392),
  (1337459162770, 880602513408), (21625767442, 16529940864), (180391109410450, 95105071448064),
  (529728962194, 521838526464), (11832211750546, 7925422620672), (15176431954, 8264970432),
  (1361618353810, 880602513408), (1522276974226, 880602513408), (21597208210, 10871635968),
  (6307600187026, 4696546738176), (7873115766418, 4696546738176), (6230707858, 5509980288),
  (107443584658, 73383542784), (1211503427218, 660451885056), (2764570258, 2415919104),
  (1569925316242, 990677827584), (492454744210, 297538935552), (66208449642130, 53496602689536),
  (537181032545938, 253613523861504)]
private def jointHull : List (ℕ × ℕ) :=
  jointBooks.flatMap (fun gs => gs.map (fun g => address g.form))

private def interiorHull : List (ℕ × ℕ) :=
  interiorBooks.flatMap (fun rs => rs.map (fun r => address r.gate.form))

private def floor127Ray (p : ℕ × ℕ) : ℕ × ℕ :=
  ((9*p.1 - 2)/16, 9*(p.2/16))

/-- Every original Floor value lies in one of these congruences. -/
def floorHull : List (ℕ × ℕ) :=
  jointHull ++ (interiorHull ++ (foot127Sources.map floor127Ray ++ [(290098, 497664)]))

set_option maxHeartbeats 200000000 in
private theorem foot127_tables {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => decide (separated 65170 147456 g.form.constant g.form.slope) ||
      decide (address g.form ∈ foot127Sources)) = true := by
  cases book <;> decide +kernel

private theorem foot127_sponsor {t : ℕ} (foot : Row314FootRank.Foot (65170 + 147456*t)) :
    ∃ p ∈ foot127Sources, (65170 + 147456*t) % p.2 = p.1 % p.2 := by
  obtain ⟨gs, book, g, mem, phase⟩ := foot
  have checked := List.all_eq_true.mp (foot127_tables book) g mem
  rcases Bool.or_eq_true_iff.mp checked with apart | listed
  · exact (excludes (of_decide_eq_true apart) t phase).elim
  · exact ⟨address g.form, of_decide_eq_true listed, phase⟩

/-- For the 127-image, sixteen times the price address plus two equals nine
times the Foot predecessor. The compatible predecessor gates allow division
of this relation by sixteen. -/
private theorem floor127_address {b t : ℕ} (buyer : b = 36658 + 82944*t)
    {p : ℕ × ℕ} (listed : p ∈ foot127Sources)
    (phase : (65170 + 147456*t) % p.2 = p.1 % p.2) :
    b % (floor127Ray p).2 = (floor127Ray p).1 % (floor127Ray p).2 := by
  have table : foot127Sources.all (fun q => decide (q.1 % 16 = 2 ∧ q.2 % 16 = 0)) = true := by
    decide +kernel
  obtain ⟨offset, period⟩ := of_decide_eq_true (List.all_eq_true.mp table p listed)
  have bEq : 9*(65170 + 147456*t) = 16*b + 2 := by omega
  have cEq : 9*p.1 = 16*(floor127Ray p).1 + 2 := by
    change 9*p.1 = 16*((9*p.1-2)/16) + 2
    omega
  have mEq : 9*p.2 = 16*(floor127Ray p).2 := by
    change 9*p.2 = 16*(9*(p.2/16))
    omega
  have congruence : 65170 + 147456*t ≡ p.1 [MOD p.2] := phase
  have lifted := congruence.mul_left' 9
  rw [bEq, cEq, mEq] at lifted
  exact Nat.ModEq.mul_left_cancel' (by decide) (Nat.ModEq.add_right_cancel' 2 lifted)

theorem floor_hull {b : ℕ} (hit : Floor LowDonors b) :
    ∃ p ∈ floorHull, b % p.2 = p.1 % p.2 := by
  rcases hit with low | ⟨t, buyer, foot⟩ | ⟨t, image, _⟩
  · rcases Row314LocalizedFootprints.lowDonors_subset low with cheap | inside
    · obtain ⟨gs, book, g, mem, phase⟩ := cheap
      refine ⟨address g.form, List.mem_append.mpr (Or.inl ?_), phase⟩
      exact List.mem_flatMap.mpr ⟨gs, jointBooks_complete book, List.mem_map.mpr ⟨g, mem, rfl⟩⟩
    · obtain ⟨rs, book, r, mem, phase⟩ := inside
      refine ⟨address r.gate.form, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_))), phase⟩
      exact List.mem_flatMap.mpr ⟨rs, interiorBooks_complete book, List.mem_map.mpr ⟨r, mem, rfl⟩⟩
  · have sponsor : Row314StratifiedPrice.parent (226+512*t) = 65170+147456*t := by
      change 82+288*(226+512*t) = _
      omega
    rw [sponsor] at foot
    obtain ⟨p, listed, phase⟩ := foot127_sponsor foot
    refine ⟨floor127Ray p, List.mem_append.mpr (Or.inr (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, listed, rfl⟩)))))), ?_⟩
    change b = 82+288*(127+288*t) at buyer
    exact floor127_address (by omega) listed phase
  · refine ⟨(290098, 497664), List.mem_append.mpr (Or.inr (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))))), ?_⟩
    change b = 82+288*(1007+1728*t) at image
    change b % 497664 = 290098 % 497664
    omega

/-- Check that an entire affine ray avoids the Floor hull. -/
def floorClear (a s : ℕ) : Bool :=
  floorHull.all (fun p => decide (separated a s p.1 p.2))

theorem no_floor_on_ray {a s : ℕ} (ok : floorClear a s = true) (u : ℕ) :
    ¬Floor LowDonors (a + s*u) := by
  intro hit
  obtain ⟨p, listed, phase⟩ := floor_hull hit
  exact excludes (of_decide_eq_true (List.all_eq_true.mp ok p listed)) u phase

end CollatzConjecture.Row314DirectOwner

#print axioms CollatzConjecture.Row314DirectOwner.floor_hull
#print axioms CollatzConjecture.Row314DirectOwner.no_floor_on_ray
