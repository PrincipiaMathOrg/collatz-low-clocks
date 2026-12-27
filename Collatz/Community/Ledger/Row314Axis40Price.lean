import Collatz.Community.Ledger.Row314LineNinePrice
import Collatz.Community.Ledger.Row314NeighbourSources
import Collatz.Community.Ledger.Row314Ray29Pivots

/- One buyer on all three ray-40 progressions. The path data are unconditional
   in z. The caller price and the use of those paths require the actual Shield. -/
namespace CollatzConjecture.Row314Axis40Price
open Row314NeighbourSources (Slice axis Live source_axis on_axis axis_iff)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CertifiedBudgetRank (Supports)
open Row314CostedPointed (K)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source rank)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 90000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 4096

theorem chart (z : ℕ) : (5889309568786+7044820107264*z)%18345885696=280260370 :=
  Row314NeighbourSources.chart (on_axis z)

theorem price (z : ℕ) (h : Shield (5889309568786+7044820107264*z)) :
    Row314PrepaidFrontier.old (5889309568786+7044820107264*z) =
      K*(2^30*(5889309568786+7044820107264*z)) :=
  Ray40ChartClassSource.shield_price Extra (chart z) h

def Covered : Prop := ∀ z, Shield (axis z) → Supports old (axis z) (old (axis z))

theorem paid_at (cover : Covered) {h : ℕ} (src : Source h) (here : Slice (parent h)) :
    Supports old (parent h) (old (parent h)) := by
  obtain ⟨z,hz,live⟩ := source_axis src here
  rw [hz]
  exact cover z ((axis_iff z).mpr live)

theorem pay (cover : Covered) {h : ℕ} (src : Source h) (here : Slice (parent h))
    {P : ℕ → Prop} (inv : Inv P) : Below rank P (parent h) → Q P (parent h) :=
  (Row314CriticalHead.step inv _).mp (paid_at cover src here P inv)

/-- Extra exact exclusions can be added without reopening this entire slice. -/
def Remaining (excluded P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t) →
    ¬Slice (parent h) → ¬excluded (parent h) → Below rank P (parent h) → Q P (parent h)

theorem reduction (cover : Covered) {excluded P : ℕ → Prop}
    (skip : ∀ b, excluded b → Supports old b (old b)) (inv : Inv P) :
    Row314Ray29Pivots.Remaining P ↔ Remaining excluded P := by
  refine ⟨fun prev h ok miss _ _ => prev h ok miss,?_⟩
  rintro rest h ⟨j,c,m,f⟩ miss
  by_cases here : Slice (parent h)
  · exact pay cover f.kept.1.original.1.1 here inv
  by_cases out : excluded (parent h)
  · exact (Row314CriticalHead.step inv _).mp (skip _ out P inv)
  exact rest h ⟨j,c,m,f⟩ miss here out

theorem off_slice_iff (cover : Covered) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (fun _ => False) ReachesOne :=
  Row314Ray29Pivots.open_steps_iff.trans
    (reduction cover (excluded:=fun _ => False) (fun _ h => h.elim) reachesOne_shortcut_invariant)

#print axioms chart
#print axioms price
#print axioms paid_at
#print axioms pay
#print axioms reduction
#print axioms off_slice_iff
end CollatzConjecture.Row314Axis40Price

namespace CollatzConjecture.Axis40Deck
open Row314CycleDeck (Permit inside donor pair via127)
open Row314PositiveFloor (Ticket)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 90000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 4096

def g908 : Permit := pair .of729_600 0 .of243_130 7 ⟨322,1024⟩ ⟨36558507826,115964116992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g909 : Permit := pair .of729_170 0 .of729_257 17 ⟨2546,4096⟩ ⟨72116130610,115964116992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g910 : Permit := pair .of729_114 0 .of6561_342 2 ⟨915,1024⟩ ⟨103751257906,115964116992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g911 : Permit := pair .of729_212 0 .of729_269 0 ⟨2756,8192⟩ ⟨52042125106,154618822656⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g912 : Permit := pair .of729_170 0 .of729_328 0 ⟨2285,8192⟩ ⟨64726815538,231928233984⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g913 : Permit := pair .of729_413 0 .of729_328 0 ⟨7747,8192⟩ ⟨219345638194,231928233984⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g914 : Permit := pair .of729_212 0 .of243_206 0 ⟨7794,16384⟩ ⟨147131191090,309237645312⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g915 : Permit := pair .of729_13 0 .of243_122 12 ⟨274,512⟩ ⟨166105326898,309237645312⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g916 : Permit := pair .of729_90 0 .of729_328 0 ⟨6589,8192⟩ ⟨248768837938,309237645312⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g917 : Permit := pair .of729_220 0 .of729_153 15 ⟨30829,32768⟩ ⟨290951232562,309237645312⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g918 : Permit := inside .b41472_21682Path 5 ⟨172647882802,330225942528⟩ (by decide +kernel) (by decide +kernel)
def g919 : Permit := pair .of729_357 0 .of2187_1587 8 ⟨2229,3072⟩ ⟨252481277746,347892350976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g920 : Permit := inside .b124416_42162Path 4 ⟨141632897842,417942208512⟩ (by decide +kernel) (by decide +kernel)
def g921 : Permit := pair .of729_170 0 .of27_13 23 ⟨2010,16384⟩ ⟨56941138738,463856467968⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g922 : Permit := donor ⟨678889313074,463856467968⟩ (fun u => .gate9 u) (by decide +kernel)
def g923 : Permit := pair .of729_76 0 .of729_176 0 ⟨9212,131072⟩ ⟨43472880946,618475290624⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g924 : Permit := pair .of729_212 0 .of59049_41082 1 ⟨7644,32768⟩ ⟨144300035890,618475290624⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g925 : Permit := pair .of729_220 3 .of2187_492 15 ⟨621,1024⟩ ⟨375857809714,618475290624⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g926 : Permit := inside .b124416_103090Path 12 ⟨576522666802,695784701952⟩ (by decide +kernel) (by decide +kernel)
def g927 : Permit := pair .of729_600 0 .of243_157 2 ⟨2593,8192⟩ ⟨293740646194,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g928 : Permit := pair .of729_656 0 .of2187_21 8 ⟨24273,32768⟩ ⟨687231783730,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g929 : Permit := pair .of729_656 0 .of729_435 0 ⟨31850,32768⟩ ⟨901748413234,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g930 : Permit := pair .of729_114 0 .of243_157 2 ⟨8054,8192⟩ ⟨912215936818,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g931 : Permit := pair .of729_656 0 .of243_189 25 ⟨32273,32768⟩ ⟨913724199730,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g932 : Permit := inside .b41472_34660Path 12 ⟨785915642674,940369969152⟩ (by decide +kernel) (by decide +kernel)
def g933 : Permit := pair .of729_220 2 .of729_507 8 ⟨1839,2048⟩ ⟨937832493106,1043677052928⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g934 : Permit := inside .b124416_73906Path 7 ⟨697467209266,1174136684544⟩ (by decide +kernel) (by decide +kernel)
def g935 : Permit := pair .of729_212 0 .of729_476 0 ⟨19925,65536⟩ ⟨376096149298,1236950581248⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g936 : Permit := pair .of729_90 0 .of729_238 0 ⟨30624,32768⟩ ⟨1156059707698,1236950581248⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g937 : Permit := pair .of729_220 0 .of243_22 1 ⟨126772,131072⟩ ⟨1196382977074,1236950581248⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g938 : Permit := pair .of729_170 0 .of729_498 2 ⟨12688,65536⟩ ⟨359251890994,1855425871872⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g939 : Permit := pair .of729_170 0 .of6561_1271 0 ⟨31066,65536⟩ ⟨879561593650,1855425871872⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g940 : Permit := pair .of729_170 0 .of729_348 0 ⟨60004,65536⟩ ⟨1698841285426,1855425871872⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g941 : Permit := pair .of729_600 0 .of243_212 19 ⟨15953,16384⟩ ⟨1806709985074,1855425871872⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g942 : Permit := inside .b124416_103090Path 1 ⟨1641738401074,1981355655168⟩ (by decide +kernel) (by decide +kernel)
def g943 : Permit := inside .b124416_37554Path 3 ⟨630056385586,2087354105856⟩ (by decide +kernel) (by decide +kernel)
def g944 : Permit := pair .of729_76 0 .of729_155 11 ⟨191456,524288⟩ ⟨903407961394,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g945 : Permit := pair .of729_220 0 .of729_105 0 ⟨106850,262144⟩ ⟨1008375397426,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g946 : Permit := pair .of729_87 0 .of81_25 0 ⟨6093,8192⟩ ⟨1840362476338,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g947 : Permit := pair .of729_87 0 .of243_157 2 ⟨6537,8192⟩ ⟨1974445986610,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g948 : Permit := pair .of729_212 0 .of729_132 0 ⟨126069,131072⟩ ⟨2379497066290,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g949 : Permit := inside .b124416_106674Path 2 ⟨2684546283826,3131031158784⟩ (by decide +kernel) (by decide +kernel)
def g950 : Permit := pair .of729_212 0 .of729_110 0 ⟨39968,262144⟩ ⟨754395107122,4947802324992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g951 : Permit := pair .of729_90 0 .of729_132 0 ⟨28799,131072⟩ ⟨1087168264498,4947802324992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g952 : Permit := pair .of6561_3669 0 .of81_73 0 ⟨59,128⟩ ⟨2340899412274,4947802324992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g953 : Permit := pair .of729_90 0 .of243_65 2 ⟨72422,131072⟩ ⟨2733881375026,4947802324992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g954 : Permit := pair .of729_13 7 .of243_0 12 ⟨63,64⟩ ⟨4949196051250,4947802324992⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g955 : Permit := pair .of729_185 20 .of81_28 1 ⟨0,16⟩ ⟨436245663538,5566277615616⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g956 : Permit := pair .of729_656 0 .of243_157 0 ⟨79702,262144⟩ ⟨2256512799538,7421703487488⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g957 : Permit := pair .of729_413 0 .of243_84 0 ⟨193226,262144⟩ ⟨5470543991602,7421703487488⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g958 : Permit := pair .of729_656 0 .of729_334 0 ⟨235698,262144⟩ ⟨6673001665330,7421703487488⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g959 : Permit := inside .b41472_10468Path 8 ⟨2107544292658,8349416423424⟩ (by decide +kernel) (by decide +kernel)
def g960 : Permit := inside .b124416_73906Path 2 ⟨4959766817074,8349416423424⟩ (by decide +kernel) (by decide +kernel)
def g961 : Permit := inside .b41472_34660Path 4 ⟨7850292267826,9393093476352⟩ (by decide +kernel) (by decide +kernel)
def g962 : Permit := inside .b124416_49842Path 11 ⟨4762504433458,11888133931008⟩ (by decide +kernel) (by decide +kernel)
def g963 : Permit := inside .b124416_6322Path 7 ⟨636422369842,12524124635136⟩ (by decide +kernel) (by decide +kernel)
def g964 : Permit := inside .b124416_6322Path 2 ⟨636422501170,12524124635136⟩ (by decide +kernel) (by decide +kernel)
def g965 : Permit := pair .of729_413 0 .of729_2 7 ⟨84164,524288⟩ ⟨2382829507378,14843406974976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g966 : Permit := pair .of729_600 0 .of6561_3234 0 ⟨36227,131072⟩ ⟨4102663606066,14843406974976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g967 : Permit := pair .of729_357 0 .of729_314 0 ⟨71816,131072⟩ ⟨8132945153842,14843406974976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g968 : Permit := pair .of729_67 0 .of243_23 0 ⟨2275,4096⟩ ⟨8248281587506,14843406974976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g969 : Permit := inside .b124416_60594Path 7 ⟨7719832530226,15850845241344⟩ (by decide +kernel) (by decide +kernel)
def g970 : Permit := inside .b124416_6322Path 13 ⟨954633268018,18786186952704⟩ (by decide +kernel) (by decide +kernel)
def g971 : Permit := inside .b41472_9394Path 3 ⟨4255468360498,18786186952704⟩ (by decide +kernel) (by decide +kernel)
def g972 : Permit := inside .b41472_10468Path 7 ⟨4741974659890,18786186952704⟩ (by decide +kernel) (by decide +kernel)
def g973 : Permit := inside .b124416_42162Path 3 ⟨6366291902002,18786186952704⟩ (by decide +kernel) (by decide +kernel)
def g974 : Permit := pair .of729_76 0 .of729_221 1 ⟨473532,4194304⟩ ⟨2234409518386,19791209299968⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g975 : Permit := inside .b41472_3762Path 2 ⟨1819929113650,20061226008576⟩ (by decide +kernel) (by decide +kernel)
def g976 : Permit := inside .b124416_89266Path 4 ⟨15163602421042,21134460321792⟩ (by decide +kernel) (by decide +kernel)
def g977 : Permit := inside .b41472_10468Path 10 ⟨6001561677106,23776267862016⟩ (by decide +kernel) (by decide +kernel)
def g978 : Permit := inside .b124416_9906Path 2 ⟨1994398400818,25048249270272⟩ (by decide +kernel) (by decide +kernel)
def g979 : Permit := inside .b41472_10468Path 11 ⟨7112961987634,28179280429056⟩ (by decide +kernel) (by decide +kernel)
def g980 : Permit := pair .of729_13 9 .of81_28 0 ⟨43,256⟩ ⟨5742575700274,33397665693696⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g981 : Permit := pair .of729_90 0 .of2187_2182 0 ⟨674594,1048576⟩ ⟨25465113229618,39582418599936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g982 : Permit := inside .b124416_73906Path 1 ⟨25108819513138,42268920643584⟩ (by decide +kernel) (by decide +kernel)
def g983 : Permit := inside .b41472_34660Path 7 ⟨35326315201330,42268920643584⟩ (by decide +kernel) (by decide +kernel)
def g984 : Permit := inside .b41472_10468Path 9 ⟨14225923975474,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def g985 : Permit := inside .b124416_42162Path 2 ⟨19098875708722,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def g986 : Permit := inside .b124416_49842Path 4 ⟨22577798845234,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def g987 : Permit := inside .b124416_60594Path 8 ⟨27448293440818,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def g988 : Permit := inside .b124416_103090Path 3 ⟨46698336741682,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def g989 : Permit := pair .of729_114 0 .of729_402 0 ⟨193138,524288⟩ ⟨21872277098290,59373627899904⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g990 : Permit := inside .b41472_3762Path 6 ⟨6817036718386,75144747810816⟩ (by decide +kernel) (by decide +kernel)
def g991 : Permit := inside .b41472_21682Path 2 ⟨39286984962610,75144747810816⟩ (by decide +kernel) (by decide +kernel)
def g992 : Permit := inside .b41472_3762Path 9 ⟨7669165657906,84537841287168⟩ (by decide +kernel) (by decide +kernel)
def g993 : Permit := pair .of729_48 6 .of729_257 17 ⟨3580,4096⟩ ⟨77864092701490,89060441849856⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g994 : Permit := inside .b41472_1714Path 13 ⟨4659271446322,112717121716224⟩ (by decide +kernel) (by decide +kernel)
def g995 : Permit := inside .b41472_34660Path 8 ⟨94203507202354,112717121716224⟩ (by decide +kernel) (by decide +kernel)
def g996 : Permit := inside .b41472_31204Path 12 ⟨95411709102898,126806761930752⟩ (by decide +kernel) (by decide +kernel)
def g997 : Permit := inside .b124416_114354Path 7 ⟨131120664855346,142657607172096⟩ (by decide +kernel) (by decide +kernel)
def g998 : Permit := inside .b41472_3762Path 17 ⟨14559431297842,160489808068608⟩ (by decide +kernel) (by decide +kernel)
def g999 : Permit := inside .b41472_1714Path 12 ⟨6988907169586,169075682574336⟩ (by decide +kernel) (by decide +kernel)
def g1000 : Permit := pair .of729_653 1 .of81_28 1 ⟨12,16⟩ ⟨146841624612658,169075682574336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1001 : Permit := inside .b124416_103090Path 13 ⟨157606884038962,190210142896128⟩ (by decide +kernel) (by decide +kernel)
def g1002 : Permit := inside .b124416_89266Path 2 ⟨161745092506162,225434243432448⟩ (by decide +kernel) (by decide +kernel)
def g1003 : Permit := inside .b41472_1714Path 11 ⟨13977814339378,338151365148672⟩ (by decide +kernel) (by decide +kernel)
def g1004 : Permit := inside .b41472_3762Path 11 ⟨30676662618418,338151365148672⟩ (by decide +kernel) (by decide +kernel)
def g1005 : Permit := inside .b124416_89266Path 5 ⟨242617638693682,338151365148672⟩ (by decide +kernel) (by decide +kernel)
def g1006 : Permit := inside .b124416_73906Path 4 ⟨225979375804210,380420285792256⟩ (by decide +kernel) (by decide +kernel)
def g1007 : Permit := inside .b41472_34660Path 6 ⟨317936836813618,380420285792256⟩ (by decide +kernel) (by decide +kernel)
def g1008 : Permit := pair .of729_114 0 .of2187_1453 0 ⟨2514242,4194304⟩ ⟨284728503471922,474989023199232⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1009 : Permit := inside .b124416_103090Path 18 ⟨420285023336242,507227047723008⟩ (by decide +kernel) (by decide +kernel)
def g1010 : Permit := pair .of19683_19383 0 .of729_269 0 ⟨1181,8192⟩ ⟨91455855842098,633318697598976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1011 : Permit := pair .of729_90 0 .of243_223 0 ⟨3035974,16777216⟩ ⟨114604223445298,633318697598976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1012 : Permit := inside .b124416_73906Path 5 ⟨381340196669746,641959232274432⟩ (by decide +kernel) (by decide +kernel)
def g1013 : Permit := inside .b41472_34660Path 11 ⟨565221043159858,676302730297344⟩ (by decide +kernel) (by decide +kernel)
def g1014 : Permit := inside .b41472_34660Path 5 ⟨565221043224370,676302730297344⟩ (by decide +kernel) (by decide +kernel)
def g1015 : Permit := pair .of729_656 0 .of2187_1618 0 ⟨21575173,33554432⟩ ⟨610826657780530,949978046398464⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1016 : Permit := pair .of729_600 0 .of2187_1572 0 ⟨6026436,8388608⟩ ⟨682471117983538,949978046398464⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1017 : Permit := inside .b124416_73906Path 6 ⟨602611668808498,1014454095446016⟩ (by decide +kernel) (by decide +kernel)
def g1018 : Permit := inside .b124416_103090Path 2 ⟨945641319019570,1141260857376768⟩ (by decide +kernel) (by decide +kernel)

/-- Entries 543 through 564 of the input deck are unused on this axis. -/
def choose (i : ℕ) : Permit :=
  if i < 543 then Row314LineNineDeck.choose i else
  if i < 908 then Row314LineNineDeck.choose (i+22) else
  if i < 963 then
    if i < 935 then
      if i < 921 then
        if i < 914 then
          if i < 911 then
            if i < 909 then
              g908
            else
              if i < 910 then
                g909
              else
                g910
          else
            if i < 912 then
              g911
            else
              if i < 913 then
                g912
              else
                g913
        else
          if i < 917 then
            if i < 915 then
              g914
            else
              if i < 916 then
                g915
              else
                g916
          else
            if i < 919 then
              if i < 918 then
                g917
              else
                g918
            else
              if i < 920 then
                g919
              else
                g920
      else
        if i < 928 then
          if i < 924 then
            if i < 922 then
              g921
            else
              if i < 923 then
                g922
              else
                g923
          else
            if i < 926 then
              if i < 925 then
                g924
              else
                g925
            else
              if i < 927 then
                g926
              else
                g927
        else
          if i < 931 then
            if i < 929 then
              g928
            else
              if i < 930 then
                g929
              else
                g930
          else
            if i < 933 then
              if i < 932 then
                g931
              else
                g932
            else
              if i < 934 then
                g933
              else
                g934
    else
      if i < 949 then
        if i < 942 then
          if i < 938 then
            if i < 936 then
              g935
            else
              if i < 937 then
                g936
              else
                g937
          else
            if i < 940 then
              if i < 939 then
                g938
              else
                g939
            else
              if i < 941 then
                g940
              else
                g941
        else
          if i < 945 then
            if i < 943 then
              g942
            else
              if i < 944 then
                g943
              else
                g944
          else
            if i < 947 then
              if i < 946 then
                g945
              else
                g946
            else
              if i < 948 then
                g947
              else
                g948
      else
        if i < 956 then
          if i < 952 then
            if i < 950 then
              g949
            else
              if i < 951 then
                g950
              else
                g951
          else
            if i < 954 then
              if i < 953 then
                g952
              else
                g953
            else
              if i < 955 then
                g954
              else
                g955
        else
          if i < 959 then
            if i < 957 then
              g956
            else
              if i < 958 then
                g957
              else
                g958
          else
            if i < 961 then
              if i < 960 then
                g959
              else
                g960
            else
              if i < 962 then
                g961
              else
                g962
  else
    if i < 991 then
      if i < 977 then
        if i < 970 then
          if i < 966 then
            if i < 964 then
              g963
            else
              if i < 965 then
                g964
              else
                g965
          else
            if i < 968 then
              if i < 967 then
                g966
              else
                g967
            else
              if i < 969 then
                g968
              else
                g969
        else
          if i < 973 then
            if i < 971 then
              g970
            else
              if i < 972 then
                g971
              else
                g972
          else
            if i < 975 then
              if i < 974 then
                g973
              else
                g974
            else
              if i < 976 then
                g975
              else
                g976
      else
        if i < 984 then
          if i < 980 then
            if i < 978 then
              g977
            else
              if i < 979 then
                g978
              else
                g979
          else
            if i < 982 then
              if i < 981 then
                g980
              else
                g981
            else
              if i < 983 then
                g982
              else
                g983
        else
          if i < 987 then
            if i < 985 then
              g984
            else
              if i < 986 then
                g985
              else
                g986
          else
            if i < 989 then
              if i < 988 then
                g987
              else
                g988
            else
              if i < 990 then
                g989
              else
                g990
    else
      if i < 1005 then
        if i < 998 then
          if i < 994 then
            if i < 992 then
              g991
            else
              if i < 993 then
                g992
              else
                g993
          else
            if i < 996 then
              if i < 995 then
                g994
              else
                g995
            else
              if i < 997 then
                g996
              else
                g997
        else
          if i < 1001 then
            if i < 999 then
              g998
            else
              if i < 1000 then
                g999
              else
                g1000
          else
            if i < 1003 then
              if i < 1002 then
                g1001
              else
                g1002
            else
              if i < 1004 then
                g1003
              else
                g1004
      else
        if i < 1012 then
          if i < 1008 then
            if i < 1006 then
              g1005
            else
              if i < 1007 then
                g1006
              else
                g1007
          else
            if i < 1010 then
              if i < 1009 then
                g1008
              else
                g1009
            else
              if i < 1011 then
                g1010
              else
                g1011
        else
          if i < 1015 then
            if i < 1013 then
              g1012
            else
              if i < 1014 then
                g1013
              else
                g1014
          else
            if i < 1017 then
              if i < 1016 then
                g1015
              else
                g1016
            else
              if i < 1018 then
                g1017
              else
                g1018

theorem paid (i t : ℕ) : Ticket (value (choose i).form t) := (choose i).paid t

#print axioms paid
end CollatzConjecture.Axis40Deck
