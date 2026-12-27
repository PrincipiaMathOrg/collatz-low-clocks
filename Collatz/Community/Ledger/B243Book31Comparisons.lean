import Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer

/-! # The 297 b243_31 comparisons on the current rank (n-4e90ddf481)

Caller `C = 191683378+169869312j` (gate 22 of `Row314FootRank.b243_31`) and helper
`A = 127788850+113246208j` (gate 0) share the companion-six source `B = 1263538+1119744j`,
whose ordinal `274+243j` is `31 mod 81`, so outside `Selected`. Both are Foot and SixDonor,
hence Kept'. Every C lies in the slice `21814066 mod 28311552` of
`SignedCycleSeventhNoFloor.not_floor`, so `joint L C = 2^65 C`; its guard index is
`1275 mod 4096` (the same guard as the b243_112 transfer); the helper costs at most `2^65 A`,
and `A < C` (indeed `2C-3A=206`).
For each listed progression `j = start + step*z` both straight contacts
`T^k1 C = T^k2 A`, `T^k3 (9C-1) = T^k4 (9A-1)` hold for all `z` (literal affine certificates,
template `B243Gate4Comparisons`), giving `Row314CommonRank.Paid (joint L) h` with
`Explicit' h`, at every `L`.
-/

namespace CollatzConjecture.B243Book31Comparisons
open Function
open ThreeHeightSixGateCertificates (Gate value)
open Row314FootRank (b243_31 Foot)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (joint Kept')
open Row314StratifiedPrice (Floor)
open private along upper_chart kept fiveLive named_off from Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1300

structure Cell where
  start : ℕ
  step : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ

abbrev caller (j : ℕ) := 191683378+169869312*j
abbrev helper (j : ℕ) := 127788850+113246208*j
abbrev source (j : ℕ) := 1263538+1119744*j

def p0 : List Cell := [
  ⟨3455,4096,33,34,28,29⟩,
  ⟨2431,8192,34,35,28,29⟩,
  ⟨3967,16384,35,36,28,29⟩,
  ⟨12387,16384,35,36,28,29⟩,
  ⟨12671,16384,35,36,28,29⟩,
  ⟨3939,32768,36,37,28,29⟩,
  ⟨8063,32768,36,37,28,29⟩,
  ⟨13951,32768,36,37,28,29⟩,
  ⟨16483,32768,36,37,28,29⟩,
  ⟨24959,32768,36,37,28,29⟩,
  ⟨2147,65536,37,38,28,29⟩,
  ⟨5759,65536,37,38,28,29⟩,
  ⟨19967,65536,37,38,28,29⟩,
  ⟨23551,65536,37,38,28,29⟩,
  ⟨26751,65536,37,38,28,29⟩,
  ⟨32639,65536,37,38,28,29⟩,
  ⟨33151,65536,37,38,28,29⟩,
  ⟨36451,65536,37,38,28,29⟩,
  ⟨41059,65536,37,38,28,29⟩,
  ⟨42879,65536,37,38,28,29⟩,
  ⟨61283,65536,37,38,28,29⟩,
  ⟨12131,131072,38,39,28,29⟩,
  ⟨20067,131072,38,39,28,29⟩,
  ⟨26495,131072,38,39,28,29⟩,
  ⟨36863,131072,38,39,28,29⟩]

def p1 : List Cell := [
  ⟨40063,131072,38,39,28,29⟩,
  ⟨49023,131072,38,39,28,29⟩,
  ⟨50815,131072,38,39,28,29⟩,
  ⟨54527,131072,38,39,28,29⟩,
  ⟨57443,131072,38,39,28,29⟩,
  ⟨68479,131072,38,39,28,29⟩,
  ⟨72703,131072,38,39,28,29⟩,
  ⟨73571,131072,38,39,28,29⟩,
  ⟨75903,131072,38,39,28,29⟩,
  ⟨82303,131072,38,39,28,29⟩,
  ⟨87679,131072,38,39,28,29⟩,
  ⟨90723,131072,38,39,28,29⟩,
  ⟨100607,131072,38,39,28,29⟩,
  ⟨101475,131072,38,39,28,29⟩,
  ⟨101887,131072,38,39,28,29⟩,
  ⟨116835,131072,38,39,28,29⟩,
  ⟨125439,131072,38,39,28,29⟩,
  ⟨2303,262144,39,40,28,29⟩,
  ⟨16255,262144,39,40,28,29⟩,
  ⟨18531,262144,39,40,28,29⟩,
  ⟨21759,262144,39,40,28,29⟩,
  ⟨24675,262144,39,40,28,29⟩,
  ⟨46691,262144,39,40,28,29⟩,
  ⟨52835,262144,39,40,28,29⟩,
  ⟨65791,262144,39,40,28,29⟩]

def p2 : List Cell := [
  ⟨68707,262144,39,40,28,29⟩,
  ⟨77567,262144,39,40,28,29⟩,
  ⟨77795,262144,39,40,28,29⟩,
  ⟨83583,262144,39,40,28,29⟩,
  ⟨92671,262144,39,40,28,29⟩,
  ⟨106339,262144,39,40,28,29⟩,
  ⟨108287,262144,39,40,28,29⟩,
  ⟨116607,262144,39,40,28,29⟩,
  ⟨131939,262144,39,40,28,29⟩,
  ⟨141411,262144,39,40,28,29⟩,
  ⟨147071,262144,39,40,28,29⟩,
  ⟨151679,262144,39,40,28,29⟩,
  ⟨153443,262144,39,40,28,29⟩,
  ⟨162815,262144,39,40,28,29⟩,
  ⟨166015,262144,39,40,28,29⟩,
  ⟨166783,262144,39,40,28,29⟩,
  ⟨173439,262144,39,40,28,29⟩,
  ⟨175715,262144,39,40,28,29⟩,
  ⟨185983,262144,39,40,28,29⟩,
  ⟨190335,262144,39,40,28,29⟩,
  ⟨194915,262144,39,40,28,29⟩,
  ⟨200191,262144,39,40,28,29⟩,
  ⟨200703,262144,39,40,28,29⟩,
  ⟨203903,262144,39,40,28,29⟩,
  ⟨212223,262144,39,40,28,29⟩]

def p3 : List Cell := [
  ⟨236543,262144,39,40,28,29⟩,
  ⟨239743,262144,39,40,28,29⟩,
  ⟨241151,262144,39,40,28,29⟩,
  ⟨241507,262144,39,40,28,29⟩,
  ⟨246143,262144,39,40,28,29⟩,
  ⟨254563,262144,39,40,28,29⟩,
  ⟨6783,524288,40,41,28,29⟩,
  ⟨12259,524288,40,41,28,29⟩,
  ⟨15615,524288,40,41,28,29⟩,
  ⟨18047,524288,40,41,28,29⟩,
  ⟨40803,524288,40,41,28,29⟩,
  ⟨44899,524288,40,41,28,29⟩,
  ⟨56191,524288,40,41,28,29⟩,
  ⟨66403,524288,40,41,28,29⟩,
  ⟨68223,524288,40,41,28,29⟩,
  ⟨82047,524288,40,41,28,29⟩,
  ⟨84863,524288,40,41,28,29⟩,
  ⟨87295,524288,40,41,28,29⟩,
  ⟨92515,524288,40,41,28,29⟩,
  ⟨117859,524288,40,41,28,29⟩,
  ⟨121699,524288,40,41,28,29⟩,
  ⟨122723,524288,40,41,28,29⟩,
  ⟨124799,524288,40,41,28,29⟩,
  ⟨143103,524288,40,41,28,29⟩,
  ⟨163839,524288,40,41,28,29⟩]

def p4 : List Cell := [
  ⟨171007,524288,40,41,28,29⟩,
  ⟨174207,524288,40,41,28,29⟩,
  ⟨175615,524288,40,41,28,29⟩,
  ⟨180607,524288,40,41,28,29⟩,
  ⟨186467,524288,40,41,28,29⟩,
  ⟨189027,524288,40,41,28,29⟩,
  ⟨206947,524288,40,41,28,29⟩,
  ⟨226687,524288,40,41,28,29⟩,
  ⟨232319,524288,40,41,28,29⟩,
  ⟨234339,524288,40,41,28,29⟩,
  ⟨244223,524288,40,41,28,29⟩,
  ⟨249443,524288,40,41,28,29⟩,
  ⟨251519,524288,40,41,28,29⟩,
  ⟨262399,524288,40,41,28,29⟩,
  ⟨265727,524288,40,41,28,29⟩,
  ⟨270079,524288,40,41,28,29⟩,
  ⟨270947,524288,40,41,28,29⟩,
  ⟨272895,524288,40,41,28,29⟩,
  ⟨304895,524288,40,41,28,29⟩,
  ⟨325503,524288,40,41,28,29⟩,
  ⟨343551,524288,40,41,28,29⟩,
  ⟨343679,524288,40,41,28,29⟩,
  ⟨343935,524288,40,41,28,29⟩,
  ⟨348159,524288,40,41,28,29⟩,
  ⟨350051,524288,40,41,28,29⟩]

def p5 : List Cell := [
  ⟨351359,524288,40,41,28,29⟩,
  ⟨352355,524288,40,41,28,29⟩,
  ⟨355071,524288,40,41,28,29⟩,
  ⟨370047,524288,40,41,28,29⟩,
  ⟨371711,524288,40,41,28,29⟩,
  ⟨374371,524288,40,41,28,29⟩,
  ⟨374911,524288,40,41,28,29⟩,
  ⟨375551,524288,40,41,28,29⟩,
  ⟨384099,524288,40,41,28,29⟩,
  ⟨396387,524288,40,41,28,29⟩,
  ⟨397311,524288,40,41,28,29⟩,
  ⟨400511,524288,40,41,28,29⟩,
  ⟨411903,524288,40,41,28,29⟩,
  ⟨420351,524288,40,41,28,29⟩,
  ⟨444287,524288,40,41,28,29⟩,
  ⟨461055,524288,40,41,28,29⟩,
  ⟨464127,524288,40,41,28,29⟩,
  ⟨468579,524288,40,41,28,29⟩,
  ⟨477283,524288,40,41,28,29⟩,
  ⟨478847,524288,40,41,28,29⟩,
  ⟨479359,524288,40,41,28,29⟩,
  ⟨481663,524288,40,41,28,29⟩,
  ⟨482915,524288,40,41,28,29⟩,
  ⟨490495,524288,40,41,28,29⟩,
  ⟨492515,524288,40,41,28,29⟩]

def p6 : List Cell := [
  ⟨493183,524288,40,41,28,29⟩,
  ⟨493695,524288,40,41,28,29⟩,
  ⟨503395,524288,40,41,28,29⟩,
  ⟨517987,524288,40,41,28,29⟩,
  ⟨521983,524288,40,41,28,29⟩,
  ⟨522595,524288,40,41,28,29⟩,
  ⟨4095,1048576,41,42,28,29⟩,
  ⟨11775,1048576,41,42,28,29⟩,
  ⟨11875,1048576,41,42,28,29⟩,
  ⟨12031,1048576,41,42,28,29⟩,
  ⟨31075,1048576,41,42,28,29⟩,
  ⟨37503,1048576,41,42,28,29⟩,
  ⟨67839,1048576,41,42,28,29⟩,
  ⟨70911,1048576,41,42,28,29⟩,
  ⟨78463,1048576,41,42,28,29⟩,
  ⟨78947,1048576,41,42,28,29⟩,
  ⟨88447,1048576,41,42,28,29⟩,
  ⟨99299,1048576,41,42,28,29⟩,
  ⟨100195,1048576,41,42,28,29⟩,
  ⟨103267,1048576,41,42,28,29⟩,
  ⟨104959,1048576,41,42,28,29⟩,
  ⟨118755,1048576,41,42,28,29⟩,
  ⟨128767,1048576,41,42,28,29⟩,
  ⟨130175,1048576,41,42,28,29⟩,
  ⟨133887,1048576,41,42,28,29⟩]

def p7 : List Cell := [
  ⟨136319,1048576,41,42,28,29⟩,
  ⟨143331,1048576,41,42,28,29⟩,
  ⟨149119,1048576,41,42,28,29⟩,
  ⟨152063,1048576,41,42,28,29⟩,
  ⟨171875,1048576,41,42,28,29⟩,
  ⟨186211,1048576,41,42,28,29⟩,
  ⟨187263,1048576,41,42,28,29⟩,
  ⟨197475,1048576,41,42,28,29⟩,
  ⟨212479,1048576,41,42,28,29⟩,
  ⟨214911,1048576,41,42,28,29⟩,
  ⟨215935,1048576,41,42,28,29⟩,
  ⟨217087,1048576,41,42,28,29⟩,
  ⟨221283,1048576,41,42,28,29⟩,
  ⟨235107,1048576,41,42,28,29⟩,
  ⟨243299,1048576,41,42,28,29⟩,
  ⟨249983,1048576,41,42,28,29⟩,
  ⟨252771,1048576,41,42,28,29⟩,
  ⟨257663,1048576,41,42,28,29⟩,
  ⟨261119,1048576,41,42,28,29⟩,
  ⟨265315,1048576,41,42,28,29⟩,
  ⟨280831,1048576,41,42,28,29⟩,
  ⟨287715,1048576,41,42,28,29⟩,
  ⟨289279,1048576,41,42,28,29⟩,
  ⟨290687,1048576,41,42,28,29⟩,
  ⟨301823,1048576,41,42,28,29⟩]

def p8 : List Cell := [
  ⟨305279,1048576,41,42,28,29⟩,
  ⟨306687,1048576,41,42,28,29⟩,
  ⟨311679,1048576,41,42,28,29⟩,
  ⟨313215,1048576,41,42,28,29⟩,
  ⟨317539,1048576,41,42,28,29⟩,
  ⟨327523,1048576,41,42,28,29⟩,
  ⟨342399,1048576,41,42,28,29⟩,
  ⟨348287,1048576,41,42,28,29⟩,
  ⟨348771,1048576,41,42,28,29⟩,
  ⟨359423,1048576,41,42,28,29⟩,
  ⟨362111,1048576,41,42,28,29⟩,
  ⟨371327,1048576,41,42,28,29⟩,
  ⟨377443,1048576,41,42,28,29⟩,
  ⟨386915,1048576,41,42,28,29⟩,
  ⟨397411,1048576,41,42,28,29⟩,
  ⟨407139,1048576,41,42,28,29⟩,
  ⟨432739,1048576,41,42,28,29⟩,
  ⟨438115,1048576,41,42,28,29⟩,
  ⟨441215,1048576,41,42,28,29⟩,
  ⟨466175,1048576,41,42,28,29⟩,
  ⟨480511,1048576,41,42,28,29⟩,
  ⟨481123,1048576,41,42,28,29⟩,
  ⟨485731,1048576,41,42,28,29⟩,
  ⟨487423,1048576,41,42,28,29⟩,
  ⟨488319,1048576,41,42,28,29⟩]

def p9 : List Cell := [
  ⟨505983,1048576,41,42,28,29⟩,
  ⟨506623,1048576,41,42,28,29⟩,
  ⟨512383,1048576,41,42,28,29⟩,
  ⟨515171,1048576,41,42,28,29⟩,
  ⟨531583,1048576,41,42,28,29⟩,
  ⟨551167,1048576,41,42,28,29⟩,
  ⟨553727,1048576,41,42,28,29⟩,
  ⟨557055,1048576,41,42,28,29⟩,
  ⟨593023,1048576,41,42,28,29⟩,
  ⟨600163,1048576,41,42,28,29⟩,
  ⟨608355,1048576,41,42,28,29⟩,
  ⟨612835,1048576,41,42,28,29⟩,
  ⟨613987,1048576,41,42,28,29⟩,
  ⟨625535,1048576,41,42,28,29⟩,
  ⟨632447,1048576,41,42,28,29⟩,
  ⟨634851,1048576,41,42,28,29⟩,
  ⟨644735,1048576,41,42,28,29⟩,
  ⟨657407,1048576,41,42,28,29⟩,
  ⟨658943,1048576,41,42,28,29⟩,
  ⟨662143,1048576,41,42,28,29⟩,
  ⟨663295,1048576,41,42,28,29⟩,
  ⟨664163,1048576,41,42,28,29⟩,
  ⟨676579,1048576,41,42,28,29⟩,
  ⟨690687,1048576,41,42,28,29⟩,
  ⟨703587,1048576,41,42,28,29⟩]

def p10 : List Cell := [
  ⟨730495,1048576,41,42,28,29⟩,
  ⟨732259,1048576,41,42,28,29⟩,
  ⟨737151,1048576,41,42,28,29⟩,
  ⟨743395,1048576,41,42,28,29⟩,
  ⟨744575,1048576,41,42,28,29⟩,
  ⟨748287,1048576,41,42,28,29⟩,
  ⟨762111,1048576,41,42,28,29⟩,
  ⟨764003,1048576,41,42,28,29⟩,
  ⟨773219,1048576,41,42,28,29⟩,
  ⟨780159,1048576,41,42,28,29⟩,
  ⟨788607,1048576,41,42,28,29⟩,
  ⟨826367,1048576,41,42,28,29⟩,
  ⟨834815,1048576,41,42,28,29⟩,
  ⟨844387,1048576,41,42,28,29⟩,
  ⟨861795,1048576,41,42,28,29⟩,
  ⟨865123,1048576,41,42,28,29⟩,
  ⟨872063,1048576,41,42,28,29⟩,
  ⟨881919,1048576,41,42,28,29⟩,
  ⟨882047,1048576,41,42,28,29⟩,
  ⟨884991,1048576,41,42,28,29⟩,
  ⟨886911,1048576,41,42,28,29⟩,
  ⟨889599,1048576,41,42,28,29⟩,
  ⟨896611,1048576,41,42,28,29⟩,
  ⟨899583,1048576,41,42,28,29⟩,
  ⟨904803,1048576,41,42,28,29⟩]

def p11 : List Cell := [
  ⟨907619,1048576,41,42,28,29⟩,
  ⟨915811,1048576,41,42,28,29⟩,
  ⟨916095,1048576,41,42,28,29⟩,
  ⟨917759,1048576,41,42,28,29⟩,
  ⟨927487,1048576,41,42,28,29⟩,
  ⟨928255,1048576,41,42,28,29⟩,
  ⟨929919,1048576,41,42,28,29⟩,
  ⟨933119,1048576,41,42,28,29⟩,
  ⟨951139,1048576,41,42,28,29⟩,
  ⟨960255,1048576,41,42,28,29⟩,
  ⟨962303,1048576,41,42,28,29⟩,
  ⟨966271,1048576,41,42,28,29⟩,
  ⟨980863,1048576,41,42,28,29⟩,
  ⟨985727,1048576,41,42,28,29⟩,
  ⟨991231,1048576,41,42,28,29⟩,
  ⟨999039,1048576,41,42,28,29⟩,
  ⟨999551,1048576,41,42,28,29⟩,
  ⟨1021283,1048576,41,42,28,29⟩,
  ⟨1025407,1048576,41,42,28,29⟩,
  ⟨1026943,1048576,41,42,28,29⟩,
  ⟨1027071,1048576,41,42,28,29⟩,
  ⟨1040227,1048576,41,42,28,29⟩]

/-- The 297 listed progressions (n-4e90ddf481). -/
def cells : List Cell := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11

private abbrev cGate : Gate := ⟨⟨191683378,169869312⟩,21,true⟩
private theorem cMem : cGate∈b243_31 := List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩
private abbrev aGate : Gate := ⟨⟨127788850,113246208⟩,22,false⟩
private theorem aMem : aGate∈b243_31 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩

private theorem cFoot (j : ℕ) : Foot (caller j) := by
  refine ⟨_,.of243_31,cGate,cMem,?_⟩
  change caller j%169869312=191683378%169869312
  exact Nat.add_mul_mod_self_left _ _ _

private theorem aFoot (j : ℕ) : Foot (helper j) := by
  refine ⟨_,.of243_31,aGate,aMem,?_⟩
  change helper j%113246208=127788850%113246208
  exact Nat.add_mul_mod_self_left _ _ _

private theorem earlier (j : ℕ) : Row314ChooseSix.Earlier CheapSix (source j) := by
  have phase : (source j-946)/4608%81=31 := by unfold source; omega
  exact .inr (SignedCycleSeventhWholeTransfer.noSelected phase)

/-- Both outputs are six-donors through the common source `B`. -/
theorem both_donors (j : ℕ) : SixDonor (caller j) ∧ SixDonor (helper j) :=
  ⟨⟨source j,earlier j,⟨⟨1263538,1119744⟩,b243_31,.b243_31,cGate,cMem,j,rfl,rfl⟩⟩,
   ⟨source j,earlier j,⟨⟨1263538,1119744⟩,b243_31,.b243_31,aGate,aMem,j,rfl,rfl⟩⟩⟩

/-- Every caller is off the old Floor: it lies in the `SignedCycleSeventhNoFloor` slice. -/
theorem caller_off_floor (j : ℕ) : ¬Floor LowDonors (caller j) :=
  SignedCycleSeventhNoFloor.not_floor (show caller j%28311552=21814066 by unfold caller; omega)

theorem caller_charged (j L : ℕ) : joint L (caller j)=2^65*caller j := by
  have five : caller j%2304=2098 := by unfold caller; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (caller j) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have off : ¬(2^22:ℕ)∣3*caller j-278 := by
    rintro ⟨k,eq⟩
    unfold caller at eq
    norm_num at eq
    omega
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller j) :=
    ⟨five,nr,.inl (cFoot j),caller_off_floor j,trivial⟩
  rw [show joint L (caller j)=Row314ShieldFloor.price' Allowed (caller j)*caller j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),
    Row314ShieldFloor.off (kept (cFoot j) (both_donors j).1).2,Row314MiddleRaise.old_middle bare] <;> rfl

theorem helper_bounded (j L : ℕ) : joint L (helper j)≤2^65*helper j := by
  have five : helper j%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper j) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper j-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have active := kept (aFoot j) (both_donors j).2
  rw [show joint L (helper j)=Row314ShieldFloor.price' Allowed (helper j)*helper j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper j%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper j%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot j)))

/-- The current-rank comparison at every index where gates 22 and 0 have both straight contacts. -/
theorem paid_of_contacts (j L : ℕ)
    (left : Row314SmallerTransfers.Meets (caller j) (helper j))
    (right : Row314SmallerTransfers.Meets (9*caller j-1) (9*helper j-1)) :
    ∃ h, caller j=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let v := (caller j-2098)/2304
  have form : caller j=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=1275 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot j) (both_donors j).1
  have pos : 0<helper j := by unfold helper; omega
  have unit : helper j%9=1 := by unfold helper; omega
  have size : helper j<caller j := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  rw [form] at left right
  refine Or.inr (Or.inr (Or.inl ⟨helper j,pos,unit,?_,left,right⟩))
  change _<joint L (82+288*(7+8*v))
  rw [←form,caller_charged j L]
  exact (helper_bounded j L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))

private def correct (c : Cell) : Prop :=
  2^c.k1∣169869312*c.step ∧ 2^c.k2∣113246208*c.step ∧
  2^c.k3∣9*169869312*c.step ∧ 2^c.k4∣9*113246208*c.step ∧
  shortcutStep^[c.k1] (caller c.start)=shortcutStep^[c.k2] (helper c.start) ∧
  shortcutSlope c.k1 (caller c.start)*((169869312*c.step)/2^c.k1)=
    shortcutSlope c.k2 (helper c.start)*((113246208*c.step)/2^c.k2) ∧
  shortcutStep^[c.k3] (9*caller c.start-1)=shortcutStep^[c.k4] (9*helper c.start-1) ∧
  shortcutSlope c.k3 (9*caller c.start-1)*((9*169869312*c.step)/2^c.k3)=
    shortcutSlope c.k4 (9*helper c.start-1)*((9*113246208*c.step)/2^c.k4)

private instance (c : Cell) : Decidable (correct c) := by unfold correct; infer_instance

/-- Both affine contacts along one verified progression, for every `z`. -/
private theorem contacts_of_cell (c : Cell) (verified : correct c) (z : ℕ) :
    Row314SmallerTransfers.Meets (caller (c.start+c.step*z)) (helper (c.start+c.step*z)) ∧
    Row314SmallerTransfers.Meets (9*caller (c.start+c.step*z)-1) (9*helper (c.start+c.step*z)-1) := by
  obtain ⟨lc,la,uc,ua,left,ls,right,rs⟩ := verified
  have cc : caller (c.start+c.step*z)=caller c.start+(169869312*c.step)*z := by unfold caller; ring
  have aa : helper (c.start+c.step*z)=helper c.start+(113246208*c.step)*z := by unfold helper; ring
  refine ⟨⟨c.k1,c.k2,?_⟩,?_⟩
  · rw [cc,aa,along _ _ _ _ lc,along _ _ _ _ la,left,ls]
  have cPos : 0<caller c.start := by unfold caller; omega
  have aPos : 0<helper c.start := by unfold helper; omega
  have cu : 9*caller (c.start+c.step*z)-1=
      (9*caller c.start-1)+(9*169869312*c.step)*z := by
    rw [cc]
    simpa only [Nat.mul_assoc] using upper_chart (caller c.start) (169869312*c.step) z cPos
  have au : 9*helper (c.start+c.step*z)-1=
      (9*helper c.start-1)+(9*113246208*c.step)*z := by
    rw [aa]
    simpa only [Nat.mul_assoc] using upper_chart (helper c.start) (113246208*c.step) z aPos
  refine ⟨c.k3,c.k4,?_⟩
  rw [cu,au,along _ _ _ _ uc,along _ _ _ _ ua,right,rs]

private theorem checked0 : p0.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked1 : p1.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked2 : p2.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked3 : p3.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked4 : p4.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked5 : p5.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked6 : p6.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked7 : p7.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked8 : p8.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked9 : p9.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked10 : p10.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked11 : p11.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem cells_checked : cells.all (fun c => decide (correct c)) = true := by
  simp only [cells,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.and_self]

/-- Both straight contacts hold along every listed progression. -/
theorem contacts (c : Cell) (inList : c∈cells) (z : ℕ) :
    Row314SmallerTransfers.Meets (caller (c.start+c.step*z)) (helper (c.start+c.step*z)) ∧
    Row314SmallerTransfers.Meets (9*caller (c.start+c.step*z)-1) (9*helper (c.start+c.step*z)-1) :=
  contacts_of_cell c (of_decide_eq_true (List.all_eq_true.mp cells_checked _ inList)) z

/-- All 297 listed b243_31 progressions are paid at the current rank, at every `L`. -/
theorem paid (c : Cell) (inList : c∈cells) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h :=
  paid_of_contacts _ L (contacts c inList z).1 (contacts c inList z).2

theorem cells_length : cells.length = 297 := by decide

#print axioms both_donors
#print axioms caller_off_floor
#print axioms contacts
#print axioms paid
end CollatzConjecture.B243Book31Comparisons
