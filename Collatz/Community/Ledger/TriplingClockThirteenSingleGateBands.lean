-- Source by @kolpakovalexander (findings note n-e98b39b18f), submitted unchanged.
import Collatz.Community.Ledger.TriplingClockThirteenPhaseTwoBand
import Collatz.Community.Ledger.TriplingClockThirteenPhaseThreeBand

/-! Uniform clock-thirteen routes with exactly one affordable comparison.
The source is a signed donor, the intermediate comparison is taken at its
physical price, and the outgoing arm meets an ordinary initial-interval
donor. The progression construction follows the physical clock certificates;
the binary charge check is the dyadic part of the affine route light test. -/
namespace CollatzConjecture.TriplingClockThirteenSingleGateBands
open Function

structure Entry where
  modulus : ℕ
  residue : ℕ
  seed : ℕ
  factor : ℕ
  child : EarlySignedAffine
  forward : Bool
  donor : EarlySignedAffine
  before : ℕ×ℕ
  afterGate : ℕ×ℕ

def entry (i : Fin 86) : Entry := match i.val with
  | 0 => ⟨81, 10, 16777216, 2, ⟨1864135,2359296⟩, false, ⟨419905,531441⟩, (0,1), (18,0)⟩
  | 1 => ⟨81, 46, 4980736, 2, ⟨1106830,4718592⟩, false, ⟨124660,531441⟩, (1,3), (19,0)⟩
  | 2 => ⟨243, 19, 19136512, 8, ⟨1417519,4718592⟩, false, ⟨478954,1594323⟩, (1,5), (19,0)⟩
  | 3 => ⟨243, 73, 33292288, 8, ⟨4932190,9437184⟩, false, ⟨833248,1594323⟩, (1,6), (20,0)⟩
  | 4 => ⟨243, 136, 49807360, 2, ⟨3689434,4718592⟩, false, ⟨138511,177147⟩, (0,2), (19,0)⟩
  | 5 => ⟨243, 136, 49807360, 8, ⟨7378867,9437184⟩, false, ⟨190,243⟩, (0,5), (20,0)⟩
  | 6 => ⟨243, 163, 56885248, 8, ⟨16854886,18874368⟩, false, ⟨217,243⟩, (0,6), (21,0)⟩
  | 7 => ⟨243, 190, 262144, 2, ⟨38836,9437184⟩, false, ⟨730,177147⟩, (1,4), (20,0)⟩
  | 8 => ⟨729, 28, 85196800, 2, ⟨67315987,150994944⟩, true, ⟨325,729⟩, (0,7), (24,0)⟩
  | 9 => ⟨729, 28, 85196800, 4, ⟨33657994,75497472⟩, false, ⟨236926,531441⟩, (1,8), (23,0)⟩
  | 10 => ⟨729, 46, 153616384, 8, ⟨121375900,150994944⟩, true, ⟨3037823,3779136⟩, (1,10), (22,4)⟩
  | 11 => ⟨729, 55, 92274688, 8, ⟨36454195,75497472⟩, false, ⟨352,729⟩, (1,9), (23,0)⟩
  | 12 => ⟨729, 109, 106430464, 8, ⟨10511650,18874368⟩, false, ⟨295975,531441⟩, (0,6), (21,0)⟩
  | 13 => ⟨729, 118, 45088768, 2, ⟨17812846,75497472⟩, false, ⟨1128493,4782969⟩, (1,7), (23,0)⟩
  | 14 => ⟨729, 199, 66322432, 8, ⟨6550363,18874368⟩, false, ⟨1659934,4782969⟩, (1,7), (21,0)⟩
  | 15 => ⟨729, 208, 4980736, 8, ⟨245962,9437184⟩, false, ⟨4618,177147⟩, (1,6), (20,0)⟩
  | 16 => ⟨729, 235, 12058624, 2, ⟨2381950,37748736⟩, false, ⟨301807,4782969⟩, (0,5), (22,0)⟩
  | 17 => ⟨729, 280, 87556096, 2, ⟨17295031,37748736⟩, false, ⟨2191375,4782969⟩, (1,6), (22,0)⟩
  | 18 => ⟨729, 289, 26214400, 4, ⟨20712610,150994944⟩, false, ⟨656101,4782969⟩, (1,9), (24,0)⟩
  | 19 => ⟨729, 289, 26214400, 8, ⟨2589076,18874368⟩, false, ⟨24301,177147⟩, (1,7), (21,0)⟩
  | 20 => ⟨729, 307, 94633984, 8, ⟨37386262,75497472⟩, false, ⟨361,729⟩, (0,8), (23,0)⟩
  | 21 => ⟨729, 379, 177209344, 4, ⟨140017258,150994944⟩, false, ⟨492805,531441⟩, (2,10), (24,0)⟩
  | 22 => ⟨729, 469, 137101312, 8, ⟨27081739,37748736⟩, false, ⟨523,729⟩, (0,7), (22,0)⟩
  | 23 => ⟨729, 514, 21495808, 8, ⟨4246084,37748736⟩, false, ⟨59779,531441⟩, (0,7), (22,0)⟩
  | 24 => ⟨729, 559, 96993280, 2, ⟨9579583,18874368⟩, false, ⟨2427571,4782969⟩, (0,4), (21,0)⟩
  | 25 => ⟨729, 568, 35651584, 2, ⟨1760572,9437184⟩, false, ⟨99145,531441⟩, (0,3), (20,0)⟩
  | 26 => ⟨729, 577, 165412864, 8, ⟨130696579,150994944⟩, false, ⟨631,729⟩, (1,10), (24,0)⟩
  | 27 => ⟨729, 604, 172490752, 8, ⟨34072246,37748736⟩, false, ⟨4317139,4782969⟩, (1,8), (22,0)⟩
  | 28 => ⟨729, 649, 56885248, 2, ⟨5618296,18874368⟩, false, ⟨158194,531441⟩, (1,5), (21,0)⟩
  | 29 => ⟨729, 676, 63963136, 4, ⟨50538772,150994944⟩, false, ⟨177877,531441⟩, (1,9), (24,0)⟩
  | 30 => ⟨729, 703, 71041024, 8, ⟨56131174,150994944⟩, false, ⟨271,729⟩, (1,10), (24,0)⟩
  | 31 => ⟨2187, 46, 344719360, 8, ⟨181580563,301989888⟩, true, ⟨1315,2187⟩, (1,11), (25,0)⟩
  | 32 => ⟨2187, 55, 474480640, 4, ⟨249932188,301989888⟩, false, ⟨11875411,14348907⟩, (2,11), (25,0)⟩
  | 33 => ⟨2187, 82, 290455552, 8, ⟨38249290,75497472⟩, false, ⟨807733,1594323⟩, (1,9), (23,0)⟩
  | 34 => ⟨2187, 109, 106430464, 4, ⟨28031068,150994944⟩, false, ⟨295975,1594323⟩, (1,9), (24,0)⟩
  | 35 => ⟨2187, 154, 181927936, 2, ⟨11978794,37748736⟩, false, ⟨18739,59049⟩, (0,5), (22,0)⟩
  | 36 => ⟨2187, 181, 571211776, 8, ⟨150442606,150994944⟩, false, ⟨14296420,14348907⟩, (1,10), (24,0)⟩
  | 37 => ⟨2187, 217, 516947968, 8, ⟨136150903,150994944⟩, false, ⟨1972,2187⟩, (0,9), (24,0)⟩
  | 38 => ⟨2187, 226, 73400320, 2, ⟨38663542,301989888⟩, false, ⟨1837081,14348907⟩, (1,9), (25,0)⟩
  | 39 => ⟨2187, 352, 170131456, 2, ⟨22404142,75497472⟩, false, ⟨473122,1594323⟩, (0,6), (23,0)⟩
  | 40 => ⟨2187, 388, 115867648, 8, ⟨30516580,150994944⟩, false, ⟨322219,1594323⟩, (0,9), (24,0)⟩
  | 41 => ⟨2187, 424, 61603840, 8, ⟨8112439,75497472⟩, false, ⟨1541836,14348907⟩, (1,9), (23,0)⟩
  | 42 => ⟨2187, 433, 191365120, 8, ⟨12600172,37748736⟩, false, ⟨532171,1594323⟩, (0,7), (22,0)⟩
  | 43 => ⟨2187, 451, 450887680, 2, ⟨118752310,150994944⟩, false, ⟨11284921,14348907⟩, (0,7), (24,0)⟩
  | 44 => ⟨2187, 586, 104071168, 2, ⟨54819379,301989888⟩, false, ⟨2604718,14348907⟩, (0,8), (25,0)⟩
  | 45 => ⟨2187, 613, 493355008, 8, ⟨259874236,301989888⟩, true, ⟨11563007,13436928⟩, (1,11), (17,3)⟩
  | 46 => ⟨2187, 631, 179568640, 8, ⟨23646898,75497472⟩, false, ⟨499366,1594323⟩, (0,8), (23,0)⟩
  | 47 => ⟨2187, 694, 514588672, 2, ⟨67764763,75497472⟩, false, ⟨12879244,14348907⟩, (0,6), (23,0)⟩
  | 48 => ⟨2187, 739, 16777216, 2, ⟨8837380,301989888⟩, false, ⟨46657,1594323⟩, (0,8), (25,0)⟩
  | 49 => ⟨2187, 766, 406061056, 8, ⟨53473060,75497472⟩, false, ⟨1129222,1594323⟩, (1,9), (23,0)⟩
  | 50 => ⟨2187, 838, 297533440, 2, ⟨19590679,37748736⟩, false, ⟨827416,1594323⟩, (0,5), (22,0)⟩
  | 51 => ⟨2187, 856, 557056000, 8, ⟨18339292,18874368⟩, false, ⟨516376,531441⟩, (1,7), (21,0)⟩
  | 52 => ⟨2187, 901, 59244544, 8, ⟨15603499,150994944⟩, false, ⟨226,2187⟩, (0,9), (24,0)⟩
  | 53 => ⟨2187, 928, 448528384, 2, ⟨118130932,150994944⟩, false, ⟨1247320,1594323⟩, (1,8), (24,0)⟩
  | 54 => ⟨2187, 973, 524025856, 2, ⟨34503760,37748736⟩, false, ⟨17992,19683⟩, (1,6), (22,0)⟩
  | 55 => ⟨2187, 982, 80478208, 8, ⟨42391810,301989888⟩, false, ⟨2014228,14348907⟩, (1,11), (25,0)⟩
  | 56 => ⟨2187, 1000, 340000768, 8, ⟨179095051,301989888⟩, false, ⟨1297,2187⟩, (1,11), (25,0)⟩
  | 57 => ⟨2187, 1018, 26214400, 8, ⟨13808404,301989888⟩, false, ⟨24301,531441⟩, (0,10), (25,0)⟩
  | 58 => ⟨2187, 1063, 101711872, 2, ⟨53576623,301989888⟩, false, ⟨388,2187⟩, (1,9), (25,0)⟩
  | 59 => ⟨2187, 1081, 361234432, 4, ⟨190279864,301989888⟩, false, ⟨1004563,1594323⟩, (1,10), (25,0)⟩
  | 60 => ⟨2187, 1135, 566493184, 2, ⟨298399699,301989888⟩, true, ⟨2161,2187⟩, (0,8), (25,0)⟩
  | 61 => ⟨2187, 1171, 512229376, 2, ⟨67454074,75497472⟩, false, ⟨1424467,1594323⟩, (1,7), (23,0)⟩
  | 62 => ⟨2187, 1189, 198443008, 8, ⟨104529646,301989888⟩, false, ⟨757,2187⟩, (0,10), (25,0)⟩
  | 63 => ⟨2187, 1252, 533463040, 4, ⟨281001106,301989888⟩, false, ⟨13351636,14348907⟩, (1,10), (25,0)⟩
  | 64 => ⟨2187, 1252, 533463040, 8, ⟨35125138,37748736⟩, false, ⟨1483516,1594323⟩, (1,8), (22,0)⟩
  | 65 => ⟨2187, 1270, 219676672, 2, ⟨57857230,150994944⟩, false, ⟨5498119,14348907⟩, (1,8), (24,0)⟩
  | 66 => ⟨2187, 1423, 132382720, 4, ⟨69732460,301989888⟩, false, ⟨3313306,14348907⟩, (1,10), (25,0)⟩
  | 67 => ⟨2187, 1441, 391905280, 2, ⟨103217851,150994944⟩, false, ⟨9808696,14348907⟩, (1,8), (24,0)⟩
  | 68 => ⟨2187, 1450, 521666560, 8, ⟨68696830,75497472⟩, false, ⟨13056391,14348907⟩, (1,9), (23,0)⟩
  | 69 => ⟨2187, 1513, 283377664, 2, ⟨37317223,75497472⟩, false, ⟨7092442,14348907⟩, (1,7), (23,0)⟩
  | 70 => ⟨2187, 1531, 542900224, 8, ⟨285972130,301989888⟩, false, ⟨13587832,14348907⟩, (0,10), (25,0)⟩
  | 71 => ⟨2187, 1549, 229113856, 8, ⟨60342742,150994944⟩, false, ⟨5734315,14348907⟩, (1,10), (24,0)⟩
  | 72 => ⟨2187, 1612, 564133888, 2, ⟨297156943,301989888⟩, true, ⟨2152,2187⟩, (0,8), (25,0)⟩
  | 73 => ⟨2187, 1684, 455606272, 8, ⟨239990131,301989888⟩, false, ⟨1738,2187⟩, (1,11), (25,0)⟩
  | 74 => ⟨2187, 1702, 141819904, 2, ⟨74703484,301989888⟩, true, ⟨3323903,13436928⟩, (0,8), (18,4)⟩
  | 75 => ⟨2187, 1792, 292814848, 8, ⟨38559979,75497472⟩, false, ⟨7328638,14348907⟩, (1,9), (23,0)⟩
  | 76 => ⟨2187, 1855, 54525952, 2, ⟨7180372,75497472⟩, false, ⟨5617,59049⟩, (0,6), (23,0)⟩
  | 77 => ⟨2187, 1873, 314048512, 8, ⟨165424726,301989888⟩, false, ⟨1198,2187⟩, (0,10), (25,0)⟩
  | 78 => ⟨2187, 1936, 75759616, 8, ⟨4988287,37748736⟩, false, ⟨1896130,14348907⟩, (1,8), (22,0)⟩
  | 79 => ⟨2187, 1945, 205520896, 2, ⟨6766120,18874368⟩, false, ⟨7057,19683⟩, (0,4), (21,0)⟩
  | 80 => ⟨2187, 1954, 335282176, 2, ⟨88304770,150994944⟩, false, ⟨932392,1594323⟩, (0,7), (24,0)⟩
  | 81 => ⟨2187, 2008, 540540928, 8, ⟨284729374,301989888⟩, false, ⟨2062,2187⟩, (1,11), (25,0)⟩
  | 82 => ⟨2187, 2026, 226754560, 8, ⟨59721364,150994944⟩, false, ⟨630586,1594323⟩, (1,10), (24,0)⟩
  | 83 => ⟨2187, 2071, 302252032, 8, ⟨19901368,37748736⟩, false, ⟨280180,531441⟩, (1,8), (22,0)⟩
  | 84 => ⟨2187, 2089, 561774592, 2, ⟨295914187,301989888⟩, false, ⟨14060224,14348907⟩, (0,8), (25,0)⟩
  | _ => ⟨2187, 2134, 63963136, 8, ⟨8423128,75497472⟩, false, ⟨177877,1594323⟩, (0,8), (23,0)⟩

private def stride (r : Entry) := 262144*r.modulus
private def parent (r : Entry) : EarlySignedAffine := ⟨r.seed,stride r⟩
private def site (r : Entry) : EarlySignedAffine := ⟨r.seed/r.factor-1,stride r/r.factor⟩
private def upper (c : EarlySignedAffine) : EarlySignedAffine := ⟨9*c.seed-1,9*c.stride⟩
private def incoming (r : Entry) := if r.forward then r.child else upper r.child
private def outgoing (r : Entry) := if r.forward then upper r.child else r.child

/-- At each accepted row only the two actual ternary surcharges at its child
are excluded. This test can be evaluated directly at the original parent. -/
def Covers (r : Entry) (δ B : ℕ) : Prop :=
  B%r.modulus=r.residue ∧
  ((δ=2 ∧ (r.factor=4 ∨ r.factor=8)) ∨ (δ=3 ∧ (r.factor=2 ∨ r.factor=4))) ∧
  r.child.value (B/stride r)%4782969≠1 ∧ r.child.value (B/stride r)%4782969≠4782952

private def avoids (c : EarlySignedAffine) (m residue : ℕ) : Bool :=
  let g := c.stride.gcd m
  decide (c.seed%g≠residue%g)

private theorem avoidsAt {c : EarlySignedAffine} {m r : ℕ} (h : avoids c m r=true) (k : ℕ) :
    c.value k % m ≠ r := by
  simp only [avoids,decide_eq_true_eq] at h
  intro he
  let g := c.stride.gcd m
  have mod := congrArg (fun n => n%g) he
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right c.stride m)] at mod
  have z : c.stride%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left c.stride m)
  unfold EarlySignedAffine.value at mod
  rw [Nat.add_mod,Nat.mul_mod,z,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod] at mod
  exact h mod

private def binaryLight (c : EarlySignedAffine) : Bool :=
  avoids c 4 1 && avoids c 8192 2031 && avoids c 262144 194543 &&
  avoids c 1099511627776 1099511627759 && avoids c 1099511627776 1099511627768 &&
  avoids c 1099511627776 1099511627775 && avoids c 1099511627776 0

private theorem lightAt {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {c : EarlySignedAffine} (k : ℕ) (h : binaryLight c=true)
    (one : c.value k%4782969≠1) (minus : c.value k%4782969≠4782952) : W (c.value k)≤c.value k := by
  simp only [binaryLight,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h4,h8⟩,h18⟩,h17⟩,h8b⟩,h1⟩,h0⟩ := h
  have m4 := avoidsAt h4 k
  have m16 : c.value k%16≠1 := by clear * - m4;omega
  apply hw.2.2 _ _ (Or.inl m4) (avoidsAt h18 k)
  simp [extendedTriplingWeight,m16,avoidsAt h8 k,avoidsAt h17 k,avoidsAt h8b k,
    avoidsAt h1 k,avoidsAt h0 k,one,minus]

private def Good (r : Entry) : Prop :=
  0<r.modulus ∧ r.seed<stride r ∧ r.seed%262144=0 ∧ r.seed%r.modulus=r.residue ∧
  Nat.gcd 262144 r.modulus=1 ∧ 0<r.factor ∧ r.seed/r.factor>0 ∧
  r.factor*(r.seed/r.factor)=r.seed ∧ r.factor*(stride r/r.factor)=stride r ∧
  0<r.child.seed ∧ r.child.seed%9=1 ∧ r.child.stride%9=0 ∧
  r.child.seed<r.seed ∧ r.child.stride≤ stride r ∧ binaryLight r.child=true ∧
  0<r.donor.seed ∧ 38*r.donor.seed<r.seed ∧ 38*r.donor.stride≤ stride r ∧
  earlySignedCheck (parent r) (incoming r) 0 r.before (site r) []=true ∧
  earlySignedCheck (parent r) r.donor 0 r.afterGate (outgoing r) []=true
private instance (r : Entry) : Decidable (Good r) := by unfold Good;infer_instance
set_option maxHeartbeats 12000000 in
private theorem checkedEntries : ∀ i : Fin 86, Good (entry i) := by decide +kernel

private theorem gateAt {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B δ : ℕ} {r : Entry} (h : Good r)
    (covered : Covers r δ B) (twos : B%262144=0) (below : TriplingAgreementBelowWith W P B) :
    P (B/r.factor-1) ↔ P 1 := by
  obtain ⟨modpos,bsmall,bin,ter,coprime,fpos,qspos,qseed,qstride,cpos,c9,cs9,csmall,cstride,
    bl,dpos,dsmall,dstride,left,right⟩ := h
  obtain ⟨res,_,one,minus⟩ := covered
  have eq2 : B ≡ r.seed [MOD 262144] := twos.trans bin.symm
  have eq3 : B ≡ r.seed [MOD r.modulus] := res.trans ter.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨eq2,eq3⟩
  change B%stride r = r.seed%stride r at both
  rw [Nat.mod_eq_of_lt bsmall] at both
  let k := B/stride r
  have coordinate : r.seed+stride r*k=B := by dsimp only [k];rw [←both,Nat.mod_add_div]
  have base : (parent r).value k=B := coordinate
  have qcoord : r.factor*(r.seed/r.factor+(stride r/r.factor)*k)=B := by
    rw [Nat.mul_add,←Nat.mul_assoc,qseed,qstride,coordinate]
  have qval : (site r).value k = B/r.factor-1 := by
    have eqq : r.seed/r.factor+(stride r/r.factor)*k=B/r.factor := by
      rw [←qcoord,Nat.mul_div_cancel_left _ fpos]
    change r.seed/r.factor-1+(stride r/r.factor)*k=B/r.factor-1
    clear * - eqq qspos;omega
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have cheap : W (r.child.value k)<W B := by
    apply (lightAt hw k bl one minus).trans_lt
    apply lt_of_lt_of_le _ rank
    change r.child.seed+r.child.stride*k<B
    exact (Nat.add_lt_add_of_lt_of_le csmall (Nat.mul_le_mul_right k cstride)).trans_le coordinate.le
  have cp : 0<r.child.value k := by dsimp only [EarlySignedAffine.value];exact cpos.trans_le (Nat.le_add_right _ _)
  have cm : r.child.value k%9=1 := by
    unfold EarlySignedAffine.value
    rw [Nat.add_mod,Nat.mul_mod,cs9,zero_mul,Nat.zero_mod,add_zero,c9]
  have edge := below (r.child.value k) cp cm cheap
  have norm : (upper r.child).value k=9*r.child.value k-1 := by
    simp only [upper,EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc]
    clear * - cpos;omega
  rw [←norm] at edge
  have middle : P ((incoming r).value k) ↔ P ((outgoing r).value k) := by
    cases hg : r.forward <;> simp only [incoming,outgoing,hg,Bool.false_eq_true,if_false,if_true]
    · exact edge.symm
    · exact edge
  have l := earlySignedCheck_sound hp hw left k base.le below
  have rr := earlySignedCheck_sound hp hw right k base.le below
  have dpositive : 0<r.donor.value k := by dsimp only [EarlySignedAffine.value];exact dpos.trans_le (Nat.le_add_right _ _)
  have price : 38*r.donor.value k<B := by
    rw [EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc]
    exact (Nat.add_lt_add_of_lt_of_le dsmall (Nat.mul_le_mul_right k dstride)).trans_le coordinate.le
  have funded := TriplingInitialInterval38.initial_interval hp hw below dpositive (price.trans_le rank)
  rw [qval] at l
  exact l.trans (middle.trans (rr.trans funded))

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem sourceLabels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B d δ f u v : ℕ} (depth : 18≤d) (base : B=2^d*u) (hu : 0<u)
    (physical : 3^(d+δ)*u=1+2^13*v) (odd : Odd v)
    (phase : (δ=2 ∧ (f=4 ∨ f=8)) ∨ (δ=3 ∧ (f=2 ∨ f=4))) :
    P (9*B-1) ↔ P (B/f-1) := by
  have actual : d+δ=d+2 ∨ d+δ=d+3 := by rcases phase with h|h <;> omega
  have top := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) actual physical
  rw [←base] at top
  have key {s p : ℕ} (small : s≤d) (two : f=2^s) (ex : d-s+p=d+δ) (offset : p=4 ∨ p=5) :
      P (B/f-1) ↔ P v := by
    have fact : B=2^s*(2^(d-s)*u) := by rw [base,←Nat.mul_assoc,←pow_add,show s+(d-s)=d by omega]
    have z : B/f=2^(d-s)*u := by rw [two,fact,Nat.mul_div_cancel_left _ (by positivity)]
    rw [z]
    rw [←ex] at physical
    rcases offset with rfl|rfl
    · exact TriplingClockThirteenPhaseThreeBand.triplingClockThirteenFourDonorLabel hp hu odd physical
    · exact TriplingClockThirteenPhaseTwoBand.triplingClockThirteenFiveDonorLabel hp hu odd physical
  apply top.trans
  apply Iff.symm
  rcases phase with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact key (s:=2) (p:=4) (by omega) rfl (by omega) (.inl rfl)
  · exact key (s:=3) (p:=5) (by omega) rfl (by omega) (.inr rfl)
  · exact key (s:=1) (p:=4) (by omega) rfl (by omega) (.inl rfl)
  · exact key (s:=2) (p:=5) (by omega) rfl (by omega) (.inr rfl)

/-- Original-parent tripling agreement throughout the covered physical bands.
Depth eighteen is a lower bound, and the exponent is d+δ for δ two or three. -/
theorem originalAgreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d δ u v : ℕ} (depth : 18≤d)
    (base : B=2^d*u) (physical : 3^(d+δ)*u=1+2^13*v) (odd : Odd v)
    (covered : ∃ i : Fin 86, Covers (entry i) δ B)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨i,hi⟩ := covered
  have hiPhase := hi.2.1
  have hu : 0<u := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at physical;omega
  have modulus : B%262144=0 := by
    have rel : B=262144*(2^(d-18)*u) := by
      rw [base]
      nth_rw 1 [show d=18+(d-18) by omega]
      rw [pow_add];ring
    rw [rel,Nat.mul_mod_right]
  have upper := sourceLabels hp depth base hu physical odd hiPhase
  have g := gateAt hp hw (checkedEntries i) hi modulus below
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have small : 38*u<B := by
    rw [base];exact Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by decide : 38<2^18) (Nat.pow_le_pow_right (by decide) depth)) hu
  have low := TriplingInitialInterval38.initial_interval hp hw below hu (small.trans_le rank)
  rw [base] at *
  exact ((strip hp d u).trans low).trans ((upper.trans g).symm)

#print axioms originalAgreement
end CollatzConjecture.TriplingClockThirteenSingleGateBands
