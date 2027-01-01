import Collatz.Community.Ledger.Row314Depth15CancelledNoUniform
import Collatz.Community.Ledger.Row314Depth15CancelledReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314Depth15CancelledBank

open Function
open Row314ResidualBuyerRank (Source)
open Row314BatchRationalReturns (Returns)
open Row314Depth15ExpandingReturns (index signedBase)
open Row314Depth15ReverseSquareContacts (base parentStep physical)
open Row314Depth15CancelledReturns (offset shiftedCenter no_source_of_cancelled_returns)

structure Bridge where
  a : ℕ
  e : ℕ
  f : ℕ
  q : ℕ
  p : ℕ
  r : ℕ
  o : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  N : ℕ
  cyclePeriod : ℕ
  cycleOdd : ℕ

abbrev Bridge.negative (x : Bridge) : ℤ := signedBase (offset x.a x.e x.q x.p)
abbrev Bridge.depth (x : Bridge) := x.f+x.p
abbrev Bridge.residue (x : Bridge) := 2^x.depth-offset x.a x.e x.q x.p

private abbrev step := shortcutRationalNumeratorStep 1
private abbrev odds := shortcutRationalOddCount 1

private def Bridge.Separated (x : Bridge) : Prop :=
  (step^[x.N] x.negative=step^[x.N] (9*x.negative-1) ∧
     (3:ℤ)^odds x.N x.negative≠9*3^odds x.N (9*x.negative-1)) ∨
  (0<x.cyclePeriod ∧ Returns 1 x.negative x.N x.cyclePeriod x.cycleOdd ∧
    Returns 1 (9*x.negative-1) x.N x.cyclePeriod x.cycleOdd ∧
    step^[x.N] x.negative≠step^[x.N] (9*x.negative-1))

private instance (x : Bridge) : Decidable x.Separated := by
  unfold Bridge.Separated
  infer_instance

private def Bridge.Valid (x : Bridge) : Prop :=
  Returns 1 (signedBase x.a) x.j x.p x.o ∧
  Returns 1 (9*signedBase x.a-1) x.k x.p x.o ∧
  Returns 1 (signedBase (shiftedCenter x.a x.e x.q x.o)) x.l x.r x.o ∧
  Returns 1 (9*signedBase (shiftedCenter x.a x.e x.q x.o)-1) x.m x.r x.o ∧
  x.j≤32+x.e ∧ x.k≤32+x.e ∧ x.l≤32+x.f ∧ x.m≤32+x.f ∧
  x.e≤x.f ∧ x.r<x.p ∧ 2^x.p≤(3:ℕ)^x.o ∧
  shiftedCenter x.a x.e x.q x.o≤2^x.f*2^x.r ∧ x.Separated

private instance (x : Bridge) : Decidable x.Valid := by
  unfold Bridge.Valid
  infer_instance

private def bank0 : List Bridge := [
  ⟨1660,206,1207,17,3,2,2,238,230,1090,1239,1242,1,1⟩,
  ⟨1399,210,1237,9,3,2,2,242,206,1269,1082,1272,1,1⟩,
  ⟨1399,210,1239,12,3,2,2,242,206,1271,1084,1274,1,1⟩,
  ⟨1399,210,1240,8,3,2,2,242,206,1272,1085,1275,1,1⟩,
  ⟨62,220,1238,38,11,7,7,204,252,1270,1205,1281,1,1⟩,
  ⟨2458,233,1251,38,3,2,2,265,256,1218,1283,1286,1,1⟩,
  ⟨7378,235,1252,19,3,2,2,191,267,1284,1219,1287,1,1⟩,
  ⟨146,226,1244,38,11,7,7,225,258,1276,1211,1287,1,1⟩]

private def bank1 : List Bridge := [
  ⟨8209,235,1252,19,11,7,7,267,253,1219,1284,1295,1,1⟩,
  ⟨274,243,1261,38,3,2,2,275,265,1228,1293,1296,1,1⟩,
  ⟨1399,210,1285,38,3,2,2,242,206,1317,1260,1320,1,1⟩,
  ⟨62,220,1333,3,22,21,14,204,252,1365,1235,1389,3,2⟩,
  ⟨62,220,1335,4,22,21,14,204,252,1237,1367,1391,3,2⟩,
  ⟨8592,229,1342,27,22,21,14,246,261,1374,1244,1398,3,2⟩,
  ⟨8592,229,1342,1,22,21,14,246,261,1374,1244,1398,3,2⟩,
  ⟨1710,229,1343,6,22,21,14,250,261,1245,1375,1399,3,2⟩]

private def bank2 : List Bridge := [
  ⟨8592,229,1343,2,22,21,14,246,261,1245,1375,1399,3,2⟩,
  ⟨1031,232,1349,16,22,21,14,264,231,1381,1251,1405,3,2⟩,
  ⟨2226,235,1350,4,22,21,14,267,235,1382,1252,1406,3,2⟩,
  ⟨8209,235,1352,16,22,21,14,267,253,1384,1254,1408,3,2⟩,
  ⟨519,226,1372,30,3,2,2,249,258,1255,1404,1407,1,1⟩,
  ⟨519,226,1374,40,3,2,2,249,258,1406,1257,1409,1,1⟩,
  ⟨62,220,1368,40,11,7,7,204,252,1251,1400,1411,1,1⟩,
  ⟨7378,235,1380,15,3,2,2,191,267,1263,1412,1415,1,1⟩]

private def bank3 : List Bridge := [
  ⟨7378,235,1380,5,3,2,2,191,267,1263,1412,1415,1,1⟩,
  ⟨7378,235,1381,10,3,2,2,191,267,1264,1413,1416,1,1⟩,
  ⟨7378,235,1383,40,3,2,2,191,267,1266,1415,1418,1,1⟩,
  ⟨1710,229,1375,10,11,7,7,250,261,1407,1258,1418,1,1⟩,
  ⟨1710,229,1376,20,11,7,7,250,261,1408,1259,1419,1,1⟩,
  ⟨1031,232,1377,5,11,7,7,264,231,1409,1260,1420,1,1⟩,
  ⟨972,240,1385,5,3,2,2,234,272,1268,1417,1420,1,1⟩,
  ⟨1813,241,1386,5,3,2,2,273,227,1418,1269,1421,1,1⟩]

private def bank4 : List Bridge := [
  ⟨8209,235,1380,5,11,7,7,267,253,1412,1263,1423,1,1⟩,
  ⟨146,226,1413,25,11,7,7,225,258,1445,1361,1456,1,1⟩,
  ⟨1710,229,1416,25,11,7,7,250,261,1448,1364,1459,1,1⟩,
  ⟨8592,229,1407,13,22,21,14,246,261,1439,1430,1463,3,2⟩,
  ⟨8592,229,1408,26,22,21,14,246,261,1440,1431,1464,3,2⟩,
  ⟨274,243,1430,25,3,2,2,275,265,1462,1378,1465,1,1⟩,
  ⟨1660,206,1499,22,3,2,2,238,230,1531,1130,1534,1,1⟩,
  ⟨1399,210,1502,33,3,2,2,242,206,1133,1534,1537,1,1⟩]

private def bank5 : List Bridge := [
  ⟨3718,215,1507,11,3,2,2,247,236,1539,1138,1542,1,1⟩,
  ⟨7650,224,1516,33,3,2,2,256,208,1147,1548,1551,1,1⟩,
  ⟨3342,238,1509,25,11,7,7,234,270,1457,1541,1552,1,1⟩,
  ⟨169,247,1518,25,3,2,2,203,279,1382,1550,1553,1,1⟩,
  ⟨4621,217,1510,22,11,7,7,234,249,1141,1542,1553,1,1⟩,
  ⟨519,226,1518,11,3,2,2,249,258,1149,1550,1553,1,1⟩,
  ⟨5963,249,1520,25,3,2,2,281,235,1468,1552,1555,1,1⟩,
  ⟨62,220,1595,18,22,21,14,204,252,1627,1236,1651,3,2⟩]

private def bank6 : List Bridge := [
  ⟨62,220,1597,24,22,21,14,204,252,1238,1629,1653,3,2⟩,
  ⟨62,220,1599,32,22,21,14,204,252,1631,1240,1655,3,2⟩,
  ⟨146,226,1600,27,22,21,14,225,258,1632,1241,1656,3,2⟩,
  ⟨146,226,1601,18,22,21,14,225,258,1633,1242,1657,3,2⟩,
  ⟨8592,229,1604,18,22,21,14,246,261,1636,1245,1660,3,2⟩,
  ⟨8592,229,1604,6,22,21,14,246,261,1636,1245,1660,3,2⟩,
  ⟨8592,229,1605,12,22,21,14,246,261,1246,1637,1661,3,2⟩,
  ⟨1710,229,1605,4,22,21,14,250,261,1246,1637,1661,3,2⟩]

private def bank7 : List Bridge := [
  ⟨1031,232,1606,9,22,21,14,264,231,1638,1247,1662,3,2⟩,
  ⟨1031,232,1606,3,22,21,14,264,231,1247,1638,1662,3,2⟩,
  ⟨1031,232,1607,2,22,21,14,264,231,1248,1639,1663,3,2⟩,
  ⟨8209,235,1609,9,22,21,14,267,253,1641,1250,1665,3,2⟩,
  ⟨2226,235,1609,3,22,21,14,267,235,1250,1641,1665,3,2⟩,
  ⟨1031,232,1609,24,22,21,14,264,231,1250,1641,1665,3,2⟩,
  ⟨8209,235,1610,6,22,21,14,267,253,1642,1251,1666,3,2⟩,
  ⟨2226,235,1610,6,22,21,14,267,235,1251,1642,1666,3,2⟩]

private def bank8 : List Bridge := [
  ⟨8209,235,1611,12,22,21,14,267,253,1382,1643,1667,3,2⟩,
  ⟨3674,237,1611,1,22,21,14,269,240,1643,1252,1667,3,2⟩,
  ⟨1794,237,1611,1,22,21,14,269,203,1252,1643,1667,3,2⟩,
  ⟨3342,238,1612,27,22,21,14,234,270,1383,1644,1668,3,2⟩,
  ⟨3342,238,1612,9,22,21,14,234,270,1383,1644,1668,3,2⟩,
  ⟨8209,235,1612,24,22,21,14,267,253,1253,1644,1668,3,2⟩,
  ⟨3342,238,1612,3,22,21,14,234,270,1644,1383,1668,3,2⟩,
  ⟨2226,235,1612,24,22,21,14,267,235,1383,1644,1668,3,2⟩]

private def bank9 : List Bridge := [
  ⟨8209,235,1612,8,22,21,14,267,253,1253,1644,1668,3,2⟩,
  ⟨3342,238,1613,18,22,21,14,234,270,1384,1645,1669,3,2⟩,
  ⟨1794,237,1613,12,22,21,14,269,203,1384,1645,1669,3,2⟩,
  ⟨2226,235,1613,16,22,21,14,267,235,1384,1645,1669,3,2⟩,
  ⟨3342,238,1614,36,22,21,14,234,270,1385,1646,1670,3,2⟩,
  ⟨3674,237,1614,24,22,21,14,269,240,1385,1646,1670,3,2⟩,
  ⟨3674,237,1614,8,22,21,14,269,240,1646,1385,1670,3,2⟩,
  ⟨1794,237,1614,8,22,21,14,269,203,1646,1385,1670,3,2⟩]

private def bank10 : List Bridge := [
  ⟨8112,240,1615,18,22,21,14,253,272,1386,1647,1671,3,2⟩,
  ⟨8112,240,1615,6,22,21,14,253,272,1386,1647,1671,3,2⟩,
  ⟨1794,237,1615,16,22,21,14,269,203,1647,1386,1671,3,2⟩,
  ⟨784,241,1615,1,22,21,14,257,273,1647,1386,1671,3,2⟩,
  ⟨9607,241,1616,18,22,21,14,239,273,1648,1387,1672,3,2⟩,
  ⟨4344,242,1616,3,22,21,14,274,241,1648,1387,1672,3,2⟩,
  ⟨1794,237,1616,32,22,21,14,269,203,1648,1387,1672,3,2⟩,
  ⟨9607,241,1617,36,22,21,14,239,273,1388,1649,1673,3,2⟩]

private def bank11 : List Bridge := [
  ⟨9607,241,1617,4,22,21,14,239,273,1649,1388,1673,3,2⟩,
  ⟨784,241,1617,4,22,21,14,257,273,1388,1649,1673,3,2⟩,
  ⟨9607,241,1618,8,22,21,14,239,273,1650,1389,1674,3,2⟩,
  ⟨4344,242,1618,4,22,21,14,274,241,1389,1650,1674,3,2⟩,
  ⟨4344,242,1619,24,22,21,14,274,241,1651,1390,1675,3,2⟩,
  ⟨9607,241,1619,16,22,21,14,239,273,1651,1390,1675,3,2⟩,
  ⟨4344,242,1619,8,22,21,14,274,241,1651,1390,1675,3,2⟩,
  ⟨7650,224,1659,14,3,2,2,256,208,1179,1691,1694,1,1⟩]

private theorem bank_ok0 : bank0.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok1 : bank1.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok2 : bank2.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok3 : bank3.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok4 : bank4.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok5 : bank5.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok6 : bank6.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok7 : bank7.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok8 : bank8.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok9 : bank9.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok10 : bank10.all (fun r => decide r.Valid)=true := by decide +kernel

private theorem bank_ok11 : bank11.all (fun r => decide r.Valid)=true := by decide +kernel

def bank : List Bridge := bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9 ++ bank10 ++ bank11

private theorem all_ok : bank.all (fun r => decide r.Valid)=true := by
  simp only [bank,List.all_append,bank_ok0,bank_ok1,bank_ok2,bank_ok3,bank_ok4,bank_ok5,bank_ok6,bank_ok7,bank_ok8,bank_ok9,bank_ok10,bank_ok11,Bool.and_true]

private theorem offset_fits {x : Bridge} (ok : x.Valid) :
    offset x.a x.e x.q x.p≤2^x.depth := by
  obtain ⟨_,_,_,_,_,_,_,_,_,strict,gain,fit,_⟩ := ok
  have a : offset x.a x.e x.q x.p ≤ shiftedCenter x.a x.e x.q x.o :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gain)) _
  apply a.trans (fit.trans _)
  unfold Bridge.depth
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) strict.le)

theorem no_source {x : Bridge} (has : x∈bank) (z : ℕ) :
    ¬Source (index (x.residue+2^x.depth*z)) := by
  have ok : x.Valid := of_decide_eq_true (List.all_eq_true.mp all_ok x has)
  have bound := offset_fits ok
  obtain ⟨lo,hi,lo',hi',hj,hk,hl,hm,he,strict,gain,fit,_⟩ := ok
  have physicalFit :
      shiftedCenter x.a x.e x.q x.o≤2^x.f*2^x.r*(z+1) :=
    fit.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos z))
  have paid := no_source_of_cancelled_returns lo hi lo' hi' hj hk hl hm he strict gain
    (Nat.succ_pos z) physicalFit
  have addr : x.residue+2^x.depth*z=2^x.f*2^x.p*(z+1)-offset x.a x.e x.q x.p := by
    unfold Bridge.residue
    rw [←pow_add,Nat.mul_add,Nat.mul_one,Nat.add_comm _ (2^x.depth*z)]
    exact (Nat.add_sub_assoc bound _).symm
  rwa [addr]

theorem no_source_of_mod {x : Bridge} (has : x∈bank) {v : ℕ}
    (hit : v%2^x.depth=x.residue) : ¬Source (index v) := by
  have addr := Nat.mod_add_div v (2^x.depth)
  rw [hit] at addr
  rw [←addr]
  exact no_source has _

theorem no_uniform_merge {x : Bridge} (has : x∈bank) (j : ℕ) :
    ¬(∀ z, shortcutStep^[j] (physical (x.residue+2^x.depth*z)) =
      shortcutStep^[j] (9*physical (x.residue+2^x.depth*z)-1)) := by
  have ok : x.Valid := of_decide_eq_true (List.all_eq_true.mp all_ok x has)
  have bound := offset_fits ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,tail⟩ := ok
  let f := fun z => physical (x.residue+2^x.depth*z)
  let d : ℤ := (parentStep:ℤ)*2^x.depth
  have pos (z : ℕ) : 0<f z := Nat.add_pos_left (by decide) _
  have dp : 0<d := by unfold d parentStep; positivity
  have address (z : ℕ) : (f z:ℤ)=x.negative+d*(z+1) := by
    unfold f physical Bridge.residue Bridge.negative signedBase d
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub bound,Nat.cast_mul]
    push_cast
    ring
  rcases tail with ⟨same,wrong⟩|⟨cycle,lo,hi,apart⟩
  · exact Row314Depth15CancelledNoUniform.no_uniform_of_joined_tail dp pos address same wrong
  · exact Row314Depth15CancelledNoUniform.no_uniform_of_disjoint_tail dp pos address cycle lo hi apart

#print axioms no_source_of_mod
#print axioms no_uniform_merge
end CollatzConjecture.Row314Depth15CancelledBank
