import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private structure OddNineRow where
  precision : ℕ
  residue : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def OddNineRow.modulus (r : OddNineRow) : ℕ := 2 * 3 ^ r.precision

private def OddNineRow.family (r : OddNineRow) : TriplingAffineCofactorFamily :=
  ⟨r.modulus, r.residue, 2 ^ 33, 1, 0, 9, 0⟩

private def OddNineRow.chart (r : OddNineRow) : TriplingAffineCofactorChart :=
  ⟨0, 0, r.path, r.finish⟩

private def OddNineRow.checked (r : OddNineRow) : Bool :=
  decide (r.precision ≤ 6) && r.chart.checked r.family

private def oddNineRows (r : ℕ) : List OddNineRow :=
  match r with
  | 1 => [
      ⟨5, 1, [⟨1539, 10, 0, 4, true, 0, 9, true⟩, ⟨12474, 13, 0, 4, false, 1, 4, true⟩, ⟨55, 2, 2, 0, true, 12, 1, true⟩, ⟨37, 3, 1, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨5, 163, [⟨32046921, 17, 0, 4, true, 0, 16, true⟩, ⟨16023501, 16, 0, 4, true, 3, 2, true⟩, ⟨46945, 6, 1, 0, true, 13, 3, true⟩, ⟨23473, 5, 1, 0, true, 4, 3, true⟩, ⟨11737, 4, 1, 0, true, 5, 4, true⟩, ⟨5869, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 325, [⟨2662389, 14, 0, 4, true, 0, 13, true⟩, ⟨1331235, 13, 0, 4, false, 5, 4, true⟩], (13, 1)⟩,
      ⟨6, 811, [⟨6489, 4, 0, 2, true, 0, 3, true⟩, ⟨26575776, 16, 0, 4, false, 0, 12, true⟩, ⟨2102185, 6, 4, 0, true, 15, 5, true⟩, ⟨1051093, 5, 4, 0, true, 3, 2, true⟩, ⟨29197, 3, 2, 0, true, 5, 3, true⟩], (3, 1)⟩,
      ⟨6, 1297, [⟨10377, 4, 0, 2, true, 0, 3, true⟩, ⟨10625256, 14, 0, 4, false, 0, 10, true⟩, ⟨46693, 3, 2, 0, true, 14, 3, true⟩], (3, 1)⟩,
      ⟨5, 55, [⟨333, 2, 0, 2, true, 1, 2, true⟩, ⟨84645, 10, 0, 4, false, 0, 8, true⟩, ⟨169209, 11, 0, 4, false, 2, 3, true⟩, ⟨21150, 8, 0, 2, false, 4, 1, true⟩, ⟨84594, 10, 0, 1, false, 0, 2, true⟩, ⟨676296, 13, 0, 3, false, 9, 12, true⟩], (13, 1)⟩,
      ⟨5, 217, [⟨651, 1, 0, 1, false, 0, 0, true⟩, ⟨41643, 7, 0, 2, true, 1, 7, true⟩, ⟨41653, 7, 0, 0, false, 5, 5, true⟩, ⟨1332882, 12, 0, 3, true, 2, 7, true⟩, ⟨333234, 10, 0, 4, true, 2, 0, true⟩, ⟨5333445, 14, 0, 4, false, 4, 8, true⟩, ⟨2666709, 13, 0, 3, false, 2, 1, true⟩, ⟨7813, 3, 1, 0, true, 12, 2, true⟩], (3, 1)⟩,
      ⟨5, 379, [⟨1164294, 11, 0, 4, true, 0, 10, true⟩, ⟨1164483, 11, 0, 3, true, 6, 6, true⟩, ⟨582258, 10, 0, 1, false, 6, 5, true⟩, ⟨4657608, 13, 0, 3, false, 9, 12, true⟩], (13, 1)⟩,
      ⟨4, 109, [⟨1971, 2, 0, 3, true, 1, 2, true⟩, ⟨31428, 6, 0, 4, false, 0, 4, true⟩, ⟨502362, 10, 0, 4, false, 6, 10, true⟩, ⟨2009394, 12, 0, 3, false, 0, 2, true⟩, ⟨125587, 8, 0, 0, false, 4, 0, true⟩, ⟨5887, 2, 1, 0, true, 7, 1, true⟩, ⟨3925, 3, 0, 0, true, 1, 2, true⟩], (3, 1)⟩
    ]
  | 5 => [
      ⟨6, 5, [⟨3, 0, 0, 1, true, 1, 0, true⟩, ⟨81, 5, 0, 4, true, 0, 5, true⟩, ⟨5184, 11, 0, 4, false, 0, 6, true⟩, ⟨10287, 12, 0, 4, false, 11, 12, true⟩], (12, 1)⟩,
      ⟨6, 491, [⟨32178141, 17, 0, 4, true, 0, 16, true⟩, ⟨17677, 3, 2, 0, true, 16, 2, true⟩], (3, 1)⟩,
      ⟨6, 977, [⟨489, 0, 0, 1, true, 1, 0, true⟩, ⟨3915, 3, 0, 3, true, 0, 3, true⟩, ⟨250128, 9, 0, 4, false, 0, 6, true⟩, ⟨1000458, 11, 0, 3, false, 0, 2, true⟩, ⟨35173, 3, 2, 0, true, 10, 2, true⟩], (3, 1)⟩,
      ⟨6, 167, [⟨334, 2, 0, 0, false, 0, 1, true⟩, ⟨85485, 10, 0, 1, true, 2, 10, true⟩, ⟨683883, 13, 0, 4, true, 0, 3, true⟩, ⟨171001, 11, 0, 0, true, 8, 6, true⟩, ⟨2736018, 15, 0, 4, true, 0, 4, true⟩, ⟨6013, 3, 2, 0, true, 14, 2, true⟩], (3, 1)⟩,
      ⟨6, 653, [⟨1306, 2, 0, 0, false, 0, 1, true⟩, ⟨668574, 11, 0, 4, true, 0, 9, true⟩, ⟨334344, 10, 0, 1, false, 4, 3, true⟩, ⟨35263, 2, 3, 0, true, 9, 1, true⟩, ⟨23509, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨6, 1139, [⟨37322694, 16, 0, 4, true, 0, 15, true⟩, ⟨41005, 3, 2, 0, true, 15, 2, true⟩], (3, 1)⟩,
      ⟨6, 329, [⟨5390307, 15, 0, 4, true, 0, 14, true⟩, ⟨11845, 3, 2, 0, true, 14, 2, true⟩], (3, 1)⟩,
      ⟨6, 815, [⟨13352445, 15, 0, 4, true, 0, 14, true⟩, ⟨26705538, 16, 0, 4, true, 9, 10, true⟩, ⟨417288, 10, 0, 1, false, 9, 3, true⟩, ⟨44011, 2, 3, 0, true, 9, 1, true⟩, ⟨29341, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨6, 1301, [⟨2602, 2, 0, 0, false, 0, 1, true⟩, ⟨10657332, 14, 0, 4, true, 0, 12, true⟩, ⟨666120, 10, 0, 1, false, 7, 3, true⟩, ⟨70255, 2, 3, 0, true, 9, 1, true⟩, ⟨46837, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨4, 59, [⟨34799625, 17, 0, 4, true, 0, 16, true⟩, ⟨17399853, 16, 0, 4, true, 3, 2, true⟩, ⟨19117, 3, 2, 0, true, 15, 2, true⟩, ⟨16993, 6, 0, 0, true, 0, 3, true⟩, ⟨8497, 5, 0, 0, true, 4, 3, true⟩, ⟨4249, 4, 0, 0, true, 5, 4, true⟩, ⟨2125, 3, 0, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 113, [⟨694089, 12, 0, 4, true, 0, 11, true⟩, ⟨347085, 11, 0, 4, true, 3, 2, true⟩, ⟨173583, 10, 0, 4, false, 9, 8, true⟩, ⟨4069, 3, 1, 0, true, 9, 2, true⟩], (3, 1)⟩,
      ⟨6, 275, [⟨72089433, 19, 0, 4, true, 0, 18, true⟩, ⟨36044757, 18, 0, 4, true, 3, 2, true⟩, ⟨9901, 3, 2, 0, true, 17, 2, true⟩], (3, 1)⟩,
      ⟨6, 761, [⟨12177, 5, 0, 3, true, 0, 4, true⟩, ⟨3117285, 13, 0, 4, false, 0, 8, true⟩, ⟨6234489, 14, 0, 4, false, 2, 3, true⟩, ⟨779310, 11, 0, 2, false, 4, 1, true⟩, ⟨13699, 2, 2, 0, true, 10, 1, true⟩, ⟨389640, 10, 0, 1, false, 0, 8, true⟩, ⟨41095, 2, 3, 0, true, 9, 1, true⟩, ⟨27397, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨6, 1247, [⟨319224, 9, 0, 1, false, 0, 8, true⟩, ⟨20430306, 15, 0, 4, true, 0, 6, true⟩, ⟨319230, 9, 0, 2, true, 9, 3, true⟩, ⟨638472, 10, 0, 1, false, 2, 3, true⟩, ⟨67339, 2, 3, 0, true, 9, 1, true⟩, ⟨44893, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨5, 437, [⟨10739709, 14, 0, 4, true, 0, 13, true⟩, ⟨15733, 3, 1, 0, true, 13, 2, true⟩], (3, 1)⟩
    ]
  | 7 => [
      ⟨3, 7, [⟨1539, 4, 0, 4, false, 1, 4, true⟩, ⟨192, 1, 0, 1, false, 4, 1, true⟩, ⟨97956, 10, 0, 3, false, 0, 9, true⟩, ⟨2296, 3, 1, 0, true, 7, 0, true⟩, ⟨24327, 8, 0, 3, false, 3, 8, true⟩, ⟨48627, 9, 0, 3, false, 2, 3, true⟩], (9, 1)⟩
    ]
  | 11 => [
      ⟨3, 11, [⟨4887, 5, 0, 3, false, 1, 5, true⟩, ⟨9747, 6, 0, 3, false, 2, 3, true⟩, ⟨19467, 7, 0, 3, false, 4, 5, true⟩, ⟨9729, 6, 0, 2, false, 3, 2, true⟩, ⟨9558, 6, 0, 4, false, 6, 6, true⟩, ⟨19035, 7, 0, 4, false, 4, 5, true⟩, ⟨1191, 3, 0, 1, true, 6, 2, true⟩], (3, 1)⟩
    ]
  | 13 => [
      ⟨6, 13, [⟨425817, 16, 0, 4, true, 0, 15, true⟩, ⟨212949, 15, 0, 4, true, 3, 2, true⟩, ⟨3330, 9, 0, 2, false, 7, 1, true⟩, ⟨937, 4, 2, 0, true, 9, 4, true⟩, ⟨469, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 499, [⟨1022139, 12, 0, 4, false, 1, 12, true⟩, ⟨127746, 9, 0, 2, false, 12, 9, true⟩, ⟨35929, 4, 2, 0, true, 9, 4, true⟩, ⟨17965, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 175, [⟨5734395, 16, 0, 4, true, 0, 15, true⟩, ⟨12601, 4, 2, 0, true, 16, 4, true⟩, ⟨6301, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 661, [⟨169209, 9, 0, 4, true, 1, 9, true⟩, ⟨42309, 7, 0, 3, false, 2, 0, true⟩, ⟨5415093, 14, 0, 4, false, 2, 9, true⟩], (14, 1)⟩,
      ⟨6, 1147, [⟨1174509, 11, 0, 2, false, 0, 10, true⟩, ⟨2349009, 12, 0, 2, false, 2, 3, true⟩, ⟨1174500, 11, 0, 4, true, 7, 6, true⟩, ⟨73413, 7, 0, 3, false, 4, 0, true⟩, ⟨293634, 9, 0, 2, false, 1, 3, true⟩, ⟨82585, 4, 2, 0, true, 9, 4, true⟩, ⟨41293, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 337, [⟨1035261, 11, 0, 4, true, 0, 10, true⟩, ⟨517671, 10, 0, 4, false, 6, 5, true⟩], (10, 1)⟩,
      ⟨4, 67, [⟨4939785, 14, 0, 4, true, 0, 13, true⟩, ⟨2469933, 13, 0, 4, true, 3, 2, true⟩, ⟨4825, 4, 0, 0, true, 13, 4, true⟩, ⟨2413, 3, 0, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 121, [⟨371712, 11, 0, 1, false, 0, 10, true⟩, ⟨23789538, 17, 0, 4, true, 0, 6, true⟩, ⟨371718, 11, 0, 2, true, 10, 4, true⟩, ⟨8713, 4, 1, 0, true, 11, 4, true⟩, ⟨4357, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 283, [⟨217332, 9, 0, 2, false, 0, 8, true⟩, ⟨434665, 10, 0, 0, true, 7, 8, true⟩, ⟨217333, 9, 0, 0, true, 3, 2, true⟩, ⟨217323, 9, 0, 4, true, 5, 5, true⟩, ⟨1738935, 12, 0, 3, false, 3, 6, true⟩, ⟨7642, 1, 2, 0, true, 11, 0, true⟩], (1, 1)⟩,
      ⟨5, 445, [⟨21878100, 15, 0, 4, false, 1, 15, true⟩, ⟨2734263, 12, 0, 3, false, 15, 12, true⟩, ⟨12016, 1, 2, 0, true, 11, 0, true⟩], (1, 1)⟩,
      ⟨6, 985, [⟨16138143, 15, 0, 3, false, 0, 14, true⟩, ⟨32276403, 16, 0, 2, true, 10, 11, true⟩, ⟨16138206, 15, 0, 2, true, 4, 3, true⟩, ⟨4034556, 13, 0, 3, true, 2, 0, true⟩, ⟨252162, 9, 0, 2, false, 5, 1, true⟩, ⟨70921, 4, 2, 0, true, 9, 4, true⟩, ⟨35461, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩
    ]
  | 17 => [
      ⟨4, 17, [⟨39879, 9, 0, 3, false, 1, 9, true⟩, ⟨79731, 10, 0, 3, false, 2, 3, true⟩, ⟨79542, 10, 0, 4, false, 7, 7, true⟩, ⟨4971, 6, 0, 1, false, 4, 0, true⟩, ⟨2457, 5, 0, 3, false, 6, 5, true⟩, ⟨9810, 7, 0, 2, false, 1, 3, true⟩, ⟨460, 1, 1, 0, true, 6, 0, true⟩], (1, 1)⟩,
      ⟨4, 71, [⟨40905, 7, 0, 4, true, 0, 6, true⟩, ⟨10233, 5, 0, 3, false, 2, 0, true⟩, ⟨40914, 7, 0, 2, false, 1, 3, true⟩, ⟨1918, 1, 1, 0, true, 6, 0, true⟩], (1, 1)⟩,
      ⟨4, 125, [⟨288765, 9, 0, 4, true, 1, 9, true⟩, ⟨578178, 10, 0, 4, true, 9, 10, true⟩, ⟨9018, 4, 0, 3, false, 8, 2, true⟩, ⟨18009, 5, 0, 3, false, 3, 4, true⟩, ⟨72018, 7, 0, 2, false, 1, 3, true⟩, ⟨3376, 1, 1, 0, true, 6, 0, true⟩], (1, 1)⟩
    ]
  | 19 => [
      ⟨4, 19, [⟨87561, 10, 0, 4, true, 0, 9, true⟩], (10, 1)⟩,
      ⟨6, 73, [⟨18687, 9, 0, 1, false, 0, 8, true⟩, ⟨298971, 13, 0, 4, true, 2, 6, true⟩], (13, 1)⟩,
      ⟨6, 559, [⟨143103, 9, 0, 1, false, 0, 8, true⟩, ⟨71551, 8, 0, 0, false, 2, 1, true⟩, ⟨9158508, 15, 0, 4, true, 1, 8, true⟩], (15, 1)⟩,
      ⟨5, 235, [⟨45120, 7, 0, 1, false, 0, 6, true⟩, ⟨2887650, 13, 0, 4, true, 0, 6, true⟩], (13, 1)⟩,
      ⟨6, 397, [⟨101631, 9, 0, 1, false, 0, 8, true⟩, ⟨3252150, 14, 0, 4, true, 2, 7, true⟩], (14, 1)⟩,
      ⟨6, 883, [⟨56512, 7, 0, 0, false, 0, 6, true⟩, ⟨57868101, 17, 0, 4, true, 0, 10, true⟩], (17, 1)⟩,
      ⟨6, 1369, [⟨350463, 9, 0, 1, false, 0, 8, true⟩, ⟨175231, 8, 0, 0, false, 2, 1, true⟩, ⟨44859096, 16, 0, 4, true, 1, 9, true⟩], (16, 1)⟩,
      ⟨5, 127, [⟨195453, 10, 0, 4, true, 1, 10, true⟩, ⟨391554, 11, 0, 4, true, 10, 11, true⟩, ⟨6102, 5, 0, 3, false, 9, 3, true⟩, ⟨24390, 7, 0, 2, false, 0, 2, true⟩], (7, 1)⟩,
      ⟨5, 289, [⟨55485, 7, 0, 4, true, 0, 6, true⟩, ⟨13878, 5, 0, 3, false, 3, 1, true⟩, ⟨55494, 7, 0, 2, false, 0, 2, true⟩], (7, 1)⟩,
      ⟨5, 451, [⟨22167513, 15, 0, 4, true, 0, 14, true⟩, ⟨11083797, 14, 0, 4, true, 3, 2, true⟩], (14, 1)⟩,
      ⟨6, 1045, [⟨534870, 10, 0, 3, false, 0, 9, true⟩, ⟨1567, 0, 1, 0, false, 10, 0, true⟩, ⟨66852, 7, 0, 3, true, 0, 7, true⟩, ⟨4280769, 13, 0, 4, false, 3, 9, true⟩, ⟨2140371, 12, 0, 3, false, 3, 2, true⟩, ⟨1070181, 11, 0, 2, false, 4, 3, true⟩, ⟨2140353, 12, 0, 2, false, 2, 3, true⟩, ⟨66882, 7, 0, 1, false, 12, 7, true⟩], (7, 1)⟩
    ]
  | 23 => [
      ⟨5, 23, [⟨8829, 8, 0, 4, true, 0, 7, true⟩, ⟨2214, 6, 0, 3, false, 3, 1, true⟩, ⟨8838, 8, 0, 2, false, 0, 2, true⟩, ⟨829, 3, 1, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 185, [⟨370, 2, 0, 0, false, 0, 1, true⟩, ⟨94690, 10, 0, 0, false, 0, 8, true⟩, ⟨757512, 13, 0, 4, true, 7, 10, true⟩, ⟨5922, 6, 0, 2, false, 8, 1, true⟩, ⟨23682, 8, 0, 1, false, 0, 2, true⟩, ⟨6661, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 671, [⟨2748411, 13, 0, 4, true, 0, 12, true⟩, ⟨85890, 8, 0, 1, false, 6, 1, true⟩, ⟨24157, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 1157, [⟨148077, 8, 0, 2, false, 0, 7, true⟩, ⟨296145, 9, 0, 2, false, 2, 3, true⟩, ⟨148068, 8, 0, 4, true, 7, 6, true⟩, ⟨9261, 4, 0, 3, false, 4, 0, true⟩, ⟨37026, 6, 0, 2, false, 1, 3, true⟩, ⟨148098, 8, 0, 1, false, 0, 2, true⟩, ⟨41653, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨5, 347, [⟨34111449, 16, 0, 4, true, 0, 15, true⟩, ⟨17055765, 15, 0, 4, true, 3, 2, true⟩, ⟨12493, 3, 1, 0, true, 14, 2, true⟩], (3, 1)⟩,
      ⟨6, 77, [⟨4950, 7, 0, 2, true, 1, 7, true⟩, ⟨1242, 5, 0, 3, true, 2, 0, true⟩, ⟨19764, 9, 0, 4, false, 1, 5, true⟩, ⟨39447, 10, 0, 4, false, 4, 5, true⟩, ⟨9858, 8, 0, 1, false, 8, 6, true⟩, ⟨2773, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 563, [⟨288255, 10, 0, 1, false, 0, 9, true⟩, ⟨9224118, 15, 0, 4, true, 2, 7, true⟩, ⟨20269, 3, 2, 0, true, 14, 2, true⟩], (3, 1)⟩,
      ⟨6, 1049, [⟨537087, 10, 0, 1, false, 0, 9, true⟩, ⟨268543, 9, 0, 0, false, 2, 1, true⟩, ⟨68746968, 17, 0, 4, true, 1, 9, true⟩, ⟨37765, 3, 2, 0, true, 16, 2, true⟩], (3, 1)⟩,
      ⟨5, 239, [⟨91776, 8, 0, 1, false, 0, 7, true⟩, ⟨5873634, 14, 0, 4, true, 0, 6, true⟩, ⟨8605, 3, 1, 0, true, 13, 2, true⟩], (3, 1)⟩,
      ⟨6, 401, [⟨205311, 10, 0, 1, false, 0, 9, true⟩, ⟨3284955, 14, 0, 4, true, 2, 6, true⟩, ⟨14437, 3, 2, 0, true, 13, 2, true⟩], (3, 1)⟩,
      ⟨6, 887, [⟨56790, 7, 0, 2, true, 1, 7, true⟩, ⟨3633417, 13, 0, 4, true, 5, 11, true⟩, ⟨908361, 11, 0, 3, false, 2, 0, true⟩, ⟨113545, 8, 0, 0, false, 3, 0, true⟩, ⟨113538, 8, 0, 1, false, 7, 7, true⟩, ⟨31933, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 1373, [⟨351459, 9, 0, 4, true, 0, 8, true⟩, ⟨2812023, 12, 0, 3, false, 4, 7, true⟩, ⟨5624019, 13, 0, 3, false, 2, 3, true⟩, ⟨11248011, 14, 0, 3, false, 4, 5, true⟩, ⟨5624001, 13, 0, 2, false, 3, 2, true⟩, ⟨11247822, 14, 0, 4, false, 6, 7, true⟩], (14, 1)⟩,
      ⟨4, 131, [⟨1207305, 11, 0, 4, true, 0, 10, true⟩, ⟨4717, 3, 0, 0, true, 10, 2, true⟩], (3, 1)⟩
    ]
  | 25 => [
      ⟨4, 25, [⟨460809, 12, 0, 4, true, 0, 11, true⟩, ⟨230445, 11, 0, 4, true, 3, 2, true⟩], (11, 1)⟩,
      ⟨5, 79, [⟨971109, 13, 0, 4, false, 1, 13, true⟩, ⟨2134, 1, 2, 0, true, 12, 0, true⟩], (1, 1)⟩,
      ⟨5, 241, [⟨185088, 9, 0, 1, false, 0, 8, true⟩, ⟨11845602, 15, 0, 4, true, 0, 6, true⟩, ⟨185094, 9, 0, 2, true, 10, 4, true⟩], (9, 1)⟩,
      ⟨6, 403, [⟨12906, 6, 0, 3, true, 1, 6, true⟩, ⟨206388, 10, 0, 4, false, 1, 5, true⟩, ⟨412695, 11, 0, 4, false, 4, 5, true⟩], (11, 1)⟩,
      ⟨6, 889, [⟨29131650, 16, 0, 4, false, 1, 16, true⟩, ⟨24004, 1, 3, 0, true, 15, 0, true⟩], (1, 1)⟩,
      ⟨6, 1375, [⟨1407999, 11, 0, 1, false, 0, 10, true⟩, ⟨45055926, 16, 0, 4, true, 2, 7, true⟩, ⟨352002, 9, 0, 1, true, 11, 4, true⟩], (9, 1)⟩,
      ⟨4, 133, [⟨76626, 7, 0, 4, false, 1, 7, true⟩], (7, 1)⟩
    ]
  | 29 => [
      ⟨6, 29, [⟨14850, 10, 0, 3, true, 0, 9, true⟩, ⟨951426, 16, 0, 4, false, 2, 8, true⟩, ⟨29730, 11, 0, 1, false, 7, 2, true⟩, ⟨16723, 7, 2, 0, false, 4, 0, true⟩, ⟨784, 1, 3, 0, true, 6, 0, true⟩], (1, 1)⟩,
      ⟨6, 515, [⟨263682, 10, 0, 3, true, 0, 9, true⟩, ⟨135013797, 19, 0, 4, false, 2, 11, true⟩, ⟨270027513, 20, 0, 4, false, 2, 3, true⟩], (20, 1)⟩,
      ⟨6, 1001, [⟨32800707, 16, 0, 4, true, 0, 15, true⟩, ⟨144145, 5, 2, 0, true, 14, 3, true⟩, ⟨72073, 4, 2, 0, true, 5, 4, true⟩, ⟨36037, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 191, [⟨9183, 5, 0, 1, false, 1, 5, true⟩, ⟨18363, 6, 0, 1, false, 2, 3, true⟩, ⟨36723, 7, 0, 1, false, 4, 5, true⟩, ⟨18361, 6, 0, 0, false, 3, 2, true⟩, ⟨2347461, 13, 0, 4, false, 6, 13, true⟩, ⟨1173717, 12, 0, 3, false, 2, 1, true⟩], (12, 1)⟩,
      ⟨5, 353, [⟨16959, 5, 0, 1, false, 1, 5, true⟩, ⟨33915, 6, 0, 1, false, 2, 3, true⟩, ⟨67827, 7, 0, 1, false, 4, 5, true⟩, ⟨33913, 6, 0, 0, false, 3, 2, true⟩, ⟨17352468, 15, 0, 4, false, 6, 15, true⟩], (15, 1)⟩,
      ⟨5, 83, [⟨8159049, 16, 0, 4, true, 0, 15, true⟩, ⟨4079565, 15, 0, 4, true, 3, 2, true⟩, ⟨11953, 5, 1, 0, true, 13, 3, true⟩, ⟨5977, 4, 1, 0, true, 5, 4, true⟩, ⟨2989, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 245, [⟨188163, 9, 0, 4, true, 0, 8, true⟩, ⟨1505466, 12, 0, 4, false, 1, 4, true⟩, ⟨6616, 1, 2, 0, true, 11, 0, true⟩], (1, 1)⟩,
      ⟨5, 407, [⟨160038909, 18, 0, 4, true, 0, 17, true⟩, ⟨234433, 7, 1, 0, true, 14, 3, true⟩, ⟨117217, 6, 1, 0, true, 4, 3, true⟩, ⟨58609, 5, 1, 0, true, 4, 3, true⟩, ⟨29305, 4, 1, 0, true, 5, 4, true⟩, ⟨14653, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨4, 137, [⟨19773, 5, 0, 2, false, 1, 5, true⟩, ⟨39537, 6, 0, 2, false, 2, 3, true⟩, ⟨79065, 7, 0, 2, false, 4, 5, true⟩, ⟨39531, 6, 0, 1, false, 3, 2, true⟩, ⟨315738, 9, 0, 4, false, 6, 9, true⟩, ⟨1262898, 11, 0, 3, false, 0, 2, true⟩, ⟨78931, 7, 0, 0, false, 4, 0, true⟩, ⟨3700, 1, 1, 0, true, 6, 0, true⟩], (1, 1)⟩
    ]
  | 31 => [
      ⟨4, 31, [⟨35802, 8, 0, 4, false, 1, 8, true⟩, ⟨143217, 10, 0, 2, true, 7, 9, true⟩, ⟨71613, 9, 0, 2, true, 3, 2, true⟩, ⟨142965, 10, 0, 4, false, 6, 7, true⟩], (10, 1)⟩,
      ⟨5, 85, [⟨130572, 10, 0, 4, false, 1, 10, true⟩, ⟨6121, 4, 1, 0, true, 10, 4, true⟩, ⟨3061, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 247, [⟨94851, 8, 0, 4, true, 0, 7, true⟩, ⟨758970, 11, 0, 4, false, 1, 4, true⟩, ⟨3035826, 13, 0, 3, false, 0, 2, true⟩, ⟨6071625, 14, 0, 3, false, 4, 5, true⟩, ⟨379477, 10, 0, 0, true, 6, 2, true⟩, ⟨758898, 11, 0, 2, false, 8, 9, true⟩], (11, 1)⟩,
      ⟨5, 409, [⟨20102985, 15, 0, 4, true, 0, 14, true⟩, ⟨10051533, 14, 0, 4, true, 3, 2, true⟩, ⟨29449, 4, 1, 0, true, 14, 4, true⟩, ⟨14725, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 139, [⟨854469, 12, 0, 4, false, 1, 12, true⟩, ⟨427221, 11, 0, 3, false, 2, 1, true⟩, ⟨427122, 11, 0, 2, false, 10, 10, true⟩], (11, 1)⟩,
      ⟨6, 301, [⟨77058, 9, 0, 3, true, 0, 8, true⟩, ⟨19726821, 17, 0, 4, false, 1, 9, true⟩, ⟨39453561, 18, 0, 4, false, 2, 3, true⟩, ⟨32509, 3, 3, 0, true, 17, 2, true⟩, ⟨21673, 4, 2, 0, true, 3, 4, true⟩, ⟨10837, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 787, [⟨201474, 9, 0, 3, true, 0, 8, true⟩, ⟨12895362, 15, 0, 4, false, 2, 8, true⟩, ⟨1611909, 12, 0, 2, false, 7, 4, true⟩, ⟨3223809, 13, 0, 2, false, 2, 3, true⟩, ⟨100740, 8, 0, 1, false, 8, 3, true⟩, ⟨21250, 1, 3, 0, true, 7, 0, true⟩], (1, 1)⟩,
      ⟨6, 1273, [⟨20856771, 15, 0, 4, true, 0, 14, true⟩, ⟨91657, 4, 2, 0, true, 15, 4, true⟩, ⟨45829, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 463, [⟨1422360, 11, 0, 4, false, 1, 11, true⟩, ⟨33337, 4, 1, 0, true, 11, 4, true⟩, ⟨16669, 3, 1, 0, true, 3, 2, true⟩], (3, 1)⟩
    ]
  | 35 => [
      ⟨5, 35, [⟨840, 4, 0, 1, false, 0, 3, true⟩, ⟨3440232, 16, 0, 4, true, 4, 16, true⟩, ⟨1261, 3, 1, 0, true, 15, 2, true⟩], (3, 1)⟩,
      ⟨5, 197, [⟨4728, 4, 0, 1, false, 0, 3, true⟩, ⟨1210278, 12, 0, 1, false, 0, 8, true⟩, ⟨2420550, 13, 0, 3, true, 7, 8, true⟩, ⟨605151, 11, 0, 4, true, 3, 1, true⟩, ⟨7093, 3, 1, 0, true, 10, 2, true⟩], (3, 1)⟩,
      ⟨6, 359, [⟨2940867, 14, 0, 4, true, 0, 13, true⟩, ⟨12925, 3, 2, 0, true, 13, 2, true⟩], (3, 1)⟩,
      ⟨6, 845, [⟨27688959, 16, 0, 4, true, 0, 15, true⟩, ⟨121681, 5, 2, 0, true, 14, 3, true⟩, ⟨60841, 4, 2, 0, true, 5, 4, true⟩, ⟨30421, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 1331, [⟨170370, 8, 0, 3, true, 0, 7, true⟩, ⟨43614693, 16, 0, 4, false, 1, 9, true⟩, ⟨87229305, 17, 0, 4, false, 2, 3, true⟩, ⟨71875, 2, 3, 0, true, 16, 1, true⟩, ⟨47917, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨4, 89, [⟨6408, 4, 0, 2, false, 0, 3, true⟩, ⟨6561333, 14, 0, 2, true, 2, 12, true⟩, ⟨1640331, 12, 0, 4, true, 6, 4, true⟩, ⟨820206, 11, 0, 4, true, 4, 3, true⟩, ⟨3205, 3, 0, 0, true, 10, 2, true⟩], (3, 1)⟩,
      ⟨4, 143, [⟨1320732, 11, 0, 3, false, 1, 11, true⟩, ⟨20631, 5, 0, 1, false, 11, 5, true⟩, ⟨41259, 6, 0, 1, false, 2, 3, true⟩, ⟨329589, 9, 0, 4, false, 6, 9, true⟩, ⟨659097, 10, 0, 4, false, 2, 3, true⟩, ⟨329535, 9, 0, 3, false, 4, 3, true⟩], (9, 1)⟩
    ]
  | 37 => [
      ⟨4, 37, [⟨10911753, 16, 0, 4, true, 0, 15, true⟩, ⟨5455917, 15, 0, 4, true, 3, 2, true⟩, ⟨15985, 5, 1, 0, false, 10, 0, true⟩, ⟨1364040, 13, 0, 4, true, 3, 11, true⟩], (13, 1)⟩,
      ⟨6, 91, [⟨1490886, 15, 0, 4, true, 0, 14, true⟩], (15, 1)⟩,
      ⟨6, 577, [⟨577, 1, 0, 0, false, 0, 0, true⟩, ⟨295326, 10, 0, 4, true, 1, 10, true⟩, ⟨147720, 9, 0, 1, false, 4, 3, true⟩, ⟨15580, 1, 3, 0, true, 8, 0, true⟩], (1, 1)⟩,
      ⟨5, 253, [⟨777204, 11, 0, 2, false, 0, 10, true⟩, ⟨1554409, 12, 0, 0, true, 7, 8, true⟩, ⟨777205, 11, 0, 0, true, 3, 2, true⟩, ⟨777195, 11, 0, 4, true, 5, 5, true⟩], (11, 1)⟩,
      ⟨5, 415, [⟨1245, 1, 0, 1, false, 0, 0, true⟩, ⟨10196289, 14, 0, 2, true, 1, 14, true⟩, ⟨5098149, 13, 0, 2, true, 3, 2, true⟩, ⟨10196307, 14, 0, 3, true, 3, 4, true⟩, ⟨5098167, 13, 0, 3, true, 3, 2, true⟩, ⟨318654, 9, 0, 4, true, 7, 3, true⟩, ⟨318744, 9, 0, 2, false, 3, 3, true⟩, ⟨11206, 1, 2, 0, true, 8, 0, true⟩], (1, 1)⟩,
      ⟨4, 145, [⟨5345109, 13, 0, 4, false, 0, 12, true⟩, ⟨10690137, 14, 0, 4, false, 2, 3, true⟩, ⟨21380193, 15, 0, 4, false, 4, 5, true⟩, ⟨2672523, 12, 0, 2, false, 3, 0, true⟩, ⟨167022, 8, 0, 4, true, 10, 6, true⟩, ⟨334152, 9, 0, 3, false, 2, 3, true⟩, ⟨3916, 1, 1, 0, true, 8, 0, true⟩], (1, 1)⟩,
      ⟨6, 1063, [⟨1063, 1, 0, 0, false, 0, 0, true⟩, ⟨4353273, 13, 0, 2, false, 1, 13, true⟩, ⟨544159, 10, 0, 0, false, 3, 0, true⟩, ⟨8706528, 14, 0, 4, true, 9, 13, true⟩, ⟨272136, 9, 0, 1, false, 8, 3, true⟩, ⟨28702, 1, 3, 0, true, 8, 0, true⟩], (1, 1)⟩
    ]
  | 41 => [
      ⟨5, 41, [⟨1971, 5, 0, 3, true, 0, 4, true⟩, ⟨495, 3, 0, 2, false, 2, 0, true⟩, ⟨126198, 11, 0, 4, false, 1, 9, true⟩, ⟨7887, 7, 0, 1, false, 4, 0, true⟩, ⟨15771, 8, 0, 1, false, 2, 3, true⟩, ⟨126045, 11, 0, 2, false, 7, 10, true⟩, ⟨1108, 1, 2, 0, true, 10, 0, true⟩], (1, 1)⟩,
      ⟨5, 203, [⟨9747, 5, 0, 3, true, 0, 4, true⟩, ⟨1247400, 12, 0, 4, false, 0, 7, true⟩, ⟨4989546, 14, 0, 3, false, 0, 2, true⟩, ⟨9979065, 15, 0, 3, false, 3, 4, true⟩, ⟨7309, 3, 1, 0, true, 14, 2, true⟩], (3, 1)⟩,
      ⟨5, 365, [⟨17523, 5, 0, 3, true, 0, 4, true⟩, ⟨560682, 10, 0, 4, false, 0, 5, true⟩], (10, 1)⟩,
      ⟨4, 95, [⟨219510, 9, 0, 4, false, 1, 9, true⟩, ⟨13719, 5, 0, 1, false, 4, 0, true⟩, ⟨27435, 6, 0, 1, false, 2, 3, true⟩, ⟨3429, 3, 0, 3, true, 6, 3, true⟩, ⟨54756, 7, 0, 4, false, 0, 4, true⟩, ⟨875799, 11, 0, 3, false, 5, 9, true⟩, ⟨2566, 1, 1, 0, true, 10, 0, true⟩], (1, 1)⟩,
      ⟨6, 149, [⟨1191, 4, 0, 1, false, 0, 3, true⟩, ⟨19035, 8, 0, 4, true, 2, 6, true⟩, ⟨152631, 11, 0, 3, false, 3, 6, true⟩, ⟨305235, 12, 0, 3, false, 2, 3, true⟩, ⟨152613, 11, 0, 2, false, 4, 3, true⟩, ⟨76305, 10, 0, 1, false, 2, 1, true⟩, ⟨85843, 7, 2, 0, false, 3, 0, true⟩, ⟨4024, 1, 3, 0, true, 6, 0, true⟩], (1, 1)⟩,
      ⟨6, 635, [⟨1270, 2, 0, 0, false, 0, 1, true⟩, ⟨81273, 8, 0, 1, true, 0, 6, true⟩, ⟨2600757, 13, 0, 2, false, 1, 6, true⟩, ⟨5201496, 14, 0, 4, true, 8, 9, true⟩, ⟨650271, 11, 0, 1, false, 8, 5, true⟩, ⟨17146, 1, 3, 0, true, 10, 0, true⟩], (1, 1)⟩,
      ⟨6, 1121, [⟨2242, 2, 0, 0, false, 0, 1, true⟩, ⟨143481, 8, 0, 1, true, 0, 6, true⟩, ⟨2295702, 12, 0, 4, true, 0, 4, true⟩, ⟨1147935, 11, 0, 1, false, 6, 5, true⟩, ⟨30268, 1, 3, 0, true, 10, 0, true⟩], (1, 1)⟩,
      ⟨5, 311, [⟨1910790, 12, 0, 4, true, 0, 11, true⟩, ⟨955485, 11, 0, 2, false, 6, 5, true⟩, ⟨8398, 1, 2, 0, true, 10, 0, true⟩], (1, 1)⟩,
      ⟨5, 473, [⟨90810, 7, 0, 2, false, 0, 6, true⟩, ⟨363241, 9, 0, 0, true, 7, 9, true⟩, ⟨5811858, 13, 0, 3, true, 0, 4, true⟩, ⟨1452978, 11, 0, 4, true, 2, 0, true⟩, ⟨1453149, 11, 0, 2, false, 5, 5, true⟩, ⟨12772, 1, 2, 0, true, 10, 0, true⟩], (1, 1)⟩
    ]
  | 43 => [
      ⟨4, 43, [⟨49653, 8, 0, 4, false, 1, 8, true⟩, ⟨99225, 9, 0, 4, false, 2, 3, true⟩, ⟨49599, 8, 0, 3, false, 4, 3, true⟩, ⟨49581, 8, 0, 2, false, 6, 6, true⟩, ⟨99153, 9, 0, 2, false, 2, 3, true⟩], (9, 1)⟩,
      ⟨4, 97, [⟨3492, 3, 0, 2, false, 0, 2, true⟩, ⟨3575349, 13, 0, 2, true, 3, 13, true⟩, ⟨893835, 11, 0, 4, true, 6, 4, true⟩, ⟨446958, 10, 0, 4, true, 4, 3, true⟩], (10, 1)⟩,
      ⟨4, 151, [⟨696276, 10, 0, 4, false, 1, 10, true⟩, ⟨2785050, 12, 0, 3, false, 0, 2, true⟩, ⟨1360, 1, 0, 0, true, 11, 0, true⟩, ⟨174015, 8, 0, 3, false, 1, 8, true⟩, ⟨173997, 8, 0, 2, false, 6, 6, true⟩, ⟨347985, 9, 0, 2, false, 2, 3, true⟩], (9, 1)⟩
    ]
  | 47 => [
      ⟨5, 47, [⟨288765, 12, 0, 4, true, 0, 11, true⟩, ⟨144423, 11, 0, 4, false, 6, 5, true⟩, ⟨1693, 3, 1, 0, true, 10, 2, true⟩], (3, 1)⟩,
      ⟨6, 209, [⟨428013, 12, 0, 2, false, 0, 11, true⟩, ⟨856017, 13, 0, 2, false, 2, 3, true⟩, ⟨428004, 12, 0, 4, true, 7, 6, true⟩, ⟨26757, 8, 0, 3, false, 4, 0, true⟩, ⟨107010, 10, 0, 2, false, 1, 3, true⟩, ⟨30097, 5, 2, 0, true, 8, 3, true⟩, ⟨15049, 4, 2, 0, true, 5, 4, true⟩, ⟨7525, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨6, 695, [⟨355779, 10, 0, 3, true, 0, 9, true⟩, ⟨177903, 9, 0, 3, true, 3, 2, true⟩, ⟨355833, 10, 0, 4, true, 3, 4, true⟩, ⟨2846826, 13, 0, 4, false, 2, 5, true⟩], (13, 1)⟩,
      ⟨6, 1181, [⟨77398011, 17, 0, 4, true, 0, 16, true⟩, ⟨170065, 5, 2, 0, true, 15, 3, true⟩, ⟨85033, 4, 2, 0, true, 5, 4, true⟩, ⟨42517, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩,
      ⟨5, 371, [⟨71289, 7, 0, 2, false, 1, 7, true⟩, ⟨142569, 8, 0, 2, false, 3, 4, true⟩, ⟨285129, 9, 0, 2, false, 3, 4, true⟩, ⟨35641, 6, 0, 0, false, 3, 0, true⟩, ⟨2279664, 12, 0, 4, false, 6, 12, true⟩, ⟨9118602, 14, 0, 3, false, 0, 2, true⟩], (14, 1)⟩,
      ⟨5, 101, [⟨9696, 6, 0, 1, false, 0, 5, true⟩, ⟨1241010, 13, 0, 2, false, 0, 7, true⟩, ⟨620460, 12, 0, 4, true, 11, 10, true⟩, ⟨310338, 11, 0, 3, false, 6, 5, true⟩], (11, 1)⟩,
      ⟨5, 263, [⟨202203, 9, 0, 3, false, 1, 9, true⟩, ⟨404379, 10, 0, 3, false, 3, 4, true⟩, ⟨202185, 9, 0, 2, false, 3, 2, true⟩, ⟨25273, 6, 0, 0, false, 3, 0, true⟩, ⟨202014, 9, 0, 4, false, 6, 9, true⟩, ⟨808002, 11, 0, 3, false, 0, 2, true⟩], (11, 1)⟩,
      ⟨5, 425, [⟨1306449, 11, 0, 4, false, 1, 11, true⟩, ⟨2612817, 12, 0, 4, false, 3, 4, true⟩, ⟨326601, 9, 0, 2, false, 3, 0, true⟩, ⟨40825, 6, 0, 0, false, 3, 0, true⟩, ⟨1305720, 11, 0, 4, false, 6, 11, true⟩, ⟨5222826, 13, 0, 3, false, 0, 2, true⟩], (13, 1)⟩,
      ⟨4, 155, [⟨22855689, 15, 0, 4, true, 0, 14, true⟩, ⟨11427885, 14, 0, 4, true, 3, 2, true⟩, ⟨22321, 5, 0, 0, true, 12, 3, true⟩, ⟨11161, 4, 0, 0, true, 5, 4, true⟩, ⟨5581, 3, 0, 0, true, 3, 2, true⟩], (3, 1)⟩
    ]
  | 49 => [
      ⟨3, 49, [⟨21222, 5, 0, 4, false, 1, 5, true⟩, ⟨42363, 6, 0, 4, false, 5, 6, true⟩], (6, 1)⟩
    ]
  | 53 => [
      ⟨4, 53, [⟨1953801, 13, 0, 4, true, 0, 12, true⟩, ⟨976941, 12, 0, 4, true, 3, 2, true⟩, ⟨1909, 3, 0, 0, true, 11, 2, true⟩], (3, 1)⟩,
      ⟨6, 107, [⟨13635, 8, 0, 3, true, 0, 7, true⟩, ⟨6831, 7, 0, 3, true, 3, 2, true⟩, ⟨219510, 12, 0, 4, false, 4, 9, true⟩, ⟨13698, 8, 0, 2, false, 11, 7, true⟩, ⟨3853, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 593, [⟨75843, 8, 0, 3, true, 0, 7, true⟩, ⟨37935, 7, 0, 3, true, 3, 2, true⟩, ⟨75897, 8, 0, 4, true, 3, 4, true⟩, ⟨18981, 6, 0, 3, false, 2, 0, true⟩, ⟨75906, 8, 0, 2, false, 1, 3, true⟩, ⟨21349, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 1079, [⟨552609, 10, 0, 3, true, 1, 10, true⟩, ⟨1105245, 11, 0, 4, true, 1, 2, true⟩, ⟨34533, 6, 0, 3, false, 6, 1, true⟩, ⟨138114, 8, 0, 2, false, 1, 3, true⟩, ⟨38845, 3, 2, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨5, 269, [⟨105775065, 18, 0, 4, true, 0, 17, true⟩, ⟨52887573, 17, 0, 4, true, 3, 2, true⟩, ⟨413190, 10, 0, 2, true, 11, 4, true⟩, ⟨9685, 3, 1, 0, true, 9, 2, true⟩], (3, 1)⟩,
      ⟨5, 431, [⟨662013, 10, 0, 4, true, 0, 9, true⟩, ⟨165510, 8, 0, 3, false, 3, 1, true⟩, ⟨15517, 3, 1, 0, true, 7, 2, true⟩], (3, 1)⟩,
      ⟨6, 161, [⟨164835, 11, 0, 4, true, 0, 10, true⟩, ⟨1319031, 14, 0, 3, false, 4, 7, true⟩, ⟨8695, 2, 3, 0, true, 13, 1, true⟩, ⟨5797, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨6, 647, [⟨2649942, 13, 0, 3, false, 0, 12, true⟩, ⟨2649996, 13, 0, 4, true, 10, 10, true⟩, ⟨5300343, 14, 0, 3, false, 6, 7, true⟩, ⟨34939, 2, 3, 0, true, 13, 1, true⟩, ⟨23293, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩,
      ⟨6, 1133, [⟨4640598, 13, 0, 3, false, 0, 12, true⟩, ⟨18127, 5, 0, 0, false, 9, 1, true⟩, ⟨9280980, 14, 0, 4, true, 2, 11, true⟩, ⟨18563337, 15, 0, 4, true, 7, 8, true⟩], (15, 1)⟩,
      ⟨6, 323, [⟨661503, 12, 0, 1, false, 0, 11, true⟩, ⟨21168054, 17, 0, 4, true, 2, 7, true⟩, ⟨165378, 10, 0, 1, true, 11, 4, true⟩, ⟨11629, 3, 2, 0, true, 9, 2, true⟩], (3, 1)⟩,
      ⟨6, 1295, [⟨5304285, 13, 0, 4, true, 0, 12, true⟩, ⟨82890, 7, 0, 3, true, 9, 3, true⟩, ⟨1326132, 11, 0, 4, false, 1, 5, true⟩, ⟨2652183, 12, 0, 4, false, 4, 5, true⟩, ⟨46621, 3, 2, 0, true, 11, 2, true⟩], (3, 1)⟩,
      ⟨5, 485, [⟨744960, 10, 0, 1, false, 0, 9, true⟩, ⟨47677410, 16, 0, 4, true, 0, 6, true⟩, ⟨744966, 10, 0, 2, true, 10, 4, true⟩, ⟨17461, 3, 1, 0, true, 9, 2, true⟩], (3, 1)⟩,
      ⟨6, 809, [⟨53015877, 17, 0, 4, false, 0, 16, true⟩, ⟨103545, 8, 0, 3, true, 13, 4, true⟩, ⟨53019522, 17, 0, 4, false, 1, 10, true⟩, ⟨43687, 2, 3, 0, true, 16, 1, true⟩, ⟨29125, 3, 2, 0, true, 1, 2, true⟩], (3, 1)⟩
    ]
  | _ => []

private theorem oddNineRows_checked : ∀ r : Fin 54, (oddNineRows r.val).all OddNineRow.checked = true := by
  decide

private theorem oddNineRows_cover : ∀ i : Fin 1458, i.val % 2 = 1 → i.val % 3 ≠ 0 →
    (oddNineRows (i.val % 54)).any (fun r => decide (i.val % r.modulus = r.residue)) = true := by
  decide

/-- Every positive odd ternary unit can be compared with its ninefold
multiple using the same raw budget, under the compatible weight. -/
theorem triplingOddNine_of_unitWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b u : ℕ} (ho : Odd u) (hunit : u % 3 ≠ 0) (hprice : 2 ^ 33 * u ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * u) ↔ P u := by
  let i : Fin 1458 := ⟨u % 1458, Nat.mod_lt _ (by decide)⟩
  have hodd : i.val % 2 = 1 := by
    change (u % 1458) % 2 = 1
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 1458)]
    exact Nat.odd_iff.mp ho
  have hunit' : i.val % 3 ≠ 0 := by
    change (u % 1458) % 3 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 1458)]
  obtain ⟨r, hrmem, hrmatch⟩ := List.any_eq_true.mp (oddNineRows_cover i hodd hunit')
  have htable := oddNineRows_checked ⟨i.val % 54, Nat.mod_lt _ (by decide)⟩
  have hrcheck := (List.all_eq_true.mp htable) r hrmem
  change (decide (r.precision ≤ 6) && r.chart.checked r.family) = true at hrcheck
  rw [Bool.and_eq_true] at hrcheck
  obtain ⟨hprecision, hchart⟩ := hrcheck
  have hdiv : r.modulus ∣ 1458 := by
    change 2 * 3 ^ r.precision ∣ 2 * 3 ^ 6
    exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (of_decide_eq_true hprecision))
  have hres : u % r.family.modulus = r.family.residue := by
    change u % r.modulus = r.residue
    rw [← Nat.mod_mod_of_dvd u hdiv]
    exact of_decide_eq_true hrmatch
  have hpath := triplingAgreement_of_affineCofactorChart hp hW hchart hres
    (show r.chart.index = (u / r.family.modulus) % 2 ^ r.chart.precision by
      simp [OddNineRow.chart, Nat.mod_one])
    hprice hbelow
  simpa only [OddNineRow.family, one_mul, add_zero] using hpath.symm

#print axioms triplingOddNine_of_unitWithBudget

end CollatzConjecture
