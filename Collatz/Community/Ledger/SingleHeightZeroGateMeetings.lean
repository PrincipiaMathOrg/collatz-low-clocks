import Collatz.Community.Ledger.SingleHeightTowerElimination
import Collatz.Community.Ledger.TriplingRankWall
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Unconditional zero-gate arithmetic orbit meetings on `244 + 576 * t`

By `TriplingRankWall.rank_wall`, no label-uniform helper transfer along any well-founded rank
can close a minimal non-meeting caller; progress past the wall requires direct arithmetic orbit
meetings `Meets b (9 * b - 1)` (which hold with **zero helpers** and **on every rank `W`**
via `TriplingRankWall.uniform_of_meets`).

This module establishes two unconditional zero-gate meeting families directly on the sole
remaining single-height class `244 + 576 * t`:

1. **Universal balanced-anchor theorem** (`balanced_anchor_meets`, `balanced_anchor_uniform`):
   for EVERY positive anchor `a ≥ 1` whose lower arm `a` and upper arm `81 * a - 55` reach `1`
   with balanced shortcut invariant `λ(a) = λ(81 * a - 55) + 8` (i.e. `A1 + 2 * o2 + 8 = A2 + 2 * o1`,
   satisfied by 3,664 of the first 50,000 positive integers, starting with `a = 7`, `81*7 - 55 = 512`),
   EVERY `t` with `35 + 81 * t = a + 2 ^ g * w` (`g ≥ max A1 A2`, both even and odd `g`, ALL `w : ℕ`)
   satisfies `Meets (244 + 576 * t) (9 * (244 + 576 * t) - 1)` with **zero gates, zero rank, and
   zero threshold `G`**.
2. **731 kernel-certified affine zero-gate meeting progressions** (`allZeroGateMeets`,
   depth `≤ 18`, combined measure `0.9365%` of `244 + 576 * t`, starting with `t = 164 + 1024 * u`):
   `zeroGateMeet_of_mem` and `zeroGateMeet_uniform` prove `Meets` and `TriplingRankWall.Uniform W`
   for EVERY rank `W : ℕ → ℕ` simultaneously.
-/

namespace CollatzConjecture.SingleHeightZeroGateMeetings

open Function
open LinkReachWall (Meets)
open TriplingRankWall (Uniform uniform_of_meets)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open SingleHeightTowerElimination (spin12_even spin12_odd)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

/-! ## Section 1: Universal balanced-anchor zero-gate meeting theorem (`λ(a) = λ(81a - 55) + 8`) -/

private theorem h3_six_steps (t : ℕ) :
    shortcutStep^[6] (244 + 576 * t) = 35 + 81 * t ∧
    shortcutStep^[6] (9 * (244 + 576 * t) - 1) = 2780 + 6561 * t := by
  have hl : shortcutStep^[6] (value ⟨244, 576⟩ t) = value (endpoint ⟨244, 576⟩ 6) t :=
    endpoint_value ⟨244, 576⟩ 6 t (by decide)
  have hr : shortcutStep^[6] (value (upper ⟨244, 576⟩) t) =
      value (endpoint (upper ⟨244, 576⟩) 6) t :=
    endpoint_value (upper ⟨244, 576⟩) 6 t (by decide)
  have hu : value (upper ⟨244, 576⟩) t = 9 * value ⟨244, 576⟩ t - 1 :=
    upper_value ⟨244, 576⟩ t (by decide)
  have he1 : endpoint ⟨244, 576⟩ 6 = ⟨35, 81⟩ := by decide
  have he2 : endpoint (upper ⟨244, 576⟩) 6 = ⟨2780, 6561⟩ := by decide
  rw [he1] at hl
  rw [he2, hu] at hr
  exact ⟨hl, hr⟩

/-- **Universal balanced-anchor zero-gate meeting theorem**: whenever positive anchor `a ≥ 1`
and its upper partner `81 * a - 55` reach `1` in `A1, A2` shortcut steps with odd-step
counts `o1, o2` satisfying `A1 + 2 * o2 + 8 = A2 + 2 * o1` (equivalently `λ(a) = λ(81a - 55) + 8`),
BOTH arms of `244 + 576 * t` meet at the exact same integer at shortcut step `6 + g` for
**every** `g ≥ max A1 A2` (both parities) and **every** `w : ℕ`, with zero gates and zero rank. -/
theorem balanced_anchor_meets {a A1 A2 o1 o2 g w t : ℕ} (ha : 1 ≤ a)
    (hstep1 : ∀ m, shortcutStep^[A1] (a + 2 ^ A1 * m) = 1 + 3 ^ o1 * m)
    (hstep2 : ∀ m, shortcutStep^[A2] ((81 * a - 55) + 2 ^ A2 * m) = 1 + 3 ^ o2 * m)
    (hbal : A1 + 2 * o2 + 8 = A2 + 2 * o1)
    (hg : max A1 A2 ≤ g) (heq : 35 + 81 * t = a + 2 ^ g * w) :
    Meets (244 + 576 * t) (9 * (244 + 576 * t) - 1) := by
  obtain ⟨hl6, hr6⟩ := h3_six_steps t
  have hpar : (g - A1) % 2 = (g - A2) % 2 := by omega
  have hl_A1 : shortcutStep^[A1] (35 + 81 * t) = 1 + 2 ^ (g - A1) * (3 ^ o1 * w) := by
    have hsplit : 35 + 81 * t = a + 2 ^ A1 * (2 ^ (g - A1) * w) := by
      rw [heq, ← Nat.mul_assoc, ← pow_add, show A1 + (g - A1) = g by omega]
    rw [hsplit, hstep1]
    ring
  have hr_A2 : shortcutStep^[A2] (2780 + 6561 * t) = 1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w) := by
    have hmul : 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) = 81 * (2 ^ g * w) := by
      rw [← Nat.mul_assoc, ← pow_add, show A2 + (g - A2) = g by omega]
      ring
    have h81 : 2780 + 6561 * t = 81 * (35 + 81 * t) - 55 := by omega
    have hsplit : 2780 + 6561 * t = (81 * a - 55) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) := by
      rw [h81, heq, hmul]; omega
    rw [hsplit, hstep2, pow_add, show (3 : ℕ) ^ 4 = 81 by decide]
    ring
  have hl_end : shortcutStep^[g + 6] (244 + 576 * t) =
      shortcutStep^[g - A1] (1 + 2 ^ (g - A1) * (3 ^ o1 * w)) := by
    rw [show g + 6 = (g - A1) + A1 + 6 by omega, iterate_add_apply, iterate_add_apply, hl6, hl_A1]
  have hr_end : shortcutStep^[g + 6] (9 * (244 + 576 * t) - 1) =
      shortcutStep^[g - A2] (1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w)) := by
    rw [show g + 6 = (g - A2) + A2 + 6 by omega, iterate_add_apply, iterate_add_apply, hr6, hr_A2]
  refine ⟨g + 6, g + 6, ?_⟩
  rw [hl_end, hr_end]
  by_cases hev : (g - A1) % 2 = 0
  · let q1 := (g - A1) / 2
    let q2 := (g - A2) / 2
    have hq1 : g - A1 = 2 * q1 := by omega
    have hq2 : g - A2 = 2 * q2 := by omega
    have h2_1 : 2 ^ (g - A1) = 4 ^ q1 := by
      rw [hq1, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    have h2_2 : 2 ^ (g - A2) = 4 ^ q2 := by
      rw [hq2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [h2_1, h2_2, hq1, hq2, spin12_even, spin12_even]
    have hexp : q1 + o1 = q2 + (o2 + 4) := by omega
    calc 1 + 3 ^ q1 * (3 ^ o1 * w) = 1 + 3 ^ (q1 + o1) * w := by rw [pow_add]; ring
      _ = 1 + 3 ^ (q2 + (o2 + 4)) * w := by rw [hexp]
      _ = 1 + 3 ^ q2 * (3 ^ (o2 + 4) * w) := by rw [pow_add]; ring
  · let q1 := (g - A1) / 2
    let q2 := (g - A2) / 2
    have hq1 : g - A1 = 2 * q1 + 1 := by omega
    have hq2 : g - A2 = 2 * q2 + 1 := by omega
    have h2_1 : 2 ^ (g - A1) = 2 * 4 ^ q1 := by
      rw [hq1, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
    have h2_2 : 2 ^ (g - A2) = 2 * 4 ^ q2 := by
      rw [hq2, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
    rw [h2_1, h2_2, hq1, hq2, spin12_odd, spin12_odd]
    have hexp : (q1 + 1) + o1 = (q2 + 1) + (o2 + 4) := by omega
    calc 2 + 3 ^ (q1 + 1) * (3 ^ o1 * w) = 2 + 3 ^ ((q1 + 1) + o1) * w := by rw [pow_add]; ring
      _ = 2 + 3 ^ ((q2 + 1) + (o2 + 4)) * w := by rw [hexp]
      _ = 2 + 3 ^ (q2 + 1) * (3 ^ (o2 + 4) * w) := by rw [pow_add]; ring

theorem balanced_anchor_uniform (W : ℕ → ℕ) {a A1 A2 o1 o2 g w t : ℕ} (ha : 1 ≤ a)
    (hstep1 : ∀ m, shortcutStep^[A1] (a + 2 ^ A1 * m) = 1 + 3 ^ o1 * m)
    (hstep2 : ∀ m, shortcutStep^[A2] ((81 * a - 55) + 2 ^ A2 * m) = 1 + 3 ^ o2 * m)
    (hbal : A1 + 2 * o2 + 8 = A2 + 2 * o1)
    (hg : max A1 A2 ≤ g) (heq : 35 + 81 * t = a + 2 ^ g * w) :
    Uniform W (244 + 576 * t) :=
  uniform_of_meets (balanced_anchor_meets ha hstep1 hstep2 hbal hg heq)

/-! ## Section 2: 731 kernel-certified affine zero-gate meeting progressions (depth ≤ 18) -/

def zeroGateForm (seed depth : ℕ) : Form :=
  ⟨244 + 576 * seed, 576 * 2 ^ depth⟩

def ZeroGateValid (p : ℕ × ℕ) : Bool :=
  decide (endpoint (zeroGateForm p.1 p.2) (6 + p.2) = endpoint (upper (zeroGateForm p.1 p.2)) (6 + p.2))

theorem zeroGate_meets {seed depth : ℕ} (ok : ZeroGateValid (seed, depth) = true) (u : ℕ) :
    Meets (244 + 576 * (seed + 2 ^ depth * u)) (9 * (244 + 576 * (seed + 2 ^ depth * u)) - 1) := by
  have heq : endpoint (zeroGateForm seed depth) (6 + depth) =
      endpoint (upper (zeroGateForm seed depth)) (6 + depth) := of_decide_eq_true ok
  have hdiv : 2 ^ (6 + depth) ∣ (zeroGateForm seed depth).slope := by
    unfold zeroGateForm; dsimp only
    rw [pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
    exact ⟨9, by ring⟩
  have hdivU : 2 ^ (6 + depth) ∣ (upper (zeroGateForm seed depth)).slope := by
    unfold upper zeroGateForm; dsimp only
    rw [pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
    exact ⟨81, by ring⟩
  have hl := endpoint_value (zeroGateForm seed depth) (6 + depth) u hdiv
  have hr := endpoint_value (upper (zeroGateForm seed depth)) (6 + depth) u hdivU
  have hu := upper_value (zeroGateForm seed depth) u (by unfold zeroGateForm; dsimp only; omega)
  have hval : value (zeroGateForm seed depth) u = 244 + 576 * (seed + 2 ^ depth * u) := by
    unfold value zeroGateForm; dsimp only; ring
  rw [hval] at hl hu
  rw [hu] at hr
  refine ⟨6 + depth, 6 + depth, ?_⟩
  rw [hl, hr, heq]

def zeroGateMeets0 : List (ℕ × ℕ) := [
  (164,10), (932,11), (1444,12), (3364,12), (2116,13), (2808,13), (3572,13), (3812,13),
  (4388,13), (4516,13), (6988,13), (1220,14), (1764,14), (2340,14), (3142,14), (4468,14),
  (4900,14), (5620,14), (6092,14), (6564,14), (6832,14), (7940,14), (8260,14), (8824,14),
  (8952,14), (11108,14), (12812,14), (13132,14), (14606,14), (16060,14), (372,15), (524,15),
  (844,15), (1510,15), (1524,15), (2468,15), (2736,15), (3108,15), (3140,15), (3772,15),
  (5860,15), (6436,15), (6644,15), (7676,15), (10232,15), (10328,15), (12036,15), (12356,15),
  (12761,15), (12920,15), (13048,15), (15430,15), (16398,15), (17188,15), (17612,15), (18380,15),
  (18702,15), (19944,15), (22601,15), (22628,15), (23396,15), (24396,15), (25258,15), (25844,15),
  (29124,15), (29412,15), (29892,15), (30008,15), (32468,15), (28,16), (92,16), (676,16),
  (3060,16), (3844,16), (4164,16), (4324,16), (4836,16), (5432,16), (6862,16), (8206,16),
  (8564,16), (9428,16), (9702,16), (9716,16), (10216,16), (10510,16), (10820,16), (10928,16),
  (11332,16), (11752,16), (13156,16), (13991,16), (14409,16), (15548,16), (15868,16), (16116,16),
  (16345,16), (17066,16), (17652,16), (18168,16), (18388,16), (18424,16), (19652,16), (19772,16),
  (20056,16), (20750,16), (20780,16), (20953,16), (22814,16), (23812,16), (25100,16), (25420,16),
  (25956,16), (26552,16), (27684,16), (28036,16), (28604,16), (29016,16), (30820,16), (31220,16),
  (31588,16), (32076,16), (32452,16), (32588,16), (34065,16), (36868,16), (37316,16), (37496,16),
  (37624,16), (37958,16), (38084,16), (39716,16), (39736,16), (40660,16), (40908,16), (43428,16),
  (45068,16), (49292,16), (51288,16), (52105,16), (53708,16), (55668,16), (56390,16), (57464,16),
  (58032,16), (58124,16), (58148,16), (58572,16), (59150,16), (59340,16), (61116,16), (61688,16),
  (63204,16), (63780,16), (324,17), (1784,17), (2004,17), (2040,17), (3532,17), (3916,17),
  (4172,17), (4366,17), (4556,17), (5492,17), (5878,17), (6516,17), (7428,17), (7856,17),
  (8644,17), (8880,17), (10556,17), (11964,17), (12632,17), (14052,17), (15692,17), (16204,17),
  (16872,17), (18820,17), (19064,17), (20228,17), (20388,17), (20932,17), (21580,17)
]

def zeroGateMeets1 : List (ℕ × ℕ) := [
  (21700,17), (22772,17), (23246,17), (24788,17), (25812,17), (26600,17), (28136,17), (28684,17),
  (29900,17), (30793,17), (31604,17), (32500,17), (32612,17), (33254,17), (33450,17), (33968,17),
  (34036,17), (35416,17), (36036,17), (36313,17), (36440,17), (40006,17), (40076,17), (40492,17),
  (40712,17), (41316,17), (41484,17), (41700,17), (41764,17), (41956,17), (42104,17), (42188,17),
  (42340,17), (42684,17), (42956,17), (45304,17), (46756,17), (47382,17), (48756,17), (49244,17),
  (49828,17), (50948,17), (51120,17), (52212,17), (52732,17), (53262,17), (53318,17), (53476,17),
  (53988,17), (54204,17), (54342,17), (55096,17), (56100,17), (56120,17), (57292,17), (59364,17),
  (60996,17), (62316,17), (62468,17), (62572,17), (62809,17), (62908,17), (65020,17), (65497,17),
  (65724,17), (67684,17), (68489,17), (68924,17), (69932,17), (70105,17), (71172,17), (72204,17),
  (72740,17), (73988,17), (76276,17), (77188,17), (77524,17), (77690,17), (77756,17), (79118,17),
  (79430,17), (79972,17), (80164,17), (80347,17), (80740,17), (81464,17), (82216,17), (82252,17),
  (83217,17), (83724,17), (86020,17), (86084,17), (86320,17), (86760,17), (87988,17), (88152,17),
  (89812,17), (90126,17), (90585,17), (91854,17), (92428,17), (92430,17), (92580,17), (94713,17),
  (95076,17), (95096,17), (95244,17), (96582,17), (98340,17), (98444,17), (98726,17), (100440,17),
  (104644,17), (104734,17), (105230,17), (106616,17), (107276,17), (107340,17), (107448,17), (107832,17),
  (108016,17), (108302,17), (108472,17), (109604,17), (109774,17), (113140,17), (113348,17), (113732,17),
  (113988,17), (114372,17), (114558,17), (114716,17), (118008,17), (118406,17), (118662,17), (119416,17),
  (119544,17), (120036,17), (120120,17), (120824,17), (121948,17), (122344,17), (123252,17), (123720,17),
  (124390,17), (124404,17), (124708,17), (125001,17), (125508,17), (125607,17), (125616,17), (125900,17),
  (126020,17), (127658,17), (128244,17), (128679,17), (130236,17), (120,18), (140,18), (486,18),
  (780,18), (2648,18), (3248,18), (3268,18), (3672,18), (5508,18), (7463,18), (8312,18),
  (8428,18), (8548,18), (8972,18), (9572,18), (10980,18), (12777,18), (14412,18), (16295,18),
  (16412,18), (16551,18), (16966,18), (18884,18), (21096,18), (21340,18), (21608,18)
]

def zeroGateMeets2 : List (ℕ × ℕ) := [
  (22328,18), (22598,18), (23352,18), (23644,18), (23856,18), (24504,18), (24524,18), (24537,18),
  (24649,18), (24948,18), (26086,18), (26360,18), (26404,18), (26410,18), (26697,18), (26764,18),
  (26922,18), (27900,18), (28228,18), (28972,18), (29012,18), (29548,18), (29804,18), (30184,18),
  (30392,18), (30404,18), (32004,18), (32956,18), (34552,18), (34772,18), (34808,18), (35792,18),
  (36084,18), (36292,18), (37134,18), (37732,18), (39640,18), (40140,18), (40196,18), (41020,18),
  (42352,18), (42364,18), (43036,18), (43324,18), (44756,18), (45400,18), (46662,18), (47396,18),
  (47592,18), (49484,18), (49640,18), (50744,18), (51108,18), (51660,18), (52196,18), (52344,18),
  (53156,18), (53260,18), (53492,18), (53552,18), (53992,18), (55384,18), (55540,18), (57156,18),
  (57358,18), (57548,18), (58916,18), (59662,18), (61396,18), (61452,18), (62308,18), (62972,18),
  (67028,18), (67342,18), (71096,18), (72024,18), (72774,18), (72916,18), (73393,18), (74532,18),
  (75064,18), (75248,18), (75452,18), (76249,18), (76873,18), (77006,18), (77656,18), (77924,18),
  (78412,18), (78804,18), (79476,18), (80172,18), (80244,18), (80372,18), (80380,18), (80964,18),
  (81220,18), (81524,18), (82012,18), (83544,18), (83982,18), (84228,18), (86030,18), (86648,18),
  (86684,18), (86972,18), (87268,18), (87526,18), (87719,18), (87942,18), (89432,18), (89444,18),
  (95332,18), (98265,18), (99804,18), (100328,18), (101692,18), (101721,18), (101722,18), (102220,18),
  (102332,18), (102476,18), (102576,18), (102700,18), (102873,18), (103224,18), (103796,18), (103940,18),
  (104820,18), (105336,18), (105484,18), (106228,18), (106948,18), (108208,18), (108636,18), (109044,18),
  (110468,18), (110524,18), (111067,18), (111177,18), (111652,18), (113115,18), (114984,18), (115465,18),
  (116196,18), (118532,18), (118542,18), (122574,18), (122580,18), (124622,18), (124904,18), (125196,18),
  (126440,18), (127302,18), (127412,18), (127481,18), (127974,18), (128070,18), (128204,18), (128316,18),
  (128473,18), (129060,18), (129350,18), (129828,18), (130804,18), (131064,18), (131108,18), (131724,18),
  (131754,18), (131956,18), (132272,18), (132340,18), (132932,18), (133208,18), (134617,18), (135108,18),
  (136206,18), (137412,18), (137561,18), (137998,18), (138919,18), (139016,18), (139788,18)
]

def zeroGateMeets3 : List (ℕ × ℕ) := [
  (139940,18), (140004,18), (140260,18), (140408,18), (141070,18), (142324,18), (147129,18), (148472,18),
  (150084,18), (150316,18), (150776,18), (151036,18), (151622,18), (152646,18), (152888,18), (153982,18),
  (154188,18), (154404,18), (154812,18), (154825,18), (155112,18), (155337,18), (156364,18), (156583,18),
  (157172,18), (158276,18), (158375,18), (158378,18), (158384,18), (158392,18), (158668,18), (158788,18),
  (160426,18), (161012,18), (161447,18), (162116,18), (162924,18), (163004,18), (164164,18), (165156,18),
  (165988,18), (166793,18), (170510,18), (171340,18), (172292,18), (173329,18), (177422,18), (178462,18),
  (179196,18), (179532,18), (179768,18), (179782,18), (180044,18), (180356,18), (182200,18), (182660,18),
  (182904,18), (183276,18), (183372,18), (184388,18), (184772,18), (185420,18), (185540,18), (186292,18),
  (186672,18), (187356,18), (188100,18), (188889,18), (191913,18), (191972,18), (193400,18), (193524,18),
  (193548,18), (194148,18), (196452,18), (197030,18), (197630,18), (198142,18), (199400,18), (201612,18),
  (201808,18), (202284,18), (202308,18), (203038,18), (203916,18), (204332,18), (205644,18), (205752,18),
  (206028,18), (206776,18), (206796,18), (207036,18), (207908,18), (208292,18), (209124,18), (209144,18),
  (209174,18), (209356,18), (210596,18), (210602,18), (210860,18), (211222,18), (211652,18), (212326,18),
  (212676,18), (212862,18), (212912,18), (213596,18), (213668,18), (213680,18), (214084,18), (214788,18),
  (214960,18), (215109,18), (216052,18), (216710,18), (216966,18), (217316,18), (217828,18), (217848,18),
  (218836,18), (219128,18), (220656,18), (221156,18), (222024,18), (223204,18), (223564,18), (225550,18),
  (226308,18), (226649,18), (226748,18), (228046,18), (228860,18), (229464,18), (230612,18), (231284,18),
  (232908,18), (232934,18), (233276,18), (233520,18), (233932,18), (235254,18), (235340,18), (235451,18),
  (235768,18), (236044,18), (236580,18), (236916,18), (237232,18), (238256,18), (239482,18), (240836,18),
  (241028,18), (241240,18), (241340,18), (241530,18), (241668,18), (243428,18), (243812,18), (244580,18),
  (244906,18), (245112,18), (245126,18), (246260,18), (246665,18), (247057,18), (247140,18), (247288,18),
  (247564,18), (248974,18), (249144,18), (249860,18), (252622,18), (254164,18), (255188,18), (255300,18),
  (256420,18), (260169,18), (260920,18), (260980,18), (261348,18), (262092,18)
]

private theorem checked_zg_0 : zeroGateMeets0.all ZeroGateValid = true := by decide +kernel
private theorem checked_zg_1 : zeroGateMeets1.all ZeroGateValid = true := by decide +kernel
private theorem checked_zg_2 : zeroGateMeets2.all ZeroGateValid = true := by decide +kernel
private theorem checked_zg_3 : zeroGateMeets3.all ZeroGateValid = true := by decide +kernel

def allZeroGateMeets : List (ℕ × ℕ) :=
  zeroGateMeets0 ++ zeroGateMeets1 ++ zeroGateMeets2 ++ zeroGateMeets3

theorem allZeroGateMeets_valid {p : ℕ × ℕ} (mem : p ∈ allZeroGateMeets) :
    ZeroGateValid p = true := by
  simp only [allZeroGateMeets, List.mem_append] at mem
  rcases mem with ((h | h) | h) | h
  · exact List.all_eq_true.mp checked_zg_0 p h
  · exact List.all_eq_true.mp checked_zg_1 p h
  · exact List.all_eq_true.mp checked_zg_2 p h
  · exact List.all_eq_true.mp checked_zg_3 p h

theorem zeroGateMeet_of_mem {seed depth : ℕ} (mem : (seed, depth) ∈ allZeroGateMeets) (u : ℕ) :
    Meets (244 + 576 * (seed + 2 ^ depth * u)) (9 * (244 + 576 * (seed + 2 ^ depth * u)) - 1) :=
  zeroGate_meets (allZeroGateMeets_valid mem) u

theorem zeroGateMeet_uniform (W : ℕ → ℕ) {seed depth : ℕ}
    (mem : (seed, depth) ∈ allZeroGateMeets) (u : ℕ) :
    Uniform W (244 + 576 * (seed + 2 ^ depth * u)) :=
  uniform_of_meets (zeroGateMeet_of_mem mem u)

#print axioms balanced_anchor_meets
#print axioms balanced_anchor_uniform
#print axioms zeroGateMeet_of_mem
#print axioms zeroGateMeet_uniform

end CollatzConjecture.SingleHeightZeroGateMeetings
