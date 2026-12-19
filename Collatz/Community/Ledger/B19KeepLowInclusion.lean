import Mathlib
import Collatz.Community.Ledger.B19KeepLowShard
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314VirtualLocalRays

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep low inclusion (stage 7 draft, do not submit
until joint/small/assembly/final land)

Every JointCheap Known book is a component of the landed
B19KeepLowShard gate list (same 199 books, same order), so
ExtraCheap and FootCallerCheap.Called points are congruent
to a gate in the low shard. Low component of the Keep
superset inclusion; foot/joint/small/images and the Keep
case split are not proved here. Suspect: simp only unfolding
B19KeepLowShard.shardGates + List.mem_append with hg across
199 Known cases (explicit append-membership fallback draft
saved locally if this fails).
-/

namespace CollatzConjecture.B19KeepLowInclusion

open CollatzConjecture.Row314JointCheap

theorem known_mem_lowShard {gs : List ThreeHeightSixGateCertificates.Gate} (h : Known gs)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ gs) :
    g ∈ CollatzConjecture.B19KeepLowShard.shardGates := by
  have hflat : CollatzConjecture.B19KeepLowShard.shardGates =
      [CollatzConjecture.Row314JointCheap.book243_123,
      CollatzConjecture.Row314JointCheap.book729_13,
      CollatzConjecture.Row314JointCheap.book729_48,
      CollatzConjecture.Row314JointCheap.book729_67,
      CollatzConjecture.Row314JointCheap.book729_76,
      CollatzConjecture.Row314JointCheap.book729_87,
      CollatzConjecture.Row314JointCheap.book729_90,
      CollatzConjecture.Row314JointCheap.book729_114,
      CollatzConjecture.Row314JointCheap.book729_131,
      CollatzConjecture.Row314JointCheap.book729_170,
      CollatzConjecture.Row314JointCheap.book729_185,
      CollatzConjecture.Row314JointCheap.book729_212,
      CollatzConjecture.Row314JointCheap.book729_218,
      CollatzConjecture.Row314JointCheap.book729_220,
      CollatzConjecture.Row314JointCheap.book729_222,
      CollatzConjecture.Row314JointCheap.book729_256,
      CollatzConjecture.Row314JointCheap.book729_259,
      CollatzConjecture.Row314JointCheap.book729_357,
      CollatzConjecture.Row314JointCheap.book729_413,
      CollatzConjecture.Row314JointCheap.book729_548,
      CollatzConjecture.Row314JointCheap.book729_600,
      CollatzConjecture.Row314JointCheap.book729_653,
      CollatzConjecture.Row314JointCheap.book729_656,
      CollatzConjecture.Row314JointCheap.book729_110,
      CollatzConjecture.Row314JointCheap.book6561_3669,
      CollatzConjecture.Row314JointCheap.book19683_6061,
      CollatzConjecture.Row314JointCheap.book19683_9545,
      CollatzConjecture.Row314JointCheap.book19683_11339,
      CollatzConjecture.Row314JointCheap.book19683_19383,
      CollatzConjecture.Row314JointCheap.book59049_1907,
      CollatzConjecture.Row314JointCheap.book59049_11040,
      CollatzConjecture.Row314JointCheap.book59049_13283,
      CollatzConjecture.Row314JointCheap.book59049_17342,
      CollatzConjecture.Row314JointCheap.book59049_28383,
      CollatzConjecture.Row314JointCheap.book59049_30996,
      CollatzConjecture.Row314JointCheap.book59049_34558,
      CollatzConjecture.Row314JointCheap.book59049_35429,
      CollatzConjecture.Row314JointCheap.book59049_39862,
      CollatzConjecture.Row314JointCheap.book59049_49315,
      CollatzConjecture.Row314JointCheap.book59049_49883,
      CollatzConjecture.Row314JointCheap.book59049_50163,
      CollatzConjecture.Row314JointCheap.book177147_1320,
      CollatzConjecture.Row314JointCheap.book177147_26511,
      CollatzConjecture.Row314JointCheap.book177147_31299,
      CollatzConjecture.Row314JointCheap.book177147_31725,
      CollatzConjecture.Row314JointCheap.book177147_36158,
      CollatzConjecture.Row314JointCheap.book177147_36368,
      CollatzConjecture.Row314JointCheap.book177147_40591,
      CollatzConjecture.Row314JointCheap.book177147_45450,
      CollatzConjecture.Row314JointCheap.book177147_77120,
      CollatzConjecture.Row314JointCheap.book177147_90211,
      CollatzConjecture.Row314JointCheap.book177147_90845,
      CollatzConjecture.Row314JointCheap.book177147_90950,
      CollatzConjecture.Row314JointCheap.book177147_95065,
      CollatzConjecture.Row314JointCheap.book177147_95485,
      CollatzConjecture.Row314JointCheap.book177147_118716,
      CollatzConjecture.Row314JointCheap.book177147_125374,
      CollatzConjecture.Row314JointCheap.book177147_139886,
      CollatzConjecture.Row314JointCheap.book177147_142709,
      CollatzConjecture.Row314JointCheap.book177147_161154,
      CollatzConjecture.Row314JointCheap.book531441_12771,
      CollatzConjecture.Row314JointCheap.book531441_39815,
      CollatzConjecture.Row314JointCheap.book531441_58166,
      CollatzConjecture.Row314JointCheap.book531441_60007,
      CollatzConjecture.Row314JointCheap.book531441_70251,
      CollatzConjecture.Row314JointCheap.book531441_106812,
      CollatzConjecture.Row314JointCheap.book531441_132630,
      CollatzConjecture.Row314JointCheap.book531441_139064,
      CollatzConjecture.Row314JointCheap.book531441_152207,
      CollatzConjecture.Row314JointCheap.book531441_194351,
      CollatzConjecture.Row314JointCheap.book531441_234304,
      CollatzConjecture.Row314JointCheap.book531441_243024,
      CollatzConjecture.Row314JointCheap.book531441_247398,
      CollatzConjecture.Row314JointCheap.book531441_258515,
      CollatzConjecture.Row314JointCheap.book531441_287941,
      CollatzConjecture.Row314JointCheap.book531441_288392,
      CollatzConjecture.Row314JointCheap.book531441_301344,
      CollatzConjecture.Row314JointCheap.book531441_347801,
      CollatzConjecture.Row314JointCheap.book531441_372923,
      CollatzConjecture.Row314JointCheap.book531441_375931,
      CollatzConjecture.Row314JointCheap.book531441_422386,
      CollatzConjecture.Row314JointCheap.book531441_469824,
      CollatzConjecture.Row314JointCheap.book531441_469972,
      CollatzConjecture.Row314JointCheap.book531441_486890,
      CollatzConjecture.Row314JointCheap.book531441_508794,
      CollatzConjecture.Row314JointCheap.book1594323_58757,
      CollatzConjecture.Row314JointCheap.book1594323_69704,
      CollatzConjecture.Row314JointCheap.book1594323_125617,
      CollatzConjecture.Row314JointCheap.book1594323_136727,
      CollatzConjecture.Row314JointCheap.book1594323_180467,
      CollatzConjecture.Row314JointCheap.book1594323_190718,
      CollatzConjecture.Row314JointCheap.book1594323_216465,
      CollatzConjecture.Row314JointCheap.book1594323_229703,
      CollatzConjecture.Row314JointCheap.book1594323_240337,
      CollatzConjecture.Row314JointCheap.book1594323_251573,
      CollatzConjecture.Row314JointCheap.book1594323_253554,
      CollatzConjecture.Row314JointCheap.book1594323_306827,
      CollatzConjecture.Row314JointCheap.book1594323_314753,
      CollatzConjecture.Row314JointCheap.book1594323_405728,
      CollatzConjecture.Row314JointCheap.book1594323_541942,
      CollatzConjecture.Row314JointCheap.book1594323_617193,
      CollatzConjecture.Row314JointCheap.book1594323_629924,
      CollatzConjecture.Row314JointCheap.book1594323_937169,
      CollatzConjecture.Row314JointCheap.book1594323_1025998,
      CollatzConjecture.Row314JointCheap.book1594323_1086558,
      CollatzConjecture.Row314JointCheap.book1594323_1103357,
      CollatzConjecture.Row314JointCheap.book1594323_1161365,
      CollatzConjecture.Row314JointCheap.book1594323_1181938,
      CollatzConjecture.Row314JointCheap.book1594323_1184577,
      CollatzConjecture.Row314JointCheap.book1594323_1188499,
      CollatzConjecture.Row314JointCheap.book1594323_1229472,
      CollatzConjecture.Row314JointCheap.book1594323_1269418,
      CollatzConjecture.Row314JointCheap.book1594323_1274867,
      CollatzConjecture.Row314JointCheap.book1594323_1411052,
      CollatzConjecture.Row314JointCheap.book1594323_1471500,
      CollatzConjecture.Row314JointCheap.book1594323_1516895,
      CollatzConjecture.Row314JointCheap.book1594323_1522138,
      CollatzConjecture.Row314JointCheap.book1594323_1592632,
      CollatzConjecture.Row314JointCheap.book4782969_57311,
      CollatzConjecture.Row314JointCheap.book4782969_125118,
      CollatzConjecture.Row314JointCheap.book4782969_167965,
      CollatzConjecture.Row314JointCheap.book4782969_245322,
      CollatzConjecture.Row314JointCheap.book4782969_290717,
      CollatzConjecture.Row314JointCheap.book4782969_426902,
      CollatzConjecture.Row314JointCheap.book4782969_608482,
      CollatzConjecture.Row314JointCheap.book4782969_944609,
      CollatzConjecture.Row314JointCheap.book4782969_971487,
      CollatzConjecture.Row314JointCheap.book4782969_1062834,
      CollatzConjecture.Row314JointCheap.book4782969_1157301,
      CollatzConjecture.Row314JointCheap.book4782969_1197733,
      CollatzConjecture.Row314JointCheap.book4782969_1202696,
      CollatzConjecture.Row314JointCheap.book4782969_1204686,
      CollatzConjecture.Row314JointCheap.book4782969_1250081,
      CollatzConjecture.Row314JointCheap.book4782969_1338881,
      CollatzConjecture.Row314JointCheap.book4782969_1386266,
      CollatzConjecture.Row314JointCheap.book4782969_1520461,
      CollatzConjecture.Row314JointCheap.book4782969_1567846,
      CollatzConjecture.Row314JointCheap.book4782969_1719441,
      CollatzConjecture.Row314JointCheap.book4782969_1762288,
      CollatzConjecture.Row314JointCheap.book4782969_1839645,
      CollatzConjecture.Row314JointCheap.book4782969_1885040,
      CollatzConjecture.Row314JointCheap.book4782969_2021225,
      CollatzConjecture.Row314JointCheap.book4782969_2202805,
      CollatzConjecture.Row314JointCheap.book4782969_2270373,
      CollatzConjecture.Row314JointCheap.book4782969_2425103,
      CollatzConjecture.Row314JointCheap.book4782969_2447239,
      CollatzConjecture.Row314JointCheap.book4782969_2536109,
      CollatzConjecture.Row314JointCheap.book4782969_2766275,
      CollatzConjecture.Row314JointCheap.book4782969_3023717,
      CollatzConjecture.Row314JointCheap.book4782969_3050817,
      CollatzConjecture.Row314JointCheap.book4782969_3116427,
      CollatzConjecture.Row314JointCheap.book4782969_3160862,
      CollatzConjecture.Row314JointCheap.book4782969_3305967,
      CollatzConjecture.Row314JointCheap.book4782969_3532383,
      CollatzConjecture.Row314JointCheap.book4782969_3553441,
      CollatzConjecture.Row314JointCheap.book4782969_3577778,
      CollatzConjecture.Row314JointCheap.book4782969_3586246,
      CollatzConjecture.Row314JointCheap.book4782969_3612644,
      CollatzConjecture.Row314JointCheap.book4782969_3681016,
      CollatzConjecture.Row314JointCheap.book4782969_3713963,
      CollatzConjecture.Row314JointCheap.book4782969_3895543,
      CollatzConjecture.Row314JointCheap.book4782969_4251480,
      CollatzConjecture.Row314JointCheap.book4782969_4360598,
      CollatzConjecture.Row314JointCheap.book4782969_4698510,
      CollatzConjecture.Row314JointCheap.book14348907_1677078,
      CollatzConjecture.Row314JointCheap.book14348907_1866921,
      CollatzConjecture.Row314JointCheap.book14348907_3082198,
      CollatzConjecture.Row314JointCheap.book14348907_3236409,
      CollatzConjecture.Row314JointCheap.book14348907_4625800,
      CollatzConjecture.Row314JointCheap.book14348907_5076476,
      CollatzConjecture.Row314JointCheap.book14348907_6614446,
      CollatzConjecture.Row314JointCheap.book14348907_6823207,
      CollatzConjecture.Row314JointCheap.book14348907_7744462,
      CollatzConjecture.Row314JointCheap.book14348907_8382538,
      CollatzConjecture.Row314JointCheap.book14348907_9978504,
      CollatzConjecture.Row314JointCheap.book14348907_10652795,
      CollatzConjecture.Row314JointCheap.book14348907_11288411,
      CollatzConjecture.Row314JointCheap.book14348907_11424596,
      CollatzConjecture.Row314JointCheap.book14348907_11865029,
      CollatzConjecture.Row314JointCheap.book14348907_12418919,
      CollatzConjecture.Row314JointCheap.book14348907_12748091,
      CollatzConjecture.Row314JointCheap.book14348907_12847742,
      CollatzConjecture.Row314JointCheap.book14348907_12983927,
      CollatzConjecture.Row314JointCheap.book14348907_13030595,
      CollatzConjecture.Row314JointCheap.book43046721_664615,
      CollatzConjecture.Row314JointCheap.book43046721_3274398,
      CollatzConjecture.Row314JointCheap.book43046721_3355236,
      CollatzConjecture.Row314JointCheap.book43046721_5129819,
      CollatzConjecture.Row314JointCheap.book43046721_5915555,
      CollatzConjecture.Row314JointCheap.book43046721_6657523,
      CollatzConjecture.Row314JointCheap.book43046721_7982116,
      CollatzConjecture.Row314JointCheap.book43046721_13102754,
      CollatzConjecture.Row314JointCheap.book43046721_16346087,
      CollatzConjecture.Row314JointCheap.book43046721_22850272,
      CollatzConjecture.Row314JointCheap.book43046721_24216300,
      CollatzConjecture.Row314JointCheap.book43046721_27315476,
      CollatzConjecture.Row314JointCheap.book43046721_28390857,
      CollatzConjecture.Row314JointCheap.book43046721_31040043,
      CollatzConjecture.Row314JointCheap.book43046721_33963818].flatten := rfl
  rw [hflat]
  exact List.mem_flatten.mpr ⟨gs, by cases h <;> repeat' first
      | apply List.mem_cons_self
      | apply List.mem_cons_of_mem, hg⟩

theorem extraCheap_mem_lowShard {b : ℕ} (h : ExtraCheap b) :
    ∃ g ∈ CollatzConjecture.B19KeepLowShard.shardGates,
      b % g.form.slope = g.form.constant % g.form.slope := by
  obtain ⟨gs, hknown, g, hg, hcong⟩ := h
  exact ⟨g, known_mem_lowShard hknown hg, hcong⟩

theorem called_mem_lowShard {b : ℕ}
    (h : CollatzConjecture.Row314FootCallerCheap.Called b) :
    ∃ g ∈ CollatzConjecture.B19KeepLowShard.shardGates,
      b % g.form.slope = g.form.constant % g.form.slope :=
  extraCheap_mem_lowShard
    (CollatzConjecture.Row314FootCallerCheap.called_in_original h)

theorem directSupport_mem_lowShard {b : ℕ}
    (h : CollatzConjecture.Row314DirectSupport.Donors b) :
    ∃ g ∈ CollatzConjecture.B19KeepLowShard.shardGates,
      b % g.form.slope = g.form.constant % g.form.slope :=
  extraCheap_mem_lowShard
    (CollatzConjecture.Row314DirectSupport.subset_cheap h)

theorem virtualLocalRays_mem_lowShard {b : ℕ}
    (h : CollatzConjecture.Row314VirtualLocalRays.Donors b) :
    ∃ g ∈ CollatzConjecture.B19KeepLowShard.shardGates,
      b % g.form.slope = g.form.constant % g.form.slope :=
  extraCheap_mem_lowShard
    (CollatzConjecture.Row314VirtualLocalRays.donors_are_extraCheap h)

end CollatzConjecture.B19KeepLowInclusion
