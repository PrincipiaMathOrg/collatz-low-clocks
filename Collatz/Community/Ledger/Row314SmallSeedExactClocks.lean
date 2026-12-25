import Collatz.Community.Ledger.Row314SeedBinaryNormalForm

set_option exponentiation.threshold 10000
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace CollatzConjecture.Row314SmallSeedExactClocks

open Function
open Row314CommonRank (parent)
open Row314PositiveSeedNeighborhoods (Family OnCycle Ready)
open Row314BatchSeedCriterion (Covered)
open Row314ResidualBuyerRank (Source)

private theorem cycle_step {n : ℕ} (mem : OnCycle n) : OnCycle (shortcutStep n) := by
  rcases mem with rfl|rfl
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

private theorem ready_step {a j : ℕ} (good : Ready a j) : Ready a (j+1) := by
  unfold Ready at good ⊢
  rw [iterate_succ_apply',iterate_succ_apply']
  exact ⟨cycle_step good.1,cycle_step good.2⟩

theorem ready_mono {a j k : ℕ} (later : j≤k) (good : Ready a j) : Ready a k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le later
  clear later
  induction d with
  | zero => exact good
  | succ d ih => exact ready_step ih

private def Valid (r : ℕ × ℕ) : Prop :=
  Family r.1 ∧ 3≤r.2 ∧ parent r.1≤288*2^r.2 ∧ Ready r.1 r.2 ∧ ¬Ready r.1 (r.2-1)

private instance (a : ℕ) : Decidable (Family a) := by unfold Family; infer_instance

private instance (r : ℕ × ℕ) : Decidable (Valid r) := by
  unfold Valid Family
  infer_instance

private def seeds0 : List (ℕ × ℕ) := [
  (0,88),(2,118),(4,122),(6,45),(7,42),(8,66),(10,47),(12,68),
  (14,100),(15,89),(16,143),(18,121),(20,53),(22,50),(23,96),(24,69),
  (26,85),(28,139),(30,90),(31,44),(32,106),(34,87),(36,87),(38,92),
  (39,130),(40,111),(42,92),(44,73),(46,78),(47,116),(48,124),(50,67),
  (52,178),(54,86),(55,94),(56,159),(58,83),(60,72),(62,110),(63,118),
  (64,164),(66,53),(68,96),(70,115),(71,115),(72,115),(74,123),(76,104),
  (78,131),(79,85),(80,88),(82,66),(84,120),(86,63),(87,101),(88,128),
  (90,109),(92,79),(94,155),(95,44),(96,144),(98,98),(100,106),(102,68)]

private def seeds1 : List (ℕ × ℕ) := [
  (103,49),(104,133),(106,141),(108,76),(110,84),(111,65),(112,122),(114,168),
  (116,149),(118,103),(119,119),(120,111),(122,54),(124,138),(126,54),(127,100),
  (128,146),(130,73),(132,127),(134,108),(135,127),(136,97),(138,108),(140,97),
  (142,162),(143,116),(144,73),(146,70),(148,124),(150,124),(151,124),(152,124),
  (154,105),(156,59),(158,113),(159,132),(160,121),(162,75),(164,86),(166,205),
  (167,216),(168,102),(170,102),(172,91),(174,129),(175,129),(176,156),(178,37),
  (180,148),(182,72),(183,156),(184,99),(186,91),(188,118),(190,53),(191,80),
  (192,145),(194,61),(196,107),(198,164),(199,69),(200,118),(202,69),(204,126)]

private def seeds2 : List (ℕ × ℕ) := [
  (206,118),(207,50),(208,77),(210,107),(212,58),(214,180),(215,115),(216,134),
  (218,58),(220,107),(222,66),(223,123),(224,69),(226,104),(228,104),(230,69),
  (231,131),(232,150),(234,150),(236,131),(238,112),(239,58),(240,112),(242,112),
  (244,101),(246,82),(247,50),(248,66),(250,63),(252,139),(254,101),(255,82),
  (256,93),(258,101),(260,109),(262,90),(263,147),(264,128),(266,120),(268,147),
  (270,85),(271,71),(272,101),(274,109),(276,79),(278,117),(279,147),(280,109),
  (282,117),(284,117),(286,125),(287,98),(288,109),(290,98),(292,117),(294,87),
  (295,117),(296,71),(298,68),(300,125),(302,87),(303,125),(304,144),(306,125)]

private def seeds3 : List (ℕ × ℕ) := [
  (308,236),(310,95),(311,114),(312,171),(314,133),(316,133),(318,133),(319,95),
  (320,87),(322,133),(324,160),(326,71),(327,179),(328,141),(330,141),(332,65),
  (334,103),(335,33),(336,68),(338,98),(340,95),(342,103),(343,79),(344,111),
  (346,103),(348,76),(350,149),(351,65),(352,130),(354,73),(356,111),(358,149),
  (359,92),(360,168),(362,184),(364,100),(366,84),(367,111),(368,81),(370,49),
  (372,103),(374,138),(375,138),(376,119),(378,100),(380,138),(382,108),(383,100),
  (384,81),(386,100),(388,108),(390,127),(391,73),(392,81),(394,127),(396,127),
  (398,89),(399,127),(400,108),(402,146),(404,173),(406,127),(407,100),(408,127)]

private def seeds4 : List (ℕ × ℕ) := [
  (410,70),(412,54),(414,100),(415,51),(416,130),(418,78),(420,173),(422,108),
  (423,116),(424,124),(426,135),(428,108),(430,200),(431,89),(432,78),(434,89),
  (436,89),(438,116),(439,86),(440,86),(442,143),(444,143),(446,67),(447,135),
  (448,124),(450,124),(452,70),(454,86),(455,189),(456,86),(458,78),(460,124),
  (462,132),(463,105),(464,94),(466,75),(468,75),(470,132),(471,67),(472,132),
  (474,86),(476,113),(478,113),(479,121),(480,56),(482,178),(484,86),(486,132),
  (487,75),(488,159),(490,113),(492,113),(494,113),(495,83),(496,83),(498,94),
  (500,113),(502,83),(503,132),(504,102),(506,121),(508,121),(510,102),(511,83)]

private def seeds5 : List (ℕ × ℕ) := [
  (512,140),(514,167),(516,129),(518,129),(519,102),(520,75),(522,75),(524,129),
  (526,148),(527,121),(528,110),(530,40),(532,102),(534,129),(535,72),(536,121),
  (538,102),(540,156),(542,110),(543,56),(544,129),(546,99),(548,137),(550,110),
  (551,175),(552,137),(554,110),(556,137),(558,137),(559,137),(560,137),(562,137),
  (564,113),(566,61),(567,99),(568,80),(570,137),(572,80),(574,107),(575,99),
  (576,137),(578,118),(580,145),(582,61),(583,118),(584,91),(586,72),(588,88),
  (590,145),(591,69),(592,183),(594,126),(596,107),(598,107),(599,164),(600,172),
  (602,88),(604,145),(606,191),(607,69),(608,153),(610,83),(612,153),(614,69)]

private def seeds6 : List (ℕ × ℕ) := [
  (615,69),(616,153),(618,64),(620,96),(622,153),(623,134),(624,88),(626,134),
  (628,145),(630,115),(631,134),(632,115),(634,58),(636,153),(638,96),(639,88),
  (640,153),(642,115),(644,77),(646,77),(647,96),(648,77),(650,134),(652,161),
  (654,115),(655,115),(656,161),(658,53),(660,207),(662,161),(663,123),(664,115),
  (666,123),(668,50),(670,134),(671,123),(672,142),(674,169),(676,207),(678,104),
  (679,207),(680,142),(682,112),(684,150),(686,96),(687,66),(688,112),(690,112),
  (692,85),(694,131),(695,61),(696,112),(698,104),(700,112),(702,131),(703,47),
  (704,104),(706,112),(708,112),(710,196),(711,112),(712,150),(714,112),(716,112)]

private def seeds7 : List (ℕ × ℕ) := [
  (718,120),(719,47),(720,158),(722,131),(724,55),(726,139),(727,93),(728,112),
  (730,55),(732,104),(734,69),(735,93),(736,158),(738,55),(740,139),(742,120),
  (743,139),(744,158),(746,185),(748,177),(750,158),(751,47),(752,115),(754,120),
  (756,101),(758,112),(759,74),(760,139),(762,82),(764,128),(766,120),(767,82),
  (768,185),(770,139),(772,66),(774,101),(775,120),(776,109),(778,158),(780,74),
  (782,93),(783,193),(784,74),(786,101),(788,147),(790,166),(791,55),(792,109),
  (794,136),(796,155),(798,185),(799,128),(800,128),(802,155),(804,136),(806,120),
  (807,109),(808,117),(810,155),(812,128),(814,109),(815,174),(816,128),(818,128)]

private def seeds8 : List (ℕ × ℕ) := [
  (820,128),(822,128),(823,109),(824,193),(826,155),(828,109),(830,117),(831,79),
  (832,136),(834,109),(836,117),(838,63),(839,136),(840,79),(842,136),(844,117),
  (846,117),(847,117),(848,155),(850,144),(852,117),(854,90),(855,136),(856,109),
  (858,163),(860,136),(862,82),(863,144),(864,144),(866,79),(868,74),(870,136),
  (871,60),(872,155),(874,117),(876,144),(878,155),(879,117),(880,109),(882,98),
  (884,144),(886,144),(887,125),(888,144),(890,125),(892,90),(894,125),(895,133),
  (896,87),(898,60),(900,163),(902,117),(903,87),(904,117),(906,87),(908,106),
  (910,171),(911,152),(912,171),(914,106),(916,114),(918,114),(919,125),(920,68)]

private def seeds9 : List (ℕ × ℕ) := [
  (922,171),(924,87),(926,79),(927,49),(928,152),(930,49),(932,95),(934,114),
  (935,68),(936,171),(938,125),(940,133),(942,114),(943,76),(944,171),(946,106),
  (948,133),(950,114),(951,68),(952,95),(954,141),(956,114),(958,133),(959,49),
  (960,114),(962,114),(964,49),(966,179),(967,122),(968,133),(970,87),(972,76),
  (974,87),(975,95),(976,160),(978,87),(980,95),(982,57),(983,57),(984,225),
  (986,141),(988,103),(990,106),(991,141),(992,84),(994,141),(996,179),(998,95),
  (999,141),(1000,114),(1002,206),(1004,149),(1006,87),(1007,141),(1008,130),(1010,84),
  (1012,122),(1014,95),(1015,114),(1016,84),(1018,141),(1020,141),(1022,95),(1023,187)]

private theorem checked0 : seeds0.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked1 : seeds1.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked2 : seeds2.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked3 : seeds3.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked4 : seeds4.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked5 : seeds5.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked6 : seeds6.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked7 : seeds7.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked8 : seeds8.all (fun r => decide (Valid r))=true := by decide +kernel

private theorem checked9 : seeds9.all (fun r => decide (Valid r))=true := by decide +kernel

def clocks : List (ℕ × ℕ) := seeds0 ++ seeds1 ++ seeds2 ++ seeds3 ++ seeds4 ++ seeds5 ++ seeds6 ++ seeds7 ++ seeds8 ++ seeds9

private theorem all_checked : clocks.all (fun r => decide (Valid r))=true := by
  simp only [clocks,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,Bool.and_true]

private theorem actual {r : ℕ × ℕ} (mem : r∈clocks) : Valid r :=
  of_decide_eq_true (List.all_eq_true.mp all_checked r mem)

theorem first_ready {r : ℕ × ℕ} (mem : r∈clocks) (j : ℕ) :
    Ready r.1 j ↔ r.2≤j := by
  obtain ⟨_,_,_,top,prior⟩ := actual mem
  constructor
  · intro ready
    by_contra h
    have sooner : j≤r.2-1 := by omega
    exact prior (ready_mono sooner ready)
  · intro later
    exact ready_mono later top

theorem covered_from_listed_seed {r : ℕ × ℕ} (mem : r∈clocks) (w : ℕ) :
    Covered (r.1+2^(r.2+5480)*w) := by
  obtain ⟨family,big,size,ready,_⟩ := actual mem
  exact ⟨r.1,r.2,w,family,big,size,ready,rfl⟩

/-- All later fitting clocks of this centre yield subprogressions of its
first Ready cylinder. -/
theorem exact_seed_cylinder {r : ℕ × ℕ} (mem : r∈clocks) (h : ℕ) :
    (∃ j w, 3≤j ∧ parent r.1≤288*2^j ∧ Ready r.1 j ∧ h=r.1+2^(j+5480)*w) ↔
      ∃ w, h=r.1+2^(r.2+5480)*w := by
  constructor
  · rintro ⟨j,w,_,_,ready,eq⟩
    have later := (first_ready mem j).mp ready
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le later
    refine ⟨2^d*w,?_⟩
    rw [eq,show r.2+d+5480=r.2+5480+d by omega,pow_add,Nat.mul_assoc]
  · rintro ⟨w,eq⟩
    obtain ⟨_,big,size,ready,_⟩ := actual mem
    exact ⟨r.2,w,big,size,ready,eq⟩

theorem no_source_on_listed_seed {r : ℕ × ℕ} (mem : r∈clocks) (w : ℕ) :
    ¬Source (r.1+2^(r.2+5480)*w) :=
  fun source => source.seed (covered_from_listed_seed mem w)

theorem listed_seed_indices :
    clocks.map Prod.fst = (List.range 1024).filter (fun a => decide (Family a)) := by
  decide +kernel

theorem every_small_seed_listed {a : ℕ} (small : a<1024) (family : Family a) :
    ∃ j, (a,j)∈clocks := by
  have mem : a∈(List.range 1024).filter (fun a => decide (Family a)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr small,decide_eq_true family⟩
  rw [←listed_seed_indices] at mem
  obtain ⟨⟨b,j⟩,listed,eq⟩ := List.mem_map.mp mem
  change b=a at eq
  exact ⟨j,eq ▸ listed⟩

theorem seed_308_needs_236 (j : ℕ) : Ready 308 j ↔ 236≤j :=
  first_ready (r:=(308,236)) (by decide +kernel) j

theorem small_seed_uniform_clock_sharp :
    ¬∃ a j w : ℕ, a<1024 ∧ Family a ∧ 3≤j ∧ parent a≤288*2^j ∧ Ready a j ∧
      308+2^5715=a+2^(j+5480)*w := by
  rintro ⟨a,j,w,small,_,_,_,ready,eq⟩
  have div : (1024:ℕ)∣2^(j+5480)*w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow (2:ℕ) (show 10≤j+5480 by omega)) w
  have residue := congrArg (fun v : ℕ => v%1024) eq
  rw [show (308+2^5715)%1024=308 by decide +kernel,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt small] at residue
  subst a
  have later := (seed_308_needs_236 j).mp ready
  have width : (2:ℕ)^5715<2^(j+5480) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have terms : (2:ℕ)^5715=2^(j+5480)*w := Nat.add_left_cancel eq
  have wp : 0<w := Nat.pos_of_ne_zero fun h => by rw [h,Nat.mul_zero] at terms; exact (Nat.two_pow_pos 5715).ne' terms
  have product : 2^(j+5480)≤2^(j+5480)*w := Nat.le_mul_of_pos_right _ wp
  rw [←terms] at product
  exact (Nat.not_lt_of_ge product) width

#print axioms first_ready
#print axioms exact_seed_cylinder
#print axioms no_source_on_listed_seed
#print axioms seed_308_needs_236
#print axioms every_small_seed_listed
#print axioms small_seed_uniform_clock_sharp
end CollatzConjecture.Row314SmallSeedExactClocks
