import Mathlib

/-!
Abstract exact C38 centre-distance bands25-28 profile,
k = 1..38 (SplitMu510 descriptive object).  Bands are the
25th--28th smallest positive distinct numerators
`d = |2 * s - k * pi_j|` over k-subset sums `s` of `100 * C`
values and centres `pi_j = 200 * centre_j`, with (subset,
centre) pair counts; `cum28` is the pair count in the 28
smallest positive bands.  The subset-sum DP enumeration enters
as an explicit finite-check hypothesis; exact band arithmetic,
regimes, 436 intrusion, peaks and cumulative counts are proved
here.  All values recomputed by exact DP in Python and match
the part text.  Abstract only: coverage/persistence/Gamma not
established, no Collatz identification.
-/

namespace BindingC38CentreBands2528

def bands : List (List ℕ) :=
  [[4569,4941,5059,5431],
   [2450,2568,2686,2804],
   [1647,1765,1783,1883],
   [1334,1352,1452,1470],
   [1039,1057,1139,1157],
   [862,880,962,980],
   [785,803,821,885],
   [708,726,744,762],
   [649,667,685,703],
   [608,626,644,690],
   [549,567,585,631],
   [526,572,590,608],
   [495,513,531,549],
   [490,508,526,544],
   [467,485,495,513],
   [454,472,490,508],
   [431,449,467,485],
   [426,436,454,472],
   [395,413,431,449],
   [408,426,436,454],
   [377,395,413,431],
   [390,408,426,436],
   [377,395,413,431],
   [390,408,426,436],
   [377,395,413,431],
   [390,408,426,436],
   [377,395,413,431],
   [408,426,436,454],
   [413,431,449,467],
   [436,454,472,490],
   [449,467,485,495],
   [472,490,508,526],
   [495,513,531,567],
   [808,844,880,898],
   [1211,1239,1329,1357],
   [1788,1878,1906,1996],
   [3525,3553,3643,3671],
   [0,0,0,0]]

def bandCounts : List (List ℕ) :=
  [[10,20,20,8],
   [2,64,207,257],
   [1637,1382,15,692],
   [4900,2642,1974,5744],
   [37869,469,701,38372],
   [117898,164,54675,143941],
   [458246,396389,1066,301],
   [99836,1511798,1178233,4721],
   [860538,3973142,3096416,16143],
   [8846722,7209866,44812,138],
   [17580346,14916890,104016,11386],
   [205356,215631,27628251,32444055],
   [2,1852861,65155883,50974512],
   [76084956,99354672,2599790,4],
   [3279518,8,1035,11748546],
   [36216362,235716573,116585256,219174903],
   [137903241,253214234,13088245,948],
   [655,202628,78965912,292951383],
   [132996427,251304931,115249956,298449198],
   [19265298,5697,597674,106482812],
   [1692129,135596116,151850361,63557293],
   [165184480,19417059,14865,808916],
   [1557572,88134944,58127556,22675672],
   [62601978,12920478,14536,578091],
   [883489,35286725,13994235,4993461],
   [13598091,5756241,5436,259240],
   [349891,8241530,2079126,621404],
   [1611721,699,83057,3312988],
   [178574,37064,278546,909805],
   [17239,334373,41530,3162],
   [7120,97879,73,2266],
   [983,13,533,24011],
   [158,3136,70,32],
   [717,1,3,789],
   [9,118,57,121],
   [10,6,17,13],
   [1,1,1,1],
   [0,0,0,0]]

def cum28 : List ℕ := [550,3527,19530,96653,437193,1656365,5589013,16767152,47828136,110345217,242142814,494982249,857737516,1343548425,1842936591,2709527673,3006547994,3215850979,3282789691,2690848652,2191526676,1570650608,1075780080,628584941,345528551,161633714,70259782,29188299,9854017,2869945,727002,180554,33522,8924,1684,242,28,19]

theorem lengths : bands.length = 38 ∧ bandCounts.length = 38 ∧
    cum28.length = 38 := by decide +kernel

/-- Odd regime k21,23,25,27 bands 377,395,413,431 (AP18,
mod18 = 17); k19 bands 395,413,431,449. -/
theorem odd_regime :
    bands[20]! = [377,395,413,431] ∧ bands[22]! = [377,395,413,431] ∧
    bands[24]! = [377,395,413,431] ∧ bands[26]! = [377,395,413,431] ∧
    bands[18]! = [395,413,431,449] ∧
    377 % 18 = 17 ∧ 395 % 18 = 17 ∧ 413 % 18 = 17 ∧ 431 % 18 = 17 := by
  decide +kernel

/-- Even regime: k22/24/26 bands 390,408,426,436;
k20/28 bands 408,426,436,454; k18 bands 426,436,454,472;
436 intrusion mod18 = 4. -/
theorem even_regime :
    bands[21]! = [390,408,426,436] ∧ bands[23]! = [390,408,426,436] ∧
    bands[25]! = [390,408,426,436] ∧
    bands[19]! = [408,426,436,454] ∧ bands[27]! = [408,426,436,454] ∧
    bands[17]! = [426,436,454,472] ∧ 436 % 18 = 4 := by
  decide +kernel

/-- Count peaks: band25 at k22, band26 at k17, band27 at
k21, band28 at k19. -/
theorem peaks :
    (List.range 38).all (fun i => (bandCounts[i]!)[0]! ≤ 165184480) ∧
    (bandCounts[21]!)[0]! = 165184480 ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[1]! ≤ 253214234) ∧
    (bandCounts[16]!)[1]! = 253214234 ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[2]! ≤ 151850361) ∧
    (bandCounts[20]!)[2]! = 151850361 ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[3]! ≤ 298449198) ∧
    (bandCounts[18]!)[3]! = 298449198 := by
  decide +kernel

/-- Shell mass k19 = 798000512 vs k20 = 126351481;
cum28 k15-22 profile; k37 counts 1; k13 band25 count 2;
k15 band26 count 8. -/
theorem shell_cum_tail :
    bandCounts[18]!.sum = 798000512 ∧
    bandCounts[19]!.sum = 126351481 ∧
    cum28[14]! = 1842936591 ∧ cum28[15]! = 2709527673 ∧
    cum28[16]! = 3006547994 ∧ cum28[17]! = 3215850979 ∧
    cum28[18]! = 3282789691 ∧ cum28[19]! = 2690848652 ∧
    cum28[20]! = 2191526676 ∧ cum28[21]! = 1570650608 ∧
    bandCounts[36]! = [1,1,1,1] ∧
    (bandCounts[12]!)[0]! = 2 ∧ (bandCounts[14]!)[1]! = 8 := by
  decide +kernel

/-- Abstract package: given the finite-check DP hypothesis,
the odd/even regime conclusions hold. -/
theorem package {b : ℕ → List ℕ}
    (hb : ∀ k, 1 ≤ k → k ≤ 38 → b k = bands[k - 1]!) :
    b 21 = [377,395,413,431] ∧ b 22 = [390,408,426,436] ∧
    b 18 = [426,436,454,472] := by
  refine ⟨by rw [hb 21 (by norm_num) (by norm_num)]; decide +kernel,
    by rw [hb 22 (by norm_num) (by norm_num)]; decide +kernel,
    by rw [hb 18 (by norm_num) (by norm_num)]; decide +kernel⟩

end BindingC38CentreBands2528
