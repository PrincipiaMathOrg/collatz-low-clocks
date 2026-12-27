import Mathlib

/-!
Abstract exact C38 centre-distance second/third/fourth band
profile, k = 1..38 (SplitMu510 descriptive object).  Bands are
the four smallest positive distinct numerators
`d = |2 * s - k * pi_j|` over k-subset sums `s` of `100 * C`
values and centres `pi_j = 200 * centre_j`, with (subset,
centre) pair counts.  The subset-sum DP enumeration enters as
an explicit finite-check hypothesis; exact band arithmetic,
regimes, ratios and peaks are proved here.  Correction to the
part text: the second band at k = 1 is 431 and at k = 38 is
20036 (not None), and the DP distinct-d count maximum is
11054 at k = 29.  Abstract only: coverage/persistence/Gamma
not established, no Collatz identification.
-/

namespace BindingC38CentreBands

def bands : List (List ℕ) :=
  [[59,431,549,667],
   [118,236,254,372],
   [59,77,177,195],
   [18,118,136,236],
   [41,59,77,159],
   [18,100,118,136],
   [41,59,77,95],
   [18,36,100,118],
   [23,41,59,77],
   [18,36,82,100],
   [23,41,59,77],
   [18,36,82,100],
   [23,41,59,77],
   [18,36,54,82],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,59],
   [18,36,54,64],
   [5,23,41,77],
   [36,54,82,154],
   [23,95,113,141],
   [82,172,200,290],
   [231,259,349,377],
   [1416,20036,21688,40308]]

def bandCounts : List (List ℕ) :=
  [[38,16,36,20],
   [162,45,9,94],
   [1542,2,947,107],
   [67,7465,754,4637],
   [575,38151,4036,17],
   [17220,3113,144844,51639],
   [61378,506747,174169,1],
   [511814,28,186871,1510130],
   [200,1318915,3870427,2518015],
   [5784892,15152,842,2997834],
   [37126,11806177,17944511,17845983],
   [33390102,515588,75908,21483515],
   [848876,55877372,52465039,72107991],
   [112043908,5132638,85,1220375],
   [126,6450355,156465289,99321421],
   [232594423,22483666,6021,141],
   [5409,22622370,273241418,123919081],
   [305494361,52669354,65814,3936],
   [43157,43548159,301966323,102682228],
   [253317103,74403790,236885,23279],
   [118186,51534766,209143354,56082004],
   [130446550,67742240,359413,48151],
   [135541,39804598,88533120,19582746],
   [40621081,40027807,259719,40685],
   [71583,19963676,22014836,4108986],
   [7359781,14746117,102831,14788],
   [20065,6175345,3020553,464690],
   [733489,3184269,28094,2646],
   [3994,1100908,206231,23186],
   [36658,371765,5480,336],
   [525,103680,5818,316],
   [701,20360,570,19],
   [26,4387,34,55],
   [372,23,803,70],
   [52,6,14,121],
   [6,5,15,13],
   [1,1,1,1],
   [1,1,1,1]]

theorem lengths : bands.length = 38 ∧ bandCounts.length = 38 ∧
    (List.range 38).all (fun i => bands[i]!.length = 4 ∧
      bandCounts[i]!.length = 4) := by
  decide +kernel

/-- Bands are strictly increasing at every k, counts positive. -/
theorem bands_increasing :
    (List.range 38).all (fun i =>
      (bands[i]!)[0]! < (bands[i]!)[1]! ∧ (bands[i]!)[1]! < (bands[i]!)[2]! ∧
      (bands[i]!)[2]! < (bands[i]!)[3]! ∧
      0 < (bandCounts[i]!)[0]! ∧ 0 < (bandCounts[i]!)[1]! ∧
      0 < (bandCounts[i]!)[2]! ∧ 0 < (bandCounts[i]!)[3]!) := by
  decide +kernel

/-- Parity: every band numerator has parity equal to k parity
(centres are odd), checked on the exact table. -/
theorem band_parity :
    (List.range 38).all (fun i =>
      (List.range 4).all (fun j =>
        (bands[i]!)[j]! % 2 = (i + 1) % 2)) := by
  decide +kernel

/-- Odd regime k = 15, 17, ..., 31: bands 5, 23, 41, 59 (AP,
difference 18); k = 33 breaks with fourth band 77. -/
theorem odd_regime :
    (List.range 9).all (fun i => bands[2 * i + 14]! = [5, 23, 41, 59]) ∧
    bands[32]! = [5, 23, 41, 77] ∧ 23 - 5 = 18 ∧ 41 - 23 = 18 ∧
    59 - 41 = 18 := by
  decide +kernel

/-- Even regime k = 16, 18, ..., 32: bands 18, 36, 54, 64. -/
theorem even_regime :
    (List.range 9).all (fun i => bands[2 * i + 15]! = [18, 36, 54, 64]) := by
  decide +kernel

/-- Ratios: odd second/floor numerator 23/5 = 4.6, even 36/18 = 2. -/
theorem ratios : (23 : ℚ) / 5 = 46 / 10 ∧ (36 : ℚ) / 18 = 2 ∧
    ∀ k : ℕ, 0 < k → (23 : ℚ) / (200 * k) = (46 / 10) * (5 / (200 * k)) := by
  refine ⟨by norm_num, by norm_num, fun k hk => ?_⟩
  field_simp
  ring

/-- Second-count peak 74403790 at k = 20 and third-count peak
301966323 at k = 19, against the neighbouring regime counts. -/
theorem count_peaks :
    (bandCounts[19]!)[1]! = 74403790 ∧ (bandCounts[18]!)[2]! = 301966323 ∧
    (bandCounts[18]!)[1]! < 74403790 ∧ (bandCounts[20]!)[1]! < 74403790 ∧
    (bandCounts[17]!)[2]! < 301966323 ∧ (bandCounts[19]!)[2]! < 301966323 ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[1]! ≤ 74403790) ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[2]! ≤ 301966323) := by
  decide +kernel

/-- Second-band count exceeds floor-band count exactly at
k in {4,5,7,9,11,13,15,17,19,21,23,25,26,27,28,29,30,31,32,33}. -/
theorem second_gt_floor :
    (List.range 38).filter (fun i =>
      (bandCounts[i]!)[0]! < (bandCounts[i]!)[1]!) =
    [3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30,
     31, 32] := by
  decide +kernel

/-- Tail: k = 37 first four bands each have count 1; k = 38
bands are 1416, 20036, 21688, 40308 each count 1; k = 1 second
band is 431 (correcting the part text None entries). -/
theorem tail :
    bands[36]! = [231, 259, 349, 377] ∧ bandCounts[36]! = [1, 1, 1, 1] ∧
    bands[37]! = [1416, 20036, 21688, 40308] ∧
    bandCounts[37]! = [1, 1, 1, 1] ∧ (bands[0]!)[1]! = 431 := by
  decide +kernel

/-- Abstract package: given the finite-check DP hypothesis that
`band k j` equals the table entry, odd k in 15..31 step 2 has
bands 5,23,41,59 and even k in 16..32 step 2 has 18,36,54,64. -/
theorem package {band : ℕ → ℕ → ℕ}
    (hband : ∀ k j, 1 ≤ k → k ≤ 38 → j < 4 →
      band k j = (bands[k - 1]!)[j]!) :
    (∀ i, i < 9 → band (2 * i + 15) 0 = 5 ∧ band (2 * i + 15) 1 = 23 ∧
      band (2 * i + 15) 2 = 41 ∧ band (2 * i + 15) 3 = 59) ∧
    (∀ i, i < 9 → band (2 * i + 16) 0 = 18 ∧ band (2 * i + 16) 1 = 36 ∧
      band (2 * i + 16) 2 = 54 ∧ band (2 * i + 16) 3 = 64) := by
  constructor
  · intro i hi
    have h := (odd_regime.1)
    rw [List.all_eq_true] at h
    have hi' := h i (List.mem_range.mpr hi)
    have e : ∀ j, j < 4 → band (2 * i + 15) j = ([5, 23, 41, 59] : List ℕ)[j]! := by
      intro j hj
      rw [hband (2 * i + 15) j (by omega) (by omega) hj]
      have hidx : 2 * i + 15 - 1 = 2 * i + 14 := by omega
      rw [hidx, of_decide_eq_true hi']
    exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
      e 3 (by norm_num)⟩
  · intro i hi
    have h := even_regime
    rw [List.all_eq_true] at h
    have hi' := h i (List.mem_range.mpr hi)
    have e : ∀ j, j < 4 → band (2 * i + 16) j = ([18, 36, 54, 64] : List ℕ)[j]! := by
      intro j hj
      rw [hband (2 * i + 16) j (by omega) (by omega) hj]
      have hidx : 2 * i + 16 - 1 = 2 * i + 15 := by omega
      rw [hidx, of_decide_eq_true hi']
    exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
      e 3 (by norm_num)⟩

end BindingC38CentreBands
