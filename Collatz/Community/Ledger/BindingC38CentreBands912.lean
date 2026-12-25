import Mathlib

/-!
Abstract exact C38 centre-distance ninth--twelfth band profile,
k = 1..38 (SplitMu510 descriptive object).  Bands are the
9th--12th smallest positive distinct numerators
`d = |2 * s - k * pi_j|` over k-subset sums `s` of `100 * C`
values and centres `pi_j = 200 * centre_j`, with (subset,
centre) pair counts; `cum12` is the pair count in the twelve
smallest positive bands.  The subset-sum DP enumeration enters
as an explicit finite-check hypothesis; exact band arithmetic,
regimes, mod-18 phase shifts, peaks and cumulative counts are
proved here.  All table values were recomputed by exact DP in
Python and match the part text (odd k17-31 bands 141,159,177,195;
even k18-20 bands 154,172,182,200; k22 twelfth band 190;
counts k17/k18 as stated; peaks band9 k20, band10 k19,
band11 k15, band12 k17; k37 counts 1; k11 band11 count 2).
Abstract only: coverage/persistence/Gamma not established,
no Collatz identification.
-/

namespace BindingC38CentreBands912

def bands : List (List ℕ) :=
  [[1647,1765,2137,2255],
   [862,980,1098,1216],
   [549,667,685,785],
   [490,508,590,608],
   [413,431,449,531],
   [336,354,372,390],
   [277,295,313,331],
   [254,272,336,354],
   [213,277,295,313],
   [218,236,254,272],
   [195,213,231,259],
   [200,218,236,254],
   [177,195,213,231],
   [172,200,218,236],
   [159,177,195,213],
   [154,172,200,218],
   [141,159,177,195],
   [154,172,182,200],
   [141,159,177,195],
   [154,172,182,200],
   [141,159,177,195],
   [154,172,182,190],
   [141,159,177,195],
   [154,172,182,190],
   [141,159,177,195],
   [154,172,182,190],
   [141,159,177,195],
   [154,172,182,200],
   [141,159,177,195],
   [154,172,182,200],
   [141,159,177,195],
   [154,172,200,218],
   [177,195,213,231],
   [290,318,336,408],
   [467,495,513,585],
   [572,690,780,808],
   [1329,1357,1447,1475],
   [86516,103484,105136,126588]]

def bandCounts : List (List ℕ) :=
  [[32,22,22,30],
   [27,160,252,200],
   [1629,1318,24,622],
   [8258,7,9,8363],
   [8252,35589,121,1853],
   [1,76470,134772,859],
   [1293,403445,453287,4236],
   [1356129,15899,5479,1194729],
   [48464,122597,3938903,4074751],
   [1136367,9924939,9885290,597035],
   [21451874,1235953,2,56],
   [6129,10827402,40488616,42531738],
   [62422223,76451446,11009886,2459],
   [4080,194796,51023610,103896424],
   [113256449,123929645,170794705,47222281],
   [54724888,89978,1687214,137751168],
   [7030965,223703119,160649966,243755675],
   [110552097,562286,74,6065563],
   [15946964,279053884,137438787,223364926],
   [140094761,1434054,1018,11066053],
   [20737649,219566518,77868050,131339054],
   [114423983,1770373,3361,3],
   [17225480,106278909,28927375,49412101],
   [59111141,1212839,3749,10],
   [9556597,30303414,6809648,11794391],
   [18433618,542743,1454,6],
   [3415178,4741128,942862,1734666],
   [3246960,173384,157,1145793],
   [729729,356716,66450,143864],
   [290003,35420,2,200048],
   [86451,9647,1747,5342],
   [10409,3966,18893,1585],
   [6,43,568,1970],
   [644,454,14,894],
   [94,3,21,26],
   [2,11,8,16],
   [1,1,1,1],
   [1,1,1,1]]

def cum12 : List ℕ :=
  [294,1566,8322,40539,179742,648325,2435027,7262414,24062807,48177815,96812912,227771166,369896764,579335678,917428930,1013189390,1391138207,1193542384,1477781610,1082172744,1043645157,643706930,489454286,258059626,152091187,68282057,30973640,12674799,4004996,1362767,307320,82957,14781,4356,689,102,12,12]

theorem lengths : bands.length = 38 ∧ bandCounts.length = 38 ∧
    cum12.length = 38 ∧
    (List.range 38).all (fun i => bands[i]!.length = 4 ∧
      bandCounts[i]!.length = 4) := by
  decide +kernel

theorem bands_increasing :
    (List.range 38).all (fun i =>
      (bands[i]!)[0]! < (bands[i]!)[1]! ∧ (bands[i]!)[1]! < (bands[i]!)[2]! ∧
      (bands[i]!)[2]! < (bands[i]!)[3]! ∧
      0 < (bandCounts[i]!)[0]! ∧ 0 < (bandCounts[i]!)[1]! ∧
      0 < (bandCounts[i]!)[2]! ∧ 0 < (bandCounts[i]!)[3]!) := by
  decide +kernel

theorem band_parity :
    (List.range 38).all (fun i =>
      (List.range 4).all (fun j =>
        (bands[i]!)[j]! % 2 = (i + 1) % 2)) := by
  decide +kernel

/-- Odd regime k = 17, 19, ..., 31: bands 141, 159, 177, 195. -/
theorem odd_regime :
    (List.range 8).all (fun i => bands[2 * i + 16]! = [141, 159, 177, 195]) := by
  decide +kernel

/-- Even k = 18, 20: bands 154, 172, 182, 200; k = 22 twelfth
band is 190; 182 is extinct from bands 9-12 at k = 16 and 32. -/
theorem even_regime :
    bands[17]! = [154, 172, 182, 200] ∧ bands[19]! = [154, 172, 182, 200] ∧
    (bands[21]!)[3]! = 190 ∧
    ¬ (182 ∈ bands[15]!) ∧ ¬ (182 ∈ bands[31]!) := by
  decide +kernel

/-- Mod-18 phase shifts: odd shells 113 = 5 (mod 18) then
123 = 15 (mod 18); even 54 = 0, 64 = 10, 172 = 10, 182 = 2
(mod 18). -/
theorem phase_shifts :
    113 % 18 = 5 ∧ 123 % 18 = 15 ∧ 54 % 18 = 0 ∧ 64 % 18 = 10 ∧
    172 % 18 = 10 ∧ 182 % 18 = 2 ∧
    (bands[16]!)[0]! % 18 = 15 ∧ (bands[17]!)[2]! % 18 = 2 := by
  decide +kernel

/-- Count peaks: band9 140094761 at k = 20, band10
279053884 at k = 19, band11 170794705 at
k = 15, band12 243755675 at k = 17. -/
theorem count_peaks :
    (List.range 38).all (fun i => (bandCounts[i]!)[0]! ≤ 140094761) ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[1]! ≤ 279053884) ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[2]! ≤ 170794705) ∧
    (List.range 38).all (fun i => (bandCounts[i]!)[3]! ≤ 243755675) ∧
    (bandCounts[19]!)[0]! = 140094761 ∧
    (bandCounts[18]!)[1]! = 279053884 ∧
    (bandCounts[14]!)[2]! = 170794705 ∧
    (bandCounts[16]!)[3]! = 243755675 := by
  decide +kernel

/-- Cumulative twelve-band counts k = 15..22 and stated
k17/k18 band counts. -/
theorem cum_profile :
    cum12[14]! = 917428930 ∧ cum12[15]! = 1013189390 ∧
    cum12[16]! = 1391138207 ∧ cum12[17]! = 1193542384 ∧
    cum12[18]! = 1477781610 ∧ cum12[19]! = 1082172744 ∧
    cum12[20]! = 1043645157 ∧ cum12[21]! = 643706930 ∧
    bandCounts[16]! = [7030965, 223703119, 160649966, 243755675] ∧
    bandCounts[17]! = [110552097, 562286, 74, 6065563] := by
  decide +kernel

/-- Tail: k = 37 bands 9-12 each count 1; k = 11 band11
count 2 (near-empty off-AP shell). -/
theorem tail :
    bandCounts[36]! = [1, 1, 1, 1] ∧ (bandCounts[10]!)[2]! = 2 ∧
    bandCounts[37]! = [1, 1, 1, 1] := by
  decide +kernel

/-- Abstract package: given the finite-check DP hypothesis that
`band k j` equals the table entry, odd k in 17..31 step 2 has
bands 141,159,177,195. -/
theorem package {band : ℕ → ℕ → ℕ}
    (hband : ∀ k j, 1 ≤ k → k ≤ 38 → j < 4 →
      band k j = (bands[k - 1]!)[j]!) :
    ∀ i, i < 8 → band (2 * i + 17) 0 = 141 ∧ band (2 * i + 17) 1 = 159 ∧
      band (2 * i + 17) 2 = 177 ∧ band (2 * i + 17) 3 = 195 := by
  intro i hi
  have h := odd_regime
  rw [List.all_eq_true] at h
  have hi' := h i (List.mem_range.mpr hi)
  have e : ∀ j, j < 4 → band (2 * i + 17) j = ([141, 159, 177, 195] : List ℕ)[j]! := by
    intro j hj
    rw [hband (2 * i + 17) j (by omega) (by omega) hj]
    have hidx : 2 * i + 17 - 1 = 2 * i + 16 := by omega
    rw [hidx, of_decide_eq_true hi']
  exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
    e 3 (by norm_num)⟩

end BindingC38CentreBands912
