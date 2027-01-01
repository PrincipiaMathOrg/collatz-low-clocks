import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Data for `RegistryCensusBelowTwenty` (part lean-703981cf2fcb): for each of the
295 canonical chunks of the literal `paperRequests` (decoded with
`OneFamilyPaperRequestBounds.decodeChunk`), the number of cofactors of its rays
whose parent lies in each dyadic band `[2^L, 2^(L+1))`, `L < 20`. One
`decide +kernel` per chunk, as in `OneFamilyPaperRequestBounds`. -/
namespace CollatzConjecture.RegistryCensusBelowTwenty

open Finset TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Number of cofactors `t` with `parent r t < X` (when the stride is positive). -/
def below (X : ℕ) (r : RequestRay) : ℕ :=
  if r.parentBase < X then (X-1-r.parentBase)/r.parentStride+1 else 0

/-- Occurrences of ray `r` in the band `[2^L, 2^(L+1))`. -/
def bandOcc (L : ℕ) (r : RequestRay) : ℕ := below (2^(L+1)) r - below (2^L) r

def occ (L : ℕ) (rays : List RequestRay) : ℕ := (rays.map (bandOcc L)).sum

def chunkOccs (c : ℕ × ℕ × String) : List ℕ :=
  (List.range 20).map (fun L => occ L (decodeChunk c))

/-- The all-zero vector. -/
def z : List ℕ := List.replicate 20 0

/-- The 295 per-chunk band-occurrence vectors, `L = 0, …, 19`. -/
def table : List (List ℕ) := [
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,7,25,75],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,9],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,22],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,24,47],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,9,20],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,39,75],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,42,85],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,23,46],
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,6],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,12],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,11],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,5],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,7,15],
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,13],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,6],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,7],
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,11],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,13],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z,
  z]


theorem occ_000 : chunkOccs (chunks[0]!) = table[0]! := by decide +kernel
theorem occ_001 : chunkOccs (chunks[1]!) = table[1]! := by decide +kernel
theorem occ_002 : chunkOccs (chunks[2]!) = table[2]! := by decide +kernel
theorem occ_003 : chunkOccs (chunks[3]!) = table[3]! := by decide +kernel
theorem occ_004 : chunkOccs (chunks[4]!) = table[4]! := by decide +kernel
theorem occ_005 : chunkOccs (chunks[5]!) = table[5]! := by decide +kernel
theorem occ_006 : chunkOccs (chunks[6]!) = table[6]! := by decide +kernel
theorem occ_007 : chunkOccs (chunks[7]!) = table[7]! := by decide +kernel
theorem occ_008 : chunkOccs (chunks[8]!) = table[8]! := by decide +kernel
theorem occ_009 : chunkOccs (chunks[9]!) = table[9]! := by decide +kernel
theorem occ_010 : chunkOccs (chunks[10]!) = table[10]! := by decide +kernel
theorem occ_011 : chunkOccs (chunks[11]!) = table[11]! := by decide +kernel
theorem occ_012 : chunkOccs (chunks[12]!) = table[12]! := by decide +kernel
theorem occ_013 : chunkOccs (chunks[13]!) = table[13]! := by decide +kernel
theorem occ_014 : chunkOccs (chunks[14]!) = table[14]! := by decide +kernel
theorem occ_015 : chunkOccs (chunks[15]!) = table[15]! := by decide +kernel
theorem occ_016 : chunkOccs (chunks[16]!) = table[16]! := by decide +kernel
theorem occ_017 : chunkOccs (chunks[17]!) = table[17]! := by decide +kernel
theorem occ_018 : chunkOccs (chunks[18]!) = table[18]! := by decide +kernel
theorem occ_019 : chunkOccs (chunks[19]!) = table[19]! := by decide +kernel
theorem occ_020 : chunkOccs (chunks[20]!) = table[20]! := by decide +kernel
theorem occ_021 : chunkOccs (chunks[21]!) = table[21]! := by decide +kernel
theorem occ_022 : chunkOccs (chunks[22]!) = table[22]! := by decide +kernel
theorem occ_023 : chunkOccs (chunks[23]!) = table[23]! := by decide +kernel
theorem occ_024 : chunkOccs (chunks[24]!) = table[24]! := by decide +kernel
theorem occ_025 : chunkOccs (chunks[25]!) = table[25]! := by decide +kernel
theorem occ_026 : chunkOccs (chunks[26]!) = table[26]! := by decide +kernel
theorem occ_027 : chunkOccs (chunks[27]!) = table[27]! := by decide +kernel
theorem occ_028 : chunkOccs (chunks[28]!) = table[28]! := by decide +kernel
theorem occ_029 : chunkOccs (chunks[29]!) = table[29]! := by decide +kernel
theorem occ_030 : chunkOccs (chunks[30]!) = table[30]! := by decide +kernel
theorem occ_031 : chunkOccs (chunks[31]!) = table[31]! := by decide +kernel
theorem occ_032 : chunkOccs (chunks[32]!) = table[32]! := by decide +kernel
theorem occ_033 : chunkOccs (chunks[33]!) = table[33]! := by decide +kernel
theorem occ_034 : chunkOccs (chunks[34]!) = table[34]! := by decide +kernel
theorem occ_035 : chunkOccs (chunks[35]!) = table[35]! := by decide +kernel
theorem occ_036 : chunkOccs (chunks[36]!) = table[36]! := by decide +kernel
theorem occ_037 : chunkOccs (chunks[37]!) = table[37]! := by decide +kernel
theorem occ_038 : chunkOccs (chunks[38]!) = table[38]! := by decide +kernel
theorem occ_039 : chunkOccs (chunks[39]!) = table[39]! := by decide +kernel
theorem occ_040 : chunkOccs (chunks[40]!) = table[40]! := by decide +kernel
theorem occ_041 : chunkOccs (chunks[41]!) = table[41]! := by decide +kernel
theorem occ_042 : chunkOccs (chunks[42]!) = table[42]! := by decide +kernel
theorem occ_043 : chunkOccs (chunks[43]!) = table[43]! := by decide +kernel
theorem occ_044 : chunkOccs (chunks[44]!) = table[44]! := by decide +kernel
theorem occ_045 : chunkOccs (chunks[45]!) = table[45]! := by decide +kernel
theorem occ_046 : chunkOccs (chunks[46]!) = table[46]! := by decide +kernel
theorem occ_047 : chunkOccs (chunks[47]!) = table[47]! := by decide +kernel
theorem occ_048 : chunkOccs (chunks[48]!) = table[48]! := by decide +kernel
theorem occ_049 : chunkOccs (chunks[49]!) = table[49]! := by decide +kernel
theorem occ_050 : chunkOccs (chunks[50]!) = table[50]! := by decide +kernel
theorem occ_051 : chunkOccs (chunks[51]!) = table[51]! := by decide +kernel
theorem occ_052 : chunkOccs (chunks[52]!) = table[52]! := by decide +kernel
theorem occ_053 : chunkOccs (chunks[53]!) = table[53]! := by decide +kernel
theorem occ_054 : chunkOccs (chunks[54]!) = table[54]! := by decide +kernel
theorem occ_055 : chunkOccs (chunks[55]!) = table[55]! := by decide +kernel
theorem occ_056 : chunkOccs (chunks[56]!) = table[56]! := by decide +kernel
theorem occ_057 : chunkOccs (chunks[57]!) = table[57]! := by decide +kernel
theorem occ_058 : chunkOccs (chunks[58]!) = table[58]! := by decide +kernel
theorem occ_059 : chunkOccs (chunks[59]!) = table[59]! := by decide +kernel
theorem occ_060 : chunkOccs (chunks[60]!) = table[60]! := by decide +kernel
theorem occ_061 : chunkOccs (chunks[61]!) = table[61]! := by decide +kernel
theorem occ_062 : chunkOccs (chunks[62]!) = table[62]! := by decide +kernel
theorem occ_063 : chunkOccs (chunks[63]!) = table[63]! := by decide +kernel
theorem occ_064 : chunkOccs (chunks[64]!) = table[64]! := by decide +kernel
theorem occ_065 : chunkOccs (chunks[65]!) = table[65]! := by decide +kernel
theorem occ_066 : chunkOccs (chunks[66]!) = table[66]! := by decide +kernel
theorem occ_067 : chunkOccs (chunks[67]!) = table[67]! := by decide +kernel
theorem occ_068 : chunkOccs (chunks[68]!) = table[68]! := by decide +kernel
theorem occ_069 : chunkOccs (chunks[69]!) = table[69]! := by decide +kernel
theorem occ_070 : chunkOccs (chunks[70]!) = table[70]! := by decide +kernel
theorem occ_071 : chunkOccs (chunks[71]!) = table[71]! := by decide +kernel
theorem occ_072 : chunkOccs (chunks[72]!) = table[72]! := by decide +kernel
theorem occ_073 : chunkOccs (chunks[73]!) = table[73]! := by decide +kernel
theorem occ_074 : chunkOccs (chunks[74]!) = table[74]! := by decide +kernel
theorem occ_075 : chunkOccs (chunks[75]!) = table[75]! := by decide +kernel
theorem occ_076 : chunkOccs (chunks[76]!) = table[76]! := by decide +kernel
theorem occ_077 : chunkOccs (chunks[77]!) = table[77]! := by decide +kernel
theorem occ_078 : chunkOccs (chunks[78]!) = table[78]! := by decide +kernel
theorem occ_079 : chunkOccs (chunks[79]!) = table[79]! := by decide +kernel
theorem occ_080 : chunkOccs (chunks[80]!) = table[80]! := by decide +kernel
theorem occ_081 : chunkOccs (chunks[81]!) = table[81]! := by decide +kernel
theorem occ_082 : chunkOccs (chunks[82]!) = table[82]! := by decide +kernel
theorem occ_083 : chunkOccs (chunks[83]!) = table[83]! := by decide +kernel
theorem occ_084 : chunkOccs (chunks[84]!) = table[84]! := by decide +kernel
theorem occ_085 : chunkOccs (chunks[85]!) = table[85]! := by decide +kernel
theorem occ_086 : chunkOccs (chunks[86]!) = table[86]! := by decide +kernel
theorem occ_087 : chunkOccs (chunks[87]!) = table[87]! := by decide +kernel
theorem occ_088 : chunkOccs (chunks[88]!) = table[88]! := by decide +kernel
theorem occ_089 : chunkOccs (chunks[89]!) = table[89]! := by decide +kernel
theorem occ_090 : chunkOccs (chunks[90]!) = table[90]! := by decide +kernel
theorem occ_091 : chunkOccs (chunks[91]!) = table[91]! := by decide +kernel
theorem occ_092 : chunkOccs (chunks[92]!) = table[92]! := by decide +kernel
theorem occ_093 : chunkOccs (chunks[93]!) = table[93]! := by decide +kernel
theorem occ_094 : chunkOccs (chunks[94]!) = table[94]! := by decide +kernel
theorem occ_095 : chunkOccs (chunks[95]!) = table[95]! := by decide +kernel
theorem occ_096 : chunkOccs (chunks[96]!) = table[96]! := by decide +kernel
theorem occ_097 : chunkOccs (chunks[97]!) = table[97]! := by decide +kernel
theorem occ_098 : chunkOccs (chunks[98]!) = table[98]! := by decide +kernel
theorem occ_099 : chunkOccs (chunks[99]!) = table[99]! := by decide +kernel
theorem occ_100 : chunkOccs (chunks[100]!) = table[100]! := by decide +kernel
theorem occ_101 : chunkOccs (chunks[101]!) = table[101]! := by decide +kernel
theorem occ_102 : chunkOccs (chunks[102]!) = table[102]! := by decide +kernel
theorem occ_103 : chunkOccs (chunks[103]!) = table[103]! := by decide +kernel
theorem occ_104 : chunkOccs (chunks[104]!) = table[104]! := by decide +kernel
theorem occ_105 : chunkOccs (chunks[105]!) = table[105]! := by decide +kernel
theorem occ_106 : chunkOccs (chunks[106]!) = table[106]! := by decide +kernel
theorem occ_107 : chunkOccs (chunks[107]!) = table[107]! := by decide +kernel
theorem occ_108 : chunkOccs (chunks[108]!) = table[108]! := by decide +kernel
theorem occ_109 : chunkOccs (chunks[109]!) = table[109]! := by decide +kernel
theorem occ_110 : chunkOccs (chunks[110]!) = table[110]! := by decide +kernel
theorem occ_111 : chunkOccs (chunks[111]!) = table[111]! := by decide +kernel
theorem occ_112 : chunkOccs (chunks[112]!) = table[112]! := by decide +kernel
theorem occ_113 : chunkOccs (chunks[113]!) = table[113]! := by decide +kernel
theorem occ_114 : chunkOccs (chunks[114]!) = table[114]! := by decide +kernel
theorem occ_115 : chunkOccs (chunks[115]!) = table[115]! := by decide +kernel
theorem occ_116 : chunkOccs (chunks[116]!) = table[116]! := by decide +kernel
theorem occ_117 : chunkOccs (chunks[117]!) = table[117]! := by decide +kernel
theorem occ_118 : chunkOccs (chunks[118]!) = table[118]! := by decide +kernel
theorem occ_119 : chunkOccs (chunks[119]!) = table[119]! := by decide +kernel
theorem occ_120 : chunkOccs (chunks[120]!) = table[120]! := by decide +kernel
theorem occ_121 : chunkOccs (chunks[121]!) = table[121]! := by decide +kernel
theorem occ_122 : chunkOccs (chunks[122]!) = table[122]! := by decide +kernel
theorem occ_123 : chunkOccs (chunks[123]!) = table[123]! := by decide +kernel
theorem occ_124 : chunkOccs (chunks[124]!) = table[124]! := by decide +kernel
theorem occ_125 : chunkOccs (chunks[125]!) = table[125]! := by decide +kernel
theorem occ_126 : chunkOccs (chunks[126]!) = table[126]! := by decide +kernel
theorem occ_127 : chunkOccs (chunks[127]!) = table[127]! := by decide +kernel
theorem occ_128 : chunkOccs (chunks[128]!) = table[128]! := by decide +kernel
theorem occ_129 : chunkOccs (chunks[129]!) = table[129]! := by decide +kernel
theorem occ_130 : chunkOccs (chunks[130]!) = table[130]! := by decide +kernel
theorem occ_131 : chunkOccs (chunks[131]!) = table[131]! := by decide +kernel
theorem occ_132 : chunkOccs (chunks[132]!) = table[132]! := by decide +kernel
theorem occ_133 : chunkOccs (chunks[133]!) = table[133]! := by decide +kernel
theorem occ_134 : chunkOccs (chunks[134]!) = table[134]! := by decide +kernel
theorem occ_135 : chunkOccs (chunks[135]!) = table[135]! := by decide +kernel
theorem occ_136 : chunkOccs (chunks[136]!) = table[136]! := by decide +kernel
theorem occ_137 : chunkOccs (chunks[137]!) = table[137]! := by decide +kernel
theorem occ_138 : chunkOccs (chunks[138]!) = table[138]! := by decide +kernel
theorem occ_139 : chunkOccs (chunks[139]!) = table[139]! := by decide +kernel
theorem occ_140 : chunkOccs (chunks[140]!) = table[140]! := by decide +kernel
theorem occ_141 : chunkOccs (chunks[141]!) = table[141]! := by decide +kernel
theorem occ_142 : chunkOccs (chunks[142]!) = table[142]! := by decide +kernel
theorem occ_143 : chunkOccs (chunks[143]!) = table[143]! := by decide +kernel
theorem occ_144 : chunkOccs (chunks[144]!) = table[144]! := by decide +kernel
theorem occ_145 : chunkOccs (chunks[145]!) = table[145]! := by decide +kernel
theorem occ_146 : chunkOccs (chunks[146]!) = table[146]! := by decide +kernel
theorem occ_147 : chunkOccs (chunks[147]!) = table[147]! := by decide +kernel
theorem occ_148 : chunkOccs (chunks[148]!) = table[148]! := by decide +kernel
theorem occ_149 : chunkOccs (chunks[149]!) = table[149]! := by decide +kernel
theorem occ_150 : chunkOccs (chunks[150]!) = table[150]! := by decide +kernel
theorem occ_151 : chunkOccs (chunks[151]!) = table[151]! := by decide +kernel
theorem occ_152 : chunkOccs (chunks[152]!) = table[152]! := by decide +kernel
theorem occ_153 : chunkOccs (chunks[153]!) = table[153]! := by decide +kernel
theorem occ_154 : chunkOccs (chunks[154]!) = table[154]! := by decide +kernel
theorem occ_155 : chunkOccs (chunks[155]!) = table[155]! := by decide +kernel
theorem occ_156 : chunkOccs (chunks[156]!) = table[156]! := by decide +kernel
theorem occ_157 : chunkOccs (chunks[157]!) = table[157]! := by decide +kernel
theorem occ_158 : chunkOccs (chunks[158]!) = table[158]! := by decide +kernel
theorem occ_159 : chunkOccs (chunks[159]!) = table[159]! := by decide +kernel
theorem occ_160 : chunkOccs (chunks[160]!) = table[160]! := by decide +kernel
theorem occ_161 : chunkOccs (chunks[161]!) = table[161]! := by decide +kernel
theorem occ_162 : chunkOccs (chunks[162]!) = table[162]! := by decide +kernel
theorem occ_163 : chunkOccs (chunks[163]!) = table[163]! := by decide +kernel
theorem occ_164 : chunkOccs (chunks[164]!) = table[164]! := by decide +kernel
theorem occ_165 : chunkOccs (chunks[165]!) = table[165]! := by decide +kernel
theorem occ_166 : chunkOccs (chunks[166]!) = table[166]! := by decide +kernel
theorem occ_167 : chunkOccs (chunks[167]!) = table[167]! := by decide +kernel
theorem occ_168 : chunkOccs (chunks[168]!) = table[168]! := by decide +kernel
theorem occ_169 : chunkOccs (chunks[169]!) = table[169]! := by decide +kernel
theorem occ_170 : chunkOccs (chunks[170]!) = table[170]! := by decide +kernel
theorem occ_171 : chunkOccs (chunks[171]!) = table[171]! := by decide +kernel
theorem occ_172 : chunkOccs (chunks[172]!) = table[172]! := by decide +kernel
theorem occ_173 : chunkOccs (chunks[173]!) = table[173]! := by decide +kernel
theorem occ_174 : chunkOccs (chunks[174]!) = table[174]! := by decide +kernel
theorem occ_175 : chunkOccs (chunks[175]!) = table[175]! := by decide +kernel
theorem occ_176 : chunkOccs (chunks[176]!) = table[176]! := by decide +kernel
theorem occ_177 : chunkOccs (chunks[177]!) = table[177]! := by decide +kernel
theorem occ_178 : chunkOccs (chunks[178]!) = table[178]! := by decide +kernel
theorem occ_179 : chunkOccs (chunks[179]!) = table[179]! := by decide +kernel
theorem occ_180 : chunkOccs (chunks[180]!) = table[180]! := by decide +kernel
theorem occ_181 : chunkOccs (chunks[181]!) = table[181]! := by decide +kernel
theorem occ_182 : chunkOccs (chunks[182]!) = table[182]! := by decide +kernel
theorem occ_183 : chunkOccs (chunks[183]!) = table[183]! := by decide +kernel
theorem occ_184 : chunkOccs (chunks[184]!) = table[184]! := by decide +kernel
theorem occ_185 : chunkOccs (chunks[185]!) = table[185]! := by decide +kernel
theorem occ_186 : chunkOccs (chunks[186]!) = table[186]! := by decide +kernel
theorem occ_187 : chunkOccs (chunks[187]!) = table[187]! := by decide +kernel
theorem occ_188 : chunkOccs (chunks[188]!) = table[188]! := by decide +kernel
theorem occ_189 : chunkOccs (chunks[189]!) = table[189]! := by decide +kernel
theorem occ_190 : chunkOccs (chunks[190]!) = table[190]! := by decide +kernel
theorem occ_191 : chunkOccs (chunks[191]!) = table[191]! := by decide +kernel
theorem occ_192 : chunkOccs (chunks[192]!) = table[192]! := by decide +kernel
theorem occ_193 : chunkOccs (chunks[193]!) = table[193]! := by decide +kernel
theorem occ_194 : chunkOccs (chunks[194]!) = table[194]! := by decide +kernel
theorem occ_195 : chunkOccs (chunks[195]!) = table[195]! := by decide +kernel
theorem occ_196 : chunkOccs (chunks[196]!) = table[196]! := by decide +kernel
theorem occ_197 : chunkOccs (chunks[197]!) = table[197]! := by decide +kernel
theorem occ_198 : chunkOccs (chunks[198]!) = table[198]! := by decide +kernel
theorem occ_199 : chunkOccs (chunks[199]!) = table[199]! := by decide +kernel
theorem occ_200 : chunkOccs (chunks[200]!) = table[200]! := by decide +kernel
theorem occ_201 : chunkOccs (chunks[201]!) = table[201]! := by decide +kernel
theorem occ_202 : chunkOccs (chunks[202]!) = table[202]! := by decide +kernel
theorem occ_203 : chunkOccs (chunks[203]!) = table[203]! := by decide +kernel
theorem occ_204 : chunkOccs (chunks[204]!) = table[204]! := by decide +kernel
theorem occ_205 : chunkOccs (chunks[205]!) = table[205]! := by decide +kernel
theorem occ_206 : chunkOccs (chunks[206]!) = table[206]! := by decide +kernel
theorem occ_207 : chunkOccs (chunks[207]!) = table[207]! := by decide +kernel
theorem occ_208 : chunkOccs (chunks[208]!) = table[208]! := by decide +kernel
theorem occ_209 : chunkOccs (chunks[209]!) = table[209]! := by decide +kernel
theorem occ_210 : chunkOccs (chunks[210]!) = table[210]! := by decide +kernel
theorem occ_211 : chunkOccs (chunks[211]!) = table[211]! := by decide +kernel
theorem occ_212 : chunkOccs (chunks[212]!) = table[212]! := by decide +kernel
theorem occ_213 : chunkOccs (chunks[213]!) = table[213]! := by decide +kernel
theorem occ_214 : chunkOccs (chunks[214]!) = table[214]! := by decide +kernel
theorem occ_215 : chunkOccs (chunks[215]!) = table[215]! := by decide +kernel
theorem occ_216 : chunkOccs (chunks[216]!) = table[216]! := by decide +kernel
theorem occ_217 : chunkOccs (chunks[217]!) = table[217]! := by decide +kernel
theorem occ_218 : chunkOccs (chunks[218]!) = table[218]! := by decide +kernel
theorem occ_219 : chunkOccs (chunks[219]!) = table[219]! := by decide +kernel
theorem occ_220 : chunkOccs (chunks[220]!) = table[220]! := by decide +kernel
theorem occ_221 : chunkOccs (chunks[221]!) = table[221]! := by decide +kernel
theorem occ_222 : chunkOccs (chunks[222]!) = table[222]! := by decide +kernel
theorem occ_223 : chunkOccs (chunks[223]!) = table[223]! := by decide +kernel
theorem occ_224 : chunkOccs (chunks[224]!) = table[224]! := by decide +kernel
theorem occ_225 : chunkOccs (chunks[225]!) = table[225]! := by decide +kernel
theorem occ_226 : chunkOccs (chunks[226]!) = table[226]! := by decide +kernel
theorem occ_227 : chunkOccs (chunks[227]!) = table[227]! := by decide +kernel
theorem occ_228 : chunkOccs (chunks[228]!) = table[228]! := by decide +kernel
theorem occ_229 : chunkOccs (chunks[229]!) = table[229]! := by decide +kernel
theorem occ_230 : chunkOccs (chunks[230]!) = table[230]! := by decide +kernel
theorem occ_231 : chunkOccs (chunks[231]!) = table[231]! := by decide +kernel
theorem occ_232 : chunkOccs (chunks[232]!) = table[232]! := by decide +kernel
theorem occ_233 : chunkOccs (chunks[233]!) = table[233]! := by decide +kernel
theorem occ_234 : chunkOccs (chunks[234]!) = table[234]! := by decide +kernel
theorem occ_235 : chunkOccs (chunks[235]!) = table[235]! := by decide +kernel
theorem occ_236 : chunkOccs (chunks[236]!) = table[236]! := by decide +kernel
theorem occ_237 : chunkOccs (chunks[237]!) = table[237]! := by decide +kernel
theorem occ_238 : chunkOccs (chunks[238]!) = table[238]! := by decide +kernel
theorem occ_239 : chunkOccs (chunks[239]!) = table[239]! := by decide +kernel
theorem occ_240 : chunkOccs (chunks[240]!) = table[240]! := by decide +kernel
theorem occ_241 : chunkOccs (chunks[241]!) = table[241]! := by decide +kernel
theorem occ_242 : chunkOccs (chunks[242]!) = table[242]! := by decide +kernel
theorem occ_243 : chunkOccs (chunks[243]!) = table[243]! := by decide +kernel
theorem occ_244 : chunkOccs (chunks[244]!) = table[244]! := by decide +kernel
theorem occ_245 : chunkOccs (chunks[245]!) = table[245]! := by decide +kernel
theorem occ_246 : chunkOccs (chunks[246]!) = table[246]! := by decide +kernel
theorem occ_247 : chunkOccs (chunks[247]!) = table[247]! := by decide +kernel
theorem occ_248 : chunkOccs (chunks[248]!) = table[248]! := by decide +kernel
theorem occ_249 : chunkOccs (chunks[249]!) = table[249]! := by decide +kernel
theorem occ_250 : chunkOccs (chunks[250]!) = table[250]! := by decide +kernel
theorem occ_251 : chunkOccs (chunks[251]!) = table[251]! := by decide +kernel
theorem occ_252 : chunkOccs (chunks[252]!) = table[252]! := by decide +kernel
theorem occ_253 : chunkOccs (chunks[253]!) = table[253]! := by decide +kernel
theorem occ_254 : chunkOccs (chunks[254]!) = table[254]! := by decide +kernel
theorem occ_255 : chunkOccs (chunks[255]!) = table[255]! := by decide +kernel
theorem occ_256 : chunkOccs (chunks[256]!) = table[256]! := by decide +kernel
theorem occ_257 : chunkOccs (chunks[257]!) = table[257]! := by decide +kernel
theorem occ_258 : chunkOccs (chunks[258]!) = table[258]! := by decide +kernel
theorem occ_259 : chunkOccs (chunks[259]!) = table[259]! := by decide +kernel
theorem occ_260 : chunkOccs (chunks[260]!) = table[260]! := by decide +kernel
theorem occ_261 : chunkOccs (chunks[261]!) = table[261]! := by decide +kernel
theorem occ_262 : chunkOccs (chunks[262]!) = table[262]! := by decide +kernel
theorem occ_263 : chunkOccs (chunks[263]!) = table[263]! := by decide +kernel
theorem occ_264 : chunkOccs (chunks[264]!) = table[264]! := by decide +kernel
theorem occ_265 : chunkOccs (chunks[265]!) = table[265]! := by decide +kernel
theorem occ_266 : chunkOccs (chunks[266]!) = table[266]! := by decide +kernel
theorem occ_267 : chunkOccs (chunks[267]!) = table[267]! := by decide +kernel
theorem occ_268 : chunkOccs (chunks[268]!) = table[268]! := by decide +kernel
theorem occ_269 : chunkOccs (chunks[269]!) = table[269]! := by decide +kernel
theorem occ_270 : chunkOccs (chunks[270]!) = table[270]! := by decide +kernel
theorem occ_271 : chunkOccs (chunks[271]!) = table[271]! := by decide +kernel
theorem occ_272 : chunkOccs (chunks[272]!) = table[272]! := by decide +kernel
theorem occ_273 : chunkOccs (chunks[273]!) = table[273]! := by decide +kernel
theorem occ_274 : chunkOccs (chunks[274]!) = table[274]! := by decide +kernel
theorem occ_275 : chunkOccs (chunks[275]!) = table[275]! := by decide +kernel
theorem occ_276 : chunkOccs (chunks[276]!) = table[276]! := by decide +kernel
theorem occ_277 : chunkOccs (chunks[277]!) = table[277]! := by decide +kernel
theorem occ_278 : chunkOccs (chunks[278]!) = table[278]! := by decide +kernel
theorem occ_279 : chunkOccs (chunks[279]!) = table[279]! := by decide +kernel
theorem occ_280 : chunkOccs (chunks[280]!) = table[280]! := by decide +kernel
theorem occ_281 : chunkOccs (chunks[281]!) = table[281]! := by decide +kernel
theorem occ_282 : chunkOccs (chunks[282]!) = table[282]! := by decide +kernel
theorem occ_283 : chunkOccs (chunks[283]!) = table[283]! := by decide +kernel
theorem occ_284 : chunkOccs (chunks[284]!) = table[284]! := by decide +kernel
theorem occ_285 : chunkOccs (chunks[285]!) = table[285]! := by decide +kernel
theorem occ_286 : chunkOccs (chunks[286]!) = table[286]! := by decide +kernel
theorem occ_287 : chunkOccs (chunks[287]!) = table[287]! := by decide +kernel
theorem occ_288 : chunkOccs (chunks[288]!) = table[288]! := by decide +kernel
theorem occ_289 : chunkOccs (chunks[289]!) = table[289]! := by decide +kernel
theorem occ_290 : chunkOccs (chunks[290]!) = table[290]! := by decide +kernel
theorem occ_291 : chunkOccs (chunks[291]!) = table[291]! := by decide +kernel
theorem occ_292 : chunkOccs (chunks[292]!) = table[292]! := by decide +kernel
theorem occ_293 : chunkOccs (chunks[293]!) = table[293]! := by decide +kernel
theorem occ_294 : chunkOccs (chunks[294]!) = table[294]! := by decide +kernel

end CollatzConjecture.RegistryCensusBelowTwenty
