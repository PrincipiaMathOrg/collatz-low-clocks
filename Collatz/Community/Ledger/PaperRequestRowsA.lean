import Mathlib
import Collatz.Community.Ledger.TriplingMersenneSupport

/- Paper-request rows, shard file A (lean-d, lean-5833f2eb395c;
source note n-fb9077fb63, mirror
audit/verify_thinking_d_paperrows.py ALL PASS).  Definitions and
chunks 0-79 of the 18822-row paperRequests table: no ray there has
sup parent/source > 196609/4.  above4/above2/above87 are exact
cross-multiplied Nat forms of sup > 196609/4, > 196609/2,
> 1376263/8 (sup = max(parentBase/sourceBase,
parentStride/sourceStride) for positive entries).  A single
decide over all 18822 rows timed out at 900 s, so the check is
sharded by Huffman chunks (files A-D, assembly in
PaperRequestRows).  NOT claimed: ray exclusion, MarkedRows i=16,
S cover, or Collatz. -/

namespace CollatzConjecture.PaperRequestRows

abbrev Ray := TriplingOneFamilySparseRequests.RequestRay

/-- sup parent/source > 196609/4, cross-multiplied. -/
def above4 (r : Ray) : Prop :=
  196609 * r.sourceBase < 4 * r.parentBase ∨
  196609 * r.sourceStride < 4 * r.parentStride

/-- sup parent/source > 196609/2, cross-multiplied. -/
def above2 (r : Ray) : Prop :=
  196609 * r.sourceBase < 2 * r.parentBase ∨
  196609 * r.sourceStride < 2 * r.parentStride

/-- sup parent/source > 1376263/8, cross-multiplied. -/
def above87 (r : Ray) : Prop :=
  1376263 * r.sourceBase < 8 * r.parentBase ∨
  1376263 * r.sourceStride < 8 * r.parentStride

instance (r : Ray) : Decidable (above4 r) := by unfold above4; infer_instance
instance (r : Ray) : Decidable (above2 r) := by unfold above2; infer_instance
instance (r : Ray) : Decidable (above87 r) := by unfold above87; infer_instance

/-- The 30 rays with sup > 196609/4, in paperRequests order
(indices 18425, 18426, 18428, 18429, 18436, 18443, 18448, 18463,
18465, 18466, 18481, 18482, 18483, 18485, 18542, 18564, 18713,
18714, 18715, 18717, 18718, 18761, 18763, 18777, 18778, 18785,
18786, 18797, 18806, 18808). -/
def rows30 : List Ray :=
  [⟨26845179, 17915904, 1484431035274, 990677827584⟩,
    ⟨27414555, 17915904, 1597013610922, 1043677052928⟩,
    ⟨24974619, 17915904, 1724298770602, 1236950581248⟩,
    ⟨35412987, 17915904, 1833738733450, 927712935936⟩,
    ⟨32813127, 17915904, 2265485344138, 1236950581248⟩,
    ⟨24139455, 17915904, 1666637309962, 1236950581248⟩,
    ⟨18977919, 17915904, 1310274319978, 1236950581248⟩,
    ⟨29030527, 17915904, 1503245172106, 927712935936⟩,
    ⟨35002495, 17915904, 1812482817418, 927712935936⟩,
    ⟨33782527, 17915904, 2332414613386, 1236950581248⟩,
    ⟨18798127, 17915904, 973395840106, 927712935936⟩,
    ⟨30742063, 17915904, 1591871130730, 927712935936⟩,
    ⟨24719599, 17915904, 1706691565450, 1236950581248⟩,
    ⟨21823471, 17915904, 1130052776842, 927712935936⟩,
    ⟨57795711, 35831808, 3990333891466, 2473901162496⟩,
    ⟨69138559, 35831808, 4773467224234, 2473901162496⟩,
    ⟨162983067, 107495424, 22505367443338, 14843406974976⟩,
    ⟨198814875, 107495424, 27453169768330, 14843406974976⟩,
    ⟨187537179, 107495424, 34527865765258, 19791209299968⟩,
    ⟨113994523, 107495424, 22412235390346, 21134460321792⟩,
    ⟨187759743, 107495424, 17284421234314, 9895604649984⟩,
    ⟨765930651, 429981696, 42352901294986, 23776267862016⟩,
    ⟨515286811, 429981696, 47435270977594, 39582418599936⟩,
    ⟨649020543, 429981696, 44809703072650, 29686813949952⟩,
    ⟨792347775, 429981696, 54705307722634, 29686813949952⟩,
    ⟨772171903, 429981696, 75907586837386, 42268920643584⟩,
    ⟨485517439, 429981696, 47728306408330, 42268920643584⟩,
    ⟨2521868059, 1289945088, 154768816274842, 79164837199872⟩,
    ⟨2384852095, 1289945088, 292720100441482, 158329674399744⟩,
    ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩]

/-- The 6 rays with sup > 196609/2 (indices 18713, 18714, 18715,
18717, 18806, 18808). -/
def rows6 : List Ray :=
  [⟨162983067, 107495424, 22505367443338, 14843406974976⟩,
    ⟨198814875, 107495424, 27453169768330, 14843406974976⟩,
    ⟨187537179, 107495424, 34527865765258, 19791209299968⟩,
    ⟨113994523, 107495424, 22412235390346, 21134460321792⟩,
    ⟨2384852095, 1289945088, 292720100441482, 158329674399744⟩,
    ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩]

/-- The 3 rays with sup > 1376263/8 (indices 18715, 18717, 18808). -/
def rows3 : List Ray :=
  [⟨187537179, 107495424, 34527865765258, 19791209299968⟩,
    ⟨113994523, 107495424, 22412235390346, 21134460321792⟩,
    ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩]

def decodeDigit (c : Char) : ℕ :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 'A'.toNat
  else if 'a' ≤ c && c ≤ 'z' then 26 + c.toNat - 'a'.toNat
  else if '0' ≤ c && c ≤ '9' then 52 + c.toNat - '0'.toNat
  else if c = '-' then 62 else 63

def decodeUnpack (s : String) : ℕ :=
  s.toList.foldr (fun c n => decodeDigit c + 64*n) 0

def decodeSymbol : TriplingMersenneSupport.Codebook → ℕ → ℕ → Int × ℕ
  | [], _, bits => (0, bits)
  | row :: later, path, bits =>
    let code := 2 * path + bits % 2
    if h : code < row.size then (row[code], bits / 2)
    else decodeSymbol later (code - row.size) (bits / 2)

def decodeRows : ℕ → ℕ → ℕ → List Ray
  | 0, _, _ => []
  | count + 1, previous, bits =>
    let (delta, b₁) := decodeSymbol TriplingMersenneSupport.sourceDeltas 0 bits
    let (s, b₂) := decodeSymbol TriplingMersenneSupport.sourceStrides 0 b₁
    let (offset, b₃) := decodeSymbol TriplingMersenneSupport.parentResiduals 0 b₂
    let (d, b₄) := decodeSymbol TriplingMersenneSupport.indexStrides 0 b₃
    let n := ((previous : Int) + delta).toNat
    let k := (((d.toNat * n / s.toNat : ℕ) : Int) + offset).toNat
    ⟨n, s.toNat, 10 + 144*k, 144*d.toNat⟩ :: decodeRows count n b₄

/-- Decode one Huffman chunk of paperRequests. -/
def decodeChunk (r : ℕ × ℕ × String) : List Ray :=
  decodeRows r.1 r.2.1 (decodeUnpack r.2.2)

/-- Filter of a chunk-range decode. -/
def shardFilter (start count : ℕ) : List Ray :=
  ((TriplingMersenneSupport.chunks.drop start).take count).flatMap
    decodeChunk |>.filter (fun r => decide (above4 r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard0 : shardFilter 0 40 = [] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard1 : shardFilter 40 40 = [] := by decide

end CollatzConjecture.PaperRequestRows
