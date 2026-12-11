import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.ResidualBandExcursionMember

/-! # Per-ray tests and first chunk checks for the adaptive source wallet calibration

Part lean-ffc676544603 (note n-aa5560cd8f). Definitions and generic lemmas for
`OriginalSparseSourceWalletCalibration`: the wide coefficient test, the exact Nat cofactor
interval with its zero guards (`cofactor_interval`), and the one-pass chunk test, which also
certifies each chunk's row count. Then `calAt i = true` for chunks 0 ≤ i < 148 of
`TriplingMersenneSupport.chunks`, each by kernel `decide` on one decoded chunk. -/

namespace CollatzConjecture.OriginalSparseSourceWalletCalibration

open Function TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests chunks initialRequests)
open OneFamilyPaperRequestBounds (decodeChunk)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (SourceWallet UnpricedSource)
open OneFamilyChainEndToEnd (V)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## The per-ray tests -/

/-- The wide coefficient test of n-aa5560cd8f on one ray. -/
def wideOK (r : RequestRay) : Bool :=
  decide (2*r.parentBase<393217*r.sourceBase ∧ 2*r.parentStride≤393217*r.sourceStride)

/-- `⌈(B - parentBase)/parentStride⌉` in `ℕ`, with the zero guard `B ≤ parentBase ↦ 0`:
the first cofactor whose physical parent reaches `B`. -/
def firstCofactor (B : ℕ) (r : RequestRay) : ℕ :=
  if B≤r.parentBase then 0 else (B-r.parentBase+(r.parentStride-1))/r.parentStride

/-- `⌊(x - sourceBase)/sourceStride⌋` in `ℕ`: the last cofactor whose source is at most `x`.
It is meaningful under the guard `sourceBase ≤ x`; otherwise no cofactor qualifies. -/
def lastCofactor (x : ℕ) (r : RequestRay) : ℕ :=
  (x-r.sourceBase)/r.sourceStride

/-- The cofactor interval of `r` at `(B, x)` is empty, or it is `{0}` on a listed ray. -/
def occOK (B x : ℕ) (listed : List RequestRay) (r : RequestRay) : Bool :=
  !decide (r.sourceBase≤x) || decide (lastCofactor x r<firstCofactor B r) ||
    (decide (lastCofactor x r=0) && decide (r∈listed))

/-- Zero-based paper rows 18481, 18448, 18485, 18478, 18443 and 18483 (the table of
n-aa5560cd8f), as physical rays `⟨sourceBase, sourceStride, parentBase, parentStride⟩`. -/
def ray18481 : RequestRay := ⟨18798127, 17915904, 973395840106, 927712935936⟩
def ray18448 : RequestRay := ⟨18977919, 17915904, 1310274319978, 1236950581248⟩
def ray18485 : RequestRay := ⟨21823471, 17915904, 1130052776842, 927712935936⟩
def ray18478 : RequestRay := ⟨21948319, 17915904, 1078803771274, 880602513408⟩
def ray18443 : RequestRay := ⟨24139455, 17915904, 1666637309962, 1236950581248⟩
def ray18483 : RequestRay := ⟨24719599, 17915904, 1706691565450, 1236950581248⟩

/-- The six occurrences of the note, in the order of its table. -/
def sixRays : List RequestRay := [ray18481, ray18448, ray18485, ray18478, ray18443, ray18483]

/-- Both calibrations on one ray, at `B₀ = 929127497050` and `x = 24719599`. -/
def calOK (r : RequestRay) : Bool :=
  wideOK r && occOK 929127497050 24719599 sixRays r

/-- One pass over a decoded chunk: the row count and `calOK` on every row. -/
def checkRows : ℕ → List RequestRay → Bool
  | 0, [] => true
  | n+1, r :: rs => calOK r && checkRows n rs
  | 0, _ :: _ => false
  | _+1, [] => false

def chunkCal (c : ℕ × ℕ × String) : Bool := checkRows c.1 (decodeChunk c)

def calAt (i : ℕ) : Bool := chunkCal (chunks[i]!)

/-! ## Generic lemmas -/

theorem checkRows_sound : ∀ (n : ℕ) (l : List RequestRay), checkRows n l=true →
    l.length=n ∧ ∀ r ∈ l, calOK r=true
  | 0, [], _ => ⟨rfl, by simp⟩
  | n+1, r :: rs, h => by
    simp only [checkRows,Bool.and_eq_true] at h
    obtain ⟨len,all⟩ := checkRows_sound n rs h.2
    refine ⟨by simp [len],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all x hx
  | 0, _ :: _, h => by simp [checkRows] at h
  | _+1, [], h => by simp [checkRows] at h

theorem chunk_sound {c : ℕ × ℕ × String} (h : chunkCal c=true) :
    (decodeChunk c).length=c.1 ∧ ∀ r ∈ decodeChunk c, calOK r=true :=
  checkRows_sound c.1 (decodeChunk c) h

theorem firstCofactor_le_iff {B : ℕ} {r : RequestRay} (ps : 0<r.parentStride) (t : ℕ) :
    firstCofactor B r≤t ↔ B≤parent r t := by
  unfold firstCofactor parent
  split_ifs with h
  · constructor <;> intro <;> omega
  · rw [Nat.div_le_iff_le_mul_add_pred ps]
    omega

theorem le_lastCofactor_iff {x : ℕ} {r : RequestRay} (ss : 0<r.sourceStride)
    (guard : r.sourceBase≤x) (t : ℕ) : t≤lastCofactor x r ↔ source r t≤x := by
  unfold lastCofactor source
  rw [Nat.le_div_iff_mul_le ss,Nat.mul_comm t]
  omega

/-- The exact cofactor interval, with both zero guards. -/
theorem cofactor_interval {B x : ℕ} {r : RequestRay} (ps : 0<r.parentStride)
    (ss : 0<r.sourceStride) (t : ℕ) :
    (B≤parent r t ∧ source r t≤x) ↔
      (r.sourceBase≤x ∧ firstCofactor B r≤t ∧ t≤lastCofactor x r) := by
  constructor
  · rintro ⟨hB,hx⟩
    have guard : r.sourceBase≤x := by
      unfold source at hx
      omega
    exact ⟨guard,(firstCofactor_le_iff ps t).mpr hB,(le_lastCofactor_iff ss guard t).mpr hx⟩
  · rintro ⟨guard,lo,hi⟩
    exact ⟨(firstCofactor_le_iff ps t).mp lo,(le_lastCofactor_iff ss guard t).mp hi⟩

theorem occOK_sound {B x : ℕ} {listed : List RequestRay} {r : RequestRay}
    (ps : 0<r.parentStride) (ss : 0<r.sourceStride) (ok : occOK B x listed r=true)
    {t : ℕ} (hB : B≤parent r t) (hx : source r t≤x) : t=0 ∧ r∈listed := by
  obtain ⟨guard,lo,hi⟩ := (cofactor_interval ps ss t).mp ⟨hB,hx⟩
  simp only [occOK,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,Bool.and_eq_true] at ok
  rcases ok with (h | h) | ⟨h,mem⟩
  · exact absurd guard h
  · omega
  · exact ⟨by omega,mem⟩

/-! ## Kernel chunk checks -/

theorem cal_000 : calAt 0=true := by decide +kernel

theorem cal_001 : calAt 1=true := by decide +kernel

theorem cal_002 : calAt 2=true := by decide +kernel

theorem cal_003 : calAt 3=true := by decide +kernel

theorem cal_004 : calAt 4=true := by decide +kernel

theorem cal_005 : calAt 5=true := by decide +kernel

theorem cal_006 : calAt 6=true := by decide +kernel

theorem cal_007 : calAt 7=true := by decide +kernel

theorem cal_008 : calAt 8=true := by decide +kernel

theorem cal_009 : calAt 9=true := by decide +kernel

theorem cal_010 : calAt 10=true := by decide +kernel

theorem cal_011 : calAt 11=true := by decide +kernel

theorem cal_012 : calAt 12=true := by decide +kernel

theorem cal_013 : calAt 13=true := by decide +kernel

theorem cal_014 : calAt 14=true := by decide +kernel

theorem cal_015 : calAt 15=true := by decide +kernel

theorem cal_016 : calAt 16=true := by decide +kernel

theorem cal_017 : calAt 17=true := by decide +kernel

theorem cal_018 : calAt 18=true := by decide +kernel

theorem cal_019 : calAt 19=true := by decide +kernel

theorem cal_020 : calAt 20=true := by decide +kernel

theorem cal_021 : calAt 21=true := by decide +kernel

theorem cal_022 : calAt 22=true := by decide +kernel

theorem cal_023 : calAt 23=true := by decide +kernel

theorem cal_024 : calAt 24=true := by decide +kernel

theorem cal_025 : calAt 25=true := by decide +kernel

theorem cal_026 : calAt 26=true := by decide +kernel

theorem cal_027 : calAt 27=true := by decide +kernel

theorem cal_028 : calAt 28=true := by decide +kernel

theorem cal_029 : calAt 29=true := by decide +kernel

theorem cal_030 : calAt 30=true := by decide +kernel

theorem cal_031 : calAt 31=true := by decide +kernel

theorem cal_032 : calAt 32=true := by decide +kernel

theorem cal_033 : calAt 33=true := by decide +kernel

theorem cal_034 : calAt 34=true := by decide +kernel

theorem cal_035 : calAt 35=true := by decide +kernel

theorem cal_036 : calAt 36=true := by decide +kernel

theorem cal_037 : calAt 37=true := by decide +kernel

theorem cal_038 : calAt 38=true := by decide +kernel

theorem cal_039 : calAt 39=true := by decide +kernel

theorem cal_040 : calAt 40=true := by decide +kernel

theorem cal_041 : calAt 41=true := by decide +kernel

theorem cal_042 : calAt 42=true := by decide +kernel

theorem cal_043 : calAt 43=true := by decide +kernel

theorem cal_044 : calAt 44=true := by decide +kernel

theorem cal_045 : calAt 45=true := by decide +kernel

theorem cal_046 : calAt 46=true := by decide +kernel

theorem cal_047 : calAt 47=true := by decide +kernel

theorem cal_048 : calAt 48=true := by decide +kernel

theorem cal_049 : calAt 49=true := by decide +kernel

theorem cal_050 : calAt 50=true := by decide +kernel

theorem cal_051 : calAt 51=true := by decide +kernel

theorem cal_052 : calAt 52=true := by decide +kernel

theorem cal_053 : calAt 53=true := by decide +kernel

theorem cal_054 : calAt 54=true := by decide +kernel

theorem cal_055 : calAt 55=true := by decide +kernel

theorem cal_056 : calAt 56=true := by decide +kernel

theorem cal_057 : calAt 57=true := by decide +kernel

theorem cal_058 : calAt 58=true := by decide +kernel

theorem cal_059 : calAt 59=true := by decide +kernel

theorem cal_060 : calAt 60=true := by decide +kernel

theorem cal_061 : calAt 61=true := by decide +kernel

theorem cal_062 : calAt 62=true := by decide +kernel

theorem cal_063 : calAt 63=true := by decide +kernel

theorem cal_064 : calAt 64=true := by decide +kernel

theorem cal_065 : calAt 65=true := by decide +kernel

theorem cal_066 : calAt 66=true := by decide +kernel

theorem cal_067 : calAt 67=true := by decide +kernel

theorem cal_068 : calAt 68=true := by decide +kernel

theorem cal_069 : calAt 69=true := by decide +kernel

theorem cal_070 : calAt 70=true := by decide +kernel

theorem cal_071 : calAt 71=true := by decide +kernel

theorem cal_072 : calAt 72=true := by decide +kernel

theorem cal_073 : calAt 73=true := by decide +kernel

theorem cal_074 : calAt 74=true := by decide +kernel

theorem cal_075 : calAt 75=true := by decide +kernel

theorem cal_076 : calAt 76=true := by decide +kernel

theorem cal_077 : calAt 77=true := by decide +kernel

theorem cal_078 : calAt 78=true := by decide +kernel

theorem cal_079 : calAt 79=true := by decide +kernel

theorem cal_080 : calAt 80=true := by decide +kernel

theorem cal_081 : calAt 81=true := by decide +kernel

theorem cal_082 : calAt 82=true := by decide +kernel

theorem cal_083 : calAt 83=true := by decide +kernel

theorem cal_084 : calAt 84=true := by decide +kernel

theorem cal_085 : calAt 85=true := by decide +kernel

theorem cal_086 : calAt 86=true := by decide +kernel

theorem cal_087 : calAt 87=true := by decide +kernel

theorem cal_088 : calAt 88=true := by decide +kernel

theorem cal_089 : calAt 89=true := by decide +kernel

theorem cal_090 : calAt 90=true := by decide +kernel

theorem cal_091 : calAt 91=true := by decide +kernel

theorem cal_092 : calAt 92=true := by decide +kernel

theorem cal_093 : calAt 93=true := by decide +kernel

theorem cal_094 : calAt 94=true := by decide +kernel

theorem cal_095 : calAt 95=true := by decide +kernel

theorem cal_096 : calAt 96=true := by decide +kernel

theorem cal_097 : calAt 97=true := by decide +kernel

theorem cal_098 : calAt 98=true := by decide +kernel

theorem cal_099 : calAt 99=true := by decide +kernel

theorem cal_100 : calAt 100=true := by decide +kernel

theorem cal_101 : calAt 101=true := by decide +kernel

theorem cal_102 : calAt 102=true := by decide +kernel

theorem cal_103 : calAt 103=true := by decide +kernel

theorem cal_104 : calAt 104=true := by decide +kernel

theorem cal_105 : calAt 105=true := by decide +kernel

theorem cal_106 : calAt 106=true := by decide +kernel

theorem cal_107 : calAt 107=true := by decide +kernel

theorem cal_108 : calAt 108=true := by decide +kernel

theorem cal_109 : calAt 109=true := by decide +kernel

theorem cal_110 : calAt 110=true := by decide +kernel

theorem cal_111 : calAt 111=true := by decide +kernel

theorem cal_112 : calAt 112=true := by decide +kernel

theorem cal_113 : calAt 113=true := by decide +kernel

theorem cal_114 : calAt 114=true := by decide +kernel

theorem cal_115 : calAt 115=true := by decide +kernel

theorem cal_116 : calAt 116=true := by decide +kernel

theorem cal_117 : calAt 117=true := by decide +kernel

theorem cal_118 : calAt 118=true := by decide +kernel

theorem cal_119 : calAt 119=true := by decide +kernel

theorem cal_120 : calAt 120=true := by decide +kernel

theorem cal_121 : calAt 121=true := by decide +kernel

theorem cal_122 : calAt 122=true := by decide +kernel

theorem cal_123 : calAt 123=true := by decide +kernel

theorem cal_124 : calAt 124=true := by decide +kernel

theorem cal_125 : calAt 125=true := by decide +kernel

theorem cal_126 : calAt 126=true := by decide +kernel

theorem cal_127 : calAt 127=true := by decide +kernel

theorem cal_128 : calAt 128=true := by decide +kernel

theorem cal_129 : calAt 129=true := by decide +kernel

theorem cal_130 : calAt 130=true := by decide +kernel

theorem cal_131 : calAt 131=true := by decide +kernel

theorem cal_132 : calAt 132=true := by decide +kernel

theorem cal_133 : calAt 133=true := by decide +kernel

theorem cal_134 : calAt 134=true := by decide +kernel

theorem cal_135 : calAt 135=true := by decide +kernel

theorem cal_136 : calAt 136=true := by decide +kernel

theorem cal_137 : calAt 137=true := by decide +kernel

theorem cal_138 : calAt 138=true := by decide +kernel

theorem cal_139 : calAt 139=true := by decide +kernel

theorem cal_140 : calAt 140=true := by decide +kernel

theorem cal_141 : calAt 141=true := by decide +kernel

theorem cal_142 : calAt 142=true := by decide +kernel

theorem cal_143 : calAt 143=true := by decide +kernel

theorem cal_144 : calAt 144=true := by decide +kernel

theorem cal_145 : calAt 145=true := by decide +kernel

theorem cal_146 : calAt 146=true := by decide +kernel

theorem cal_147 : calAt 147=true := by decide +kernel

#print axioms checkRows_sound
#print axioms cofactor_interval
#print axioms occOK_sound
#print axioms cal_000
#print axioms cal_147

end CollatzConjecture.OriginalSparseSourceWalletCalibration
