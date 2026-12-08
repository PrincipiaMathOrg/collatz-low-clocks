import Collatz.Community.Ledger.FixedPointChronologyCertificate

/-! Literal raw-height certificate checking for the unchanged181 data.
The original181 producer/checker, C9's fixed-point soundness and the
original row/actual-cycle authors retain all credit. This proves numeric
raw recurrence clauses, NOT the underlying actual finite-window inputs,
state/matrix/strong-growth estimates or full actual profiles. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181RawCore
open ChronologicalCertificate
namespace FP
export ChronologicalCertificate.FixedPoint (Frame Row Raw)
end FP
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

def scale : ℕ := 2^96
def theta : ℕ := 0x195c01a39fbd6879fa00b120b
def rows : List FP.Row := [
  ⟨2,by decide,72,84,100663296⟩,
  ⟨2,by decide,73,84,100663296⟩,
  ⟨2,by decide,74,84,100663296⟩,
  ⟨2,by decide,75,84,100663296⟩,
  ⟨2,by decide,76,84,100663296⟩,
  ⟨2,by decide,77,84,100663296⟩,
  ⟨2,by decide,85,91,100663296⟩,
  ⟨2,by decide,94,100,100663296⟩,
  ⟨2,by decide,125,131,100663296⟩,
  ⟨2,by decide,137,143,100663296⟩,
  ⟨2,by decide,220,226,100663296⟩,
  ⟨2,by decide,354,362,100663296⟩,
  ⟨2,by decide,570,577,100663296⟩,
  ⟨2,by decide,918,929,100663296⟩,
  ⟨2,by decide,1478,1486,100663296⟩,
  ⟨2,by decide,45695,45712,100663296⟩,
  ⟨2,by decide,131267,131286,100663296⟩,
  ⟨2,by decide,144723,144739,100663296⟩,
  ⟨2,by decide,224519,224536,100663296⟩,
  ⟨2,by decide,235745,235761,100663296⟩,
  ⟨2,by decide,384012,384028,100663296⟩,
  ⟨2,by decide,647476,647493,100663296⟩,
  ⟨2,by decide,1039710,1039730,100663296⟩,
  ⟨2,by decide,1787745,1787762,100663296⟩,
  ⟨2,by decide,2834057,2834142,100663296⟩,
  ⟨2,by decide,4491844,4491929,100663296⟩,
  ⟨2,by decide,7119356,7119442,100663296⟩,
  ⟨2,by decide,11283836,11283928,100663296⟩,
  ⟨2,by decide,17884335,17884421,100663296⟩,
  ⟨2,by decide,28370425,29079687,100663296⟩,
  ⟨2,by decide,45380950,46515475,100663296⟩,
  ⟨2,by decide,72590757,74405526,100663296⟩,
  ⟨2,by decide,116115198,119018080,100663296⟩,
  ⟨2,by decide,185774861,191039410,100663296⟩,
  ⟨2,by decide,298576123,312625532,100663296⟩,
  ⟨2,by decide,480399961,503691338,100663296⟩,
  ⟨2,by decide,775040504,821113661,100663296⟩,
  ⟨2,by decide,1255361203,1361056495,100663296⟩,
  ⟨2,by decide,2051528212,2267227934,100663296⟩,
  ⟨2,by decide,3377771532,4099995021,100663296⟩,
  ⟨2,by decide,5776114871,7665761795,100663296⟩,
  ⟨2,by decide,10260298059,14980315545,100663296⟩,
  ⟨3,by decide,73,85,134217728⟩,
  ⟨3,by decide,76,87,134217728⟩,
  ⟨3,by decide,79,88,134217728⟩,
  ⟨3,by decide,82,95,134217728⟩,
  ⟨3,by decide,90,102,134217728⟩,
  ⟨3,by decide,134,144,134217728⟩,
  ⟨3,by decide,223,238,134217728⟩,
  ⟨3,by decide,358,372,134217728⟩,
  ⟨3,by decide,931,947,134217728⟩,
  ⟨3,by decide,1244,1268,134217728⟩,
  ⟨3,by decide,1306,1326,134217728⟩,
  ⟨3,by decide,1371,1390,134217728⟩,
  ⟨3,by decide,1510,1532,134217728⟩,
  ⟨3,by decide,1585,1605,134217728⟩,
  ⟨3,by decide,2021,2040,134217728⟩,
  ⟨3,by decide,2122,2141,134217728⟩,
  ⟨3,by decide,2228,2246,134217728⟩,
  ⟨3,by decide,2455,2473,134217728⟩,
  ⟨3,by decide,2577,2597,134217728⟩,
  ⟨3,by decide,2705,2728,134217728⟩,
  ⟨3,by decide,3287,3309,134217728⟩,
  ⟨3,by decide,3499,3519,134217728⟩,
  ⟨3,by decide,3932,3953,134217728⟩,
  ⟨3,by decide,4168,4190,134217728⟩,
  ⟨3,by decide,4419,4440,134217728⟩,
  ⟨3,by decide,5266,5289,134217728⟩,
  ⟨3,by decide,5582,5604,134217728⟩,
  ⟨3,by decide,6273,6296,134217728⟩,
  ⟨3,by decide,6650,6671,134217728⟩,
  ⟨3,by decide,7050,7075,134217728⟩,
  ⟨3,by decide,8399,8425,134217728⟩,
  ⟨3,by decide,8903,8929,134217728⟩,
  ⟨3,by decide,10005,10031,134217728⟩,
  ⟨3,by decide,10606,10632,134217728⟩,
  ⟨3,by decide,11243,11268,134217728⟩,
  ⟨3,by decide,13393,13417,134217728⟩,
  ⟨3,by decide,14197,14227,134217728⟩,
  ⟨3,by decide,15952,15980,134217728⟩,
  ⟨3,by decide,16910,16935,134217728⟩,
  ⟨3,by decide,17925,17956,134217728⟩,
  ⟨3,by decide,21351,21375,134217728⟩,
  ⟨3,by decide,22633,22660,134217728⟩,
  ⟨3,by decide,25431,25458,134217728⟩,
  ⟨3,by decide,26957,26983,134217728⟩,
  ⟨3,by decide,28575,28602,134217728⟩,
  ⟨3,by decide,34035,34064,134217728⟩,
  ⟨3,by decide,36078,36106,134217728⟩,
  ⟨3,by decide,56800,56828,134217728⟩,
  ⟨3,by decide,90000,90031,134217728⟩,
  ⟨3,by decide,142634,157048,134217728⟩,
  ⟨3,by decide,234498,258098,134217728⟩,
  ⟨3,by decide,385473,424171,134217728⟩,
  ⟨3,by decide,633594,697104,134217728⟩,
  ⟨3,by decide,1041371,1275940,134217728⟩,
  ⟨4,by decide,72,86,234881024⟩,
  ⟨4,by decide,73,87,234881024⟩,
  ⟨4,by decide,74,89,234881024⟩,
  ⟨4,by decide,76,91,234881024⟩,
  ⟨4,by decide,78,91,234881024⟩,
  ⟨4,by decide,79,93,234881024⟩,
  ⟨4,by decide,80,95,234881024⟩,
  ⟨4,by decide,85,102,234881024⟩,
  ⟨4,by decide,90,103,234881024⟩,
  ⟨4,by decide,119,136,234881024⟩,
  ⟨4,by decide,120,138,234881024⟩,
  ⟨4,by decide,125,144,234881024⟩,
  ⟨4,by decide,127,144,234881024⟩,
  ⟨4,by decide,129,147,234881024⟩,
  ⟨4,by decide,130,147,234881024⟩,
  ⟨4,by decide,131,147,234881024⟩,
  ⟨4,by decide,145,166,234881024⟩,
  ⟨4,by decide,153,170,234881024⟩,
  ⟨4,by decide,161,182,234881024⟩,
  ⟨4,by decide,202,222,234881024⟩,
  ⟨4,by decide,205,226,234881024⟩,
  ⟨4,by decide,208,227,234881024⟩,
  ⟨4,by decide,211,229,234881024⟩,
  ⟨4,by decide,219,242,234881024⟩,
  ⟨4,by decide,255,277,234881024⟩,
  ⟨4,by decide,268,290,234881024⟩,
  ⟨4,by decide,282,303,234881024⟩,
  ⟨4,by decide,297,319,234881024⟩,
  ⟨4,by decide,341,363,234881024⟩,
  ⟨4,by decide,345,367,234881024⟩,
  ⟨4,by decide,363,385,234881024⟩,
  ⟨4,by decide,423,444,234881024⟩,
  ⟨4,by decide,445,469,234881024⟩,
  ⟨4,by decide,472,495,234881024⟩,
  ⟨4,by decide,481,505,234881024⟩,
  ⟨4,by decide,527,551,234881024⟩,
  ⟨4,by decide,564,590,234881024⟩,
  ⟨4,by decide,598,622,234881024⟩,
  ⟨4,by decide,714,738,234881024⟩,
  ⟨4,by decide,757,785,234881024⟩,
  ⟨4,by decide,803,828,234881024⟩,
  ⟨4,by decide,852,879,234881024⟩,
  ⟨4,by decide,960,985,234881024⟩,
  ⟨4,by decide,1530,1925,234881024⟩,
  ⟨4,by decide,2660,4960,234881024⟩,
  ⟨5,by decide,72,91,335544320⟩,
  ⟨5,by decide,73,91,335544320⟩,
  ⟨5,by decide,82,97,335544320⟩,
  ⟨5,by decide,100,121,335544320⟩,
  ⟨5,by decide,119,141,335544320⟩,
  ⟨5,by decide,120,143,335544320⟩,
  ⟨5,by decide,121,143,335544320⟩,
  ⟨5,by decide,125,146,335544320⟩,
  ⟨5,by decide,128,152,335544320⟩,
  ⟨5,by decide,131,153,335544320⟩,
  ⟨5,by decide,133,158,335544320⟩,
  ⟨5,by decide,140,159,335544320⟩,
  ⟨5,by decide,145,177,335544320⟩,
  ⟨5,by decide,146,177,335544320⟩,
  ⟨5,by decide,193,217,335544320⟩,
  ⟨5,by decide,229,251,335544320⟩,
  ⟨5,by decide,240,261,335544320⟩,
  ⟨5,by decide,370,394,335544320⟩,
  ⟨6,by decide,72,95,469762048⟩,
  ⟨6,by decide,74,96,469762048⟩,
  ⟨6,by decide,79,104,469762048⟩,
  ⟨6,by decide,80,105,469762048⟩,
  ⟨6,by decide,100,125,469762048⟩,
  ⟨6,by decide,136,157,469762048⟩,
  ⟨7,by decide,80,106,637534208⟩,
  ⟨7,by decide,100,156,637534208⟩,
  ⟨7,by decide,131,179,637534208⟩
]

theorem rows_nonempty : 0<rows.length := by decide +kernel

def row (k : ℕ) : FP.Row := rows.get ⟨k%rows.length,Nat.mod_lt _ rows_nonempty⟩
theorem row_mem (k : ℕ) : row k∈rows := List.get_mem _ _

def value (a : Array ℕ) (j : ℕ) : ℕ := a[j]?.getD 0

def step (Y choice : Array ℕ) (j : ℕ) : Bool :=
  decide (theta*value Y (j-1) ≤ scale*value Y j) ||
    let q:=row (value choice j)
    decide (q.length ≤ j ∧ value Y (j-q.length) ≤ q.ceiling*scale ∧
      value Y j+q.length*scale ≥ value Y (j-q.length)+(theta-scale)*q.rises+q.errorUnits)

def valid (root : ℕ) (Y choice : Array ℕ) : Bool :=
  decide (Y.size=181 ∧ choice.size=181 ∧ root*scale ≤ value Y 0) &&
    (List.range 180).all (fun n=>step Y choice (n+1))

/-- Checked literal inequalities fill C9's existing natural Raw interface.
Only the scale/root/height fields identify the frame; no inequality is assumed. -/
theorem raw_of_checked (root : ℕ) (Y choice : Array ℕ) (h : valid root Y choice=true)
    {ι τ : Type*} (d : FP.Frame ι τ)
    (hU : d.U=scale) (hTheta : d.theta=theta) (hRoot : d.root=root)
    (hY : ∀ j,j ≤ 180 → d.Y j=value Y j) : FP.Raw 180 d rows := by
  have hv := Bool.and_eq_true_iff.mp h
  have hstart := (of_decide_eq_true hv.1).2.2
  have hall := List.all_eq_true.mp hv.2
  constructor
  · simpa only [hU,hRoot,hY 0 (by omega)] using hstart
  · intro j hj hM
    have hn : j-1∈List.range 180 := List.mem_range.mpr (by omega)
    have hs := hall (j-1) hn
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hs
    unfold step at hs
    rcases Bool.or_eq_true_iff.mp hs with he | hw
    · left
      have hh := of_decide_eq_true he
      simpa only [hTheta,hU,hY j hM,hY (j-1) (by omega)] using hh
    · right
      have hh := of_decide_eq_true hw
      have hprev := hY (j-(row (value choice j)).length) (by omega)
      refine ⟨row (value choice j),row_mem _,hh.1,?_,?_⟩
      · simpa only [hU,hprev] using hh.2.1
      · simpa only [hTheta,hU,hY j hM,hprev] using hh.2.2

theorem real_raw_of_checked (root : ℕ) (Y choice : Array ℕ) (h : valid root Y choice=true)
    {ι τ : Type*} (d : FP.Frame ι τ)
    (hU : d.U=scale) (hTheta : d.theta=theta) (hRoot : d.root=root)
    (hY : ∀ j,j ≤ 180 → d.Y j=value Y j) :
    RawCertificate 180 d.real (rows.map (fun q=>q.real d.U)) :=
  FixedPoint.raw_sound 180 d rows (raw_of_checked root Y choice h d hU hTheta hRoot hY)

#print axioms raw_of_checked
#print axioms real_raw_of_checked
end CollatzConjecture.Minima181RawCore
