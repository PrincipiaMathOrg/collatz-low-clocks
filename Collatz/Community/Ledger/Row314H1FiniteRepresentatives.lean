import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314DyadicAnchor
import Mathlib.Data.Fintype.Fin

namespace CollatzConjecture.Row314H1FiniteRepresentatives

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

structure Row where
  residue : ℕ
  stride : ℕ
  lo : Form
  hi : Form
  leftClock : ℕ
  rightClock : ℕ

/-- Rows 0 to 25 correspond to the exact valuation of the post-six lower arm.
Row 26 is the single remaining dyadic progression. -/
def row : Fin 27 → Row := ![⟨0,2,⟨107,1458⟩,⟨935,13122⟩,6,6⟩,
  ⟨3,4,⟨1147,1458⟩,⟨10309,13122⟩,7,7⟩,
  ⟨1,8,⟨209,1458⟩,⟨1874,13122⟩,8,8⟩,
  ⟨5,16,⟨469,1458⟩,⟨8435,26244⟩,9,8⟩,
  ⟨13,32,⟨599,1458⟩,⟨21557,52488⟩,10,8⟩,
  ⟨61,64,⟨1393,1458⟩,⟨112826,118098⟩,11,11⟩,
  ⟨93,128,⟨1061,1458⟩,⟨171875,236196⟩,12,11⟩,
  ⟨157,256,⟨895,1458⟩,⟨289973,472392⟩,13,11⟩,
  ⟨29,512,⟨83,1458⟩,⟨60500,1062882⟩,14,14⟩,
  ⟨797,1024,⟨1135,1458⟩,⟨1654823,2125764⟩,15,14⟩,
  ⟨285,2048,⟨203,1458⟩,⟨591941,4251528⟩,16,14⟩,
  ⟨3357,4096,⟨1195,1458⟩,⟨7840388,9565938⟩,17,17⟩,
  ⟨1309,8192,⟨233,1458⟩,⟨3057419,19131876⟩,18,17⟩,
  ⟨5405,16384,⟨481,1458⟩,⟨12623357,38263752⟩,19,17⟩,
  ⟨13597,32768,⟨605,1458⟩,⟨35724638,86093442⟩,20,20⟩,
  ⟨29981,65536,⟨667,1458⟩,⟨78771359,172186884⟩,21,20⟩,
  ⟨128285,131072,⟨1427,1458⟩,⟨337051685,344373768⟩,22,20⟩,
  ⟨62749,262144,⟨349,1458⟩,⟨185472902,774840978⟩,23,23⟩,
  ⟨193821,524288,⟨539,1458⟩,⟨572893391,1549681956⟩,24,23⟩,
  ⟨980253,1048576,⟨1363,1458⟩,⟨2897416325,3099363912⟩,25,23⟩,
  ⟨455965,2097152,⟨317,1458⟩,⟨1516201166,6973568802⟩,26,26⟩,
  ⟨1504541,4194304,⟨523,1458⟩,⟨5002985567,13947137604⟩,27,26⟩,
  ⟨7795997,8388608,⟨1355,1458⟩,⟨25923691973,27894275208⟩,28,26⟩,
  ⟨3601693,16777216,⟨313,1458⟩,⟨13473623666,62762119218⟩,29,29⟩,
  ⟨11990301,33554432,⟨521,1458⟩,⟨44854683275,125524238436⟩,30,29⟩,
  ⟨28767517,67108864,⟨625,1458⟩,⟨107616802493,251048476872⟩,31,29⟩,
  ⟨62321949,67108864,⟨35897442706,38654705664⟩,⟨323076984353,347892350976⟩,0,0⟩]

def parameter (r : Row) (j : ℕ) := r.residue+r.stride*j
private def raw (r : Row) : Form := ⟨82+576*r.residue,576*r.stride⟩

private def ok (r : Row) : Prop :=
  2^r.leftClock ∣ (raw r).slope ∧ 2^r.rightClock ∣ (upper (raw r)).slope ∧
  endpoint (raw r) r.leftClock = endpoint r.lo 0 ∧
  endpoint (upper (raw r)) r.rightClock = endpoint r.hi 0

private instance (r : Row) : Decidable (ok r) := by unfold ok; infer_instance
private theorem checked (i : Fin 27) : ok (row i) := by
  fin_cases i <;> decide +kernel

/-- Exact original arms transported by ordinary iterations. -/
theorem normalized {P : ℕ → Prop} (inv : Inv P) (i : Fin 27) (j : ℕ) :
    Q P (parent (2*parameter (row i) j)) ↔
      (P (value (row i).lo j) ↔ P (value (row i).hi j)) := by
  obtain ⟨dl,dh,el,eh⟩ := checked i
  let r := row i
  have low := Row314DyadicAnchor.contact inv (raw r) r.lo r.leftClock 0 j dl (by simp) el
  have high := Row314DyadicAnchor.contact inv (upper (raw r)) r.hi r.rightClock 0 j dh (by simp) eh
  have b : parent (2*parameter r j) = value (raw r) j := by
    simp only [parent,parameter,value,raw]; ring
  have u : 9 * parent (2*parameter r j) - 1 = value (upper (raw r)) j := by
    rw [b]
    change 9*((82+576*r.residue)+(576*r.stride)*j)-1 =
      9*(82+576*r.residue)-1+(9*(576*r.stride))*j
    have distribute : 9*((82+576*r.residue)+(576*r.stride)*j) =
        9*(82+576*r.residue)+(9*(576*r.stride))*j := by ring
    rw [distribute]
    omega
  change (P (parent (2*parameter r j)) ↔ P (9*parent (2*parameter r j)-1)) ↔ _
  rw [u,b]
  exact ⟨fun h => low.symm.trans (h.trans high),fun h => low.trans (h.trans high.symm)⟩

private theorem partition (t : ℕ) : ∃ (i : Fin 27) (j : ℕ), t=parameter (row i) j := by
  have carry0 : t = 0 + 1*(t/1) := by omega
  by_cases h0 : (t/1)%2=0
  · refine ⟨0,t/2,?_⟩
    change t=0+2*(t/2)
    omega
  have carry1 : t=1+2*(t/2) := by omega
  clear h0 carry0
  by_cases h1 : (t/2)%2=1
  · refine ⟨1,t/4,?_⟩
    change t=3+4*(t/4)
    omega
  have carry2 : t=1+4*(t/4) := by omega
  clear h1 carry1
  by_cases h2 : (t/4)%2=0
  · refine ⟨2,t/8,?_⟩
    change t=1+8*(t/8)
    omega
  have carry3 : t=5+8*(t/8) := by omega
  clear h2 carry2
  by_cases h3 : (t/8)%2=0
  · refine ⟨3,t/16,?_⟩
    change t=5+16*(t/16)
    omega
  have carry4 : t=13+16*(t/16) := by omega
  clear h3 carry3
  by_cases h4 : (t/16)%2=0
  · refine ⟨4,t/32,?_⟩
    change t=13+32*(t/32)
    omega
  have carry5 : t=29+32*(t/32) := by omega
  clear h4 carry4
  by_cases h5 : (t/32)%2=1
  · refine ⟨5,t/64,?_⟩
    change t=61+64*(t/64)
    omega
  have carry6 : t=29+64*(t/64) := by omega
  clear h5 carry5
  by_cases h6 : (t/64)%2=1
  · refine ⟨6,t/128,?_⟩
    change t=93+128*(t/128)
    omega
  have carry7 : t=29+128*(t/128) := by omega
  clear h6 carry6
  by_cases h7 : (t/128)%2=1
  · refine ⟨7,t/256,?_⟩
    change t=157+256*(t/256)
    omega
  have carry8 : t=29+256*(t/256) := by omega
  clear h7 carry7
  by_cases h8 : (t/256)%2=0
  · refine ⟨8,t/512,?_⟩
    change t=29+512*(t/512)
    omega
  have carry9 : t=285+512*(t/512) := by omega
  clear h8 carry8
  by_cases h9 : (t/512)%2=1
  · refine ⟨9,t/1024,?_⟩
    change t=797+1024*(t/1024)
    omega
  have carry10 : t=285+1024*(t/1024) := by omega
  clear h9 carry9
  by_cases h10 : (t/1024)%2=0
  · refine ⟨10,t/2048,?_⟩
    change t=285+2048*(t/2048)
    omega
  have carry11 : t=1309+2048*(t/2048) := by omega
  clear h10 carry10
  by_cases h11 : (t/2048)%2=1
  · refine ⟨11,t/4096,?_⟩
    change t=3357+4096*(t/4096)
    omega
  have carry12 : t=1309+4096*(t/4096) := by omega
  clear h11 carry11
  by_cases h12 : (t/4096)%2=0
  · refine ⟨12,t/8192,?_⟩
    change t=1309+8192*(t/8192)
    omega
  have carry13 : t=5405+8192*(t/8192) := by omega
  clear h12 carry12
  by_cases h13 : (t/8192)%2=0
  · refine ⟨13,t/16384,?_⟩
    change t=5405+16384*(t/16384)
    omega
  have carry14 : t=13597+16384*(t/16384) := by omega
  clear h13 carry13
  by_cases h14 : (t/16384)%2=0
  · refine ⟨14,t/32768,?_⟩
    change t=13597+32768*(t/32768)
    omega
  have carry15 : t=29981+32768*(t/32768) := by omega
  clear h14 carry14
  by_cases h15 : (t/32768)%2=0
  · refine ⟨15,t/65536,?_⟩
    change t=29981+65536*(t/65536)
    omega
  have carry16 : t=62749+65536*(t/65536) := by omega
  clear h15 carry15
  by_cases h16 : (t/65536)%2=1
  · refine ⟨16,t/131072,?_⟩
    change t=128285+131072*(t/131072)
    omega
  have carry17 : t=62749+131072*(t/131072) := by omega
  clear h16 carry16
  by_cases h17 : (t/131072)%2=0
  · refine ⟨17,t/262144,?_⟩
    change t=62749+262144*(t/262144)
    omega
  have carry18 : t=193821+262144*(t/262144) := by omega
  clear h17 carry17
  by_cases h18 : (t/262144)%2=0
  · refine ⟨18,t/524288,?_⟩
    change t=193821+524288*(t/524288)
    omega
  have carry19 : t=455965+524288*(t/524288) := by omega
  clear h18 carry18
  by_cases h19 : (t/524288)%2=1
  · refine ⟨19,t/1048576,?_⟩
    change t=980253+1048576*(t/1048576)
    omega
  have carry20 : t=455965+1048576*(t/1048576) := by omega
  clear h19 carry19
  by_cases h20 : (t/1048576)%2=0
  · refine ⟨20,t/2097152,?_⟩
    change t=455965+2097152*(t/2097152)
    omega
  have carry21 : t=1504541+2097152*(t/2097152) := by omega
  clear h20 carry20
  by_cases h21 : (t/2097152)%2=0
  · refine ⟨21,t/4194304,?_⟩
    change t=1504541+4194304*(t/4194304)
    omega
  have carry22 : t=3601693+4194304*(t/4194304) := by omega
  clear h21 carry21
  by_cases h22 : (t/4194304)%2=1
  · refine ⟨22,t/8388608,?_⟩
    change t=7795997+8388608*(t/8388608)
    omega
  have carry23 : t=3601693+8388608*(t/8388608) := by omega
  clear h22 carry22
  by_cases h23 : (t/8388608)%2=0
  · refine ⟨23,t/16777216,?_⟩
    change t=3601693+16777216*(t/16777216)
    omega
  have carry24 : t=11990301+16777216*(t/16777216) := by omega
  clear h23 carry23
  by_cases h24 : (t/16777216)%2=0
  · refine ⟨24,t/33554432,?_⟩
    change t=11990301+33554432*(t/33554432)
    omega
  have carry25 : t=28767517+33554432*(t/33554432) := by omega
  clear h24 carry24
  by_cases h25 : (t/33554432)%2=0
  · refine ⟨25,t/67108864,?_⟩
    change t=28767517+67108864*(t/67108864)
    omega
  have carry26 : t=62321949+67108864*(t/67108864) := by omega
  clear h25 carry25
  refine ⟨26,t/67108864,?_⟩
  exact carry26

/-- Every predicate in the hypotheses is the one used at the original caller. -/
def Representatives (P : ℕ → Prop) : Prop :=
  ∀ (i : Fin 27) (j : ℕ), let h := 2*parameter (row i) j
    Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → Below weight P (parent h) →
    (P (value (row i).lo j) ↔ P (value (row i).hi j))

theorem remaining_iff {P : ℕ → Prop} (inv : Inv P) : Remaining P ↔ Representatives P := by
  constructor
  · intro all i j
    dsimp only
    intro guard cb un covered low
    exact (normalized inv i j).mp (all _ guard cb un covered low)
  · intro all h guard cb un covered low
    have own : parent h % 576 = 82 := cb.elim (fun h1 => h1.2.1) (fun h2 => h2.1.1)
    have even : h=2*(h/2) := by unfold parent at own; omega
    obtain ⟨i,j,eq⟩ := partition (h/2)
    have index : h=2*parameter (row i) j := even.trans (congrArg (fun n : ℕ => 2*n) eq)
    rw [index] at guard cb un covered low ⊢
    exact (normalized inv i j).mpr (all i j guard cb un covered low)

#print axioms normalized
#print axioms remaining_iff
end CollatzConjecture.Row314H1FiniteRepresentatives
