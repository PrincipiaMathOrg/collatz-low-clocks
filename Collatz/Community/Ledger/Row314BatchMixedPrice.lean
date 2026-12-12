import Collatz.Community.Ledger.Row314BatchFloorAllScales

namespace CollatzConjecture.Row314BatchMixedPrice

open Row314CommonRank (Below parent)
open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock K)
open Row314BatchFloorDoubling (M label)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem ceiling (extra : ℕ → Prop) (c : ℕ) : cost extra c ≤ K*stock c := by
  classical
  exact Row314OwnTwoLift.subset_weight_le Row314CostlyTerminalLift.admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) c

theorem physical (extra : ℕ → Prop) {b : ℕ} (one : b%576=82) : b ≤ cost extra b := by
  classical
  by_cases cheap : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra b
  · exact (show cost extra b=b from Row314CostlyTerminalLift.at_discount cheap).ge
  have eqn : cost extra b=K*stock b := Row314CostlyTerminalLift.at_retained cheap
  rw [eqn]
  exact ((Nat.le_mul_of_pos_left b (by decide : 0<2^30)).trans (oneLower b one)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- A mixed family may use its first Floor donor as the budget for a long chain
    between the donors' other arms. Its full bill is covered at the physical caller. -/
def Covered (b : ℕ) : Prop := ∃ c d v i j : ℕ,
  0<c ∧ c%9=1 ∧ 0<d ∧ d%9=1 ∧ 0<v ∧ K*stock c<b ∧ K*stock d<b ∧
  M*2^(max 75 (58+max i j))*v ≤ stock c ∧
  Meets b c ∧ Meets (9*b-1) d ∧
  Meets (9*c-1) (M*(2^i*v)-1) ∧ Meets (9*d-1) (M*(2^j*v)-1)

theorem pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (one : b%576=82) (hit : Covered b) (below : Below (cost extra) P b) : Q P b := by
  obtain ⟨c,d,v,i,j,cp,cm,dp,dm,vp,costC,costD,cash,enter,leave,portC,portD⟩ := hit
  have floor := physical extra one
  have qc := below c cp cm (((ceiling extra c).trans_lt costC).trans_le floor)
  have qd := below d dp dm (((ceiling extra d).trans_lt costD).trans_le floor)
  have sub : Below stock P c := by
    intro f hp hm lt
    exact below f hp hm (((ceiling extra f).trans_lt (Nat.mul_lt_mul_of_pos_left lt
      (show 0<K from Nat.succ_pos _))).trans (costC.trans_le floor))
  have walk (n : ℕ) (hn : n ≤ max i j) : label P v ↔ label P (2^n*v) := by
    apply Row314BatchFloorAllScales.stock_from_zero inv vp _ sub
    have exp : max 75 (58+n) ≤ max 75 (58+max i j) := by omega
    exact (Nat.mul_le_mul_right v (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_right (by decide : 0<2) exp))).trans cash
  exact (meet_labels inv enter).trans (qc.trans ((meet_labels inv portC).trans
    ((walk i (Nat.le_max_left _ _)).symm.trans ((walk j (Nat.le_max_right _ _)).trans
    ((meet_labels inv portD).symm.trans (qd.symm.trans (meet_labels inv leave).symm))))))

/-- This cut also applies when the height-one caller itself has unit price. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Covered (parent h)) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  rw [Row314BatchFloorAllScales.open_steps_iff]
  constructor
  · exact fun old h g cb np ns prev scale _ below => old h g cb np ns prev scale below
  intro rest h g cb np ns prev scale below
  by_cases hit : (parent h)%576=82 ∧ Covered (parent h)
  · exact pay invariant hit.1 hit.2 below
  exact rest h g cb np ns prev scale hit below

#print axioms pay
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchMixedPrice
