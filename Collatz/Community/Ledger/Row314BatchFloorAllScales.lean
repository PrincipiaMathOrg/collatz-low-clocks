import Collatz.Community.Ledger.Row314BatchFloorRay16

namespace CollatzConjecture.Row314BatchFloorAllScales

open Row314BatchFloorDoubling (M label seven ten seven_valid ten_valid normal)
open Row314BatchRetainedShield (stock)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314SmallerTransfers (Meets)
open private seven_stock ten_stock normal_value from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048

/-- At exponents 0 to 6 the two finite edge families connect all residues modulo 7.
    Beyond the base each edge from n-7 costs at most 2^(58+n) times the unit. -/
theorem connect (L : ℕ → Prop) (k : ℕ)
    (s : ∀ j, 65+j ≤ max 75 (58+k) → (L j ↔ L (j+7)))
    (t : ∀ j, 70+j ≤ max 75 (58+k) → (L j ↔ L (j+10))) : L 0 ↔ L k := by
  have cap := Nat.le_max_left 75 (58+k)
  have a7 : L 0 ↔ L 7 := s 0 (by omega)
  have a10 : L 0 ↔ L 10 := t 0 (by omega)
  have a14 := a7.trans (s 7 (by omega))
  have a4 := a14.trans (t 4 (by omega)).symm
  have a11 := a4.trans (s 4 (by omega))
  have a1 := a11.trans (t 1 (by omega)).symm
  have a8 := a1.trans (s 1 (by omega))
  have a15 := a8.trans (s 8 (by omega))
  have a5 := a15.trans (t 5 (by omega)).symm
  have a12 := a5.trans (s 5 (by omega))
  have a2 := a12.trans (t 2 (by omega)).symm
  have a3 := a10.trans (s 3 (by omega)).symm
  have a13 := a3.trans (t 3 (by omega))
  have a6 := a13.trans (s 6 (by omega)).symm
  have reach (n : ℕ) : n≤k → (L 0 ↔ L n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro le
      by_cases small : n<7
      · interval_cases n <;> first | rfl | assumption
      have high := Nat.le_max_right 75 (58+k)
      have step := s (n-7) (by omega)
      rw [show n-7+7=n by omega] at step
      exact (ih (n-7) (by omega) (by omega)).trans step
  exact reach k le_rfl

private theorem pay_gate {P : ℕ → Prop} {b z : ℕ} (f : Form) (below : Below stock P b)
    (pos : 0<f.constant) (base : f.constant%9=1) (flat : f.slope%9=0)
    (cheap : stock (value f z)=value f z) (size : value f z < stock b) : Q P (value f z) := by
  apply below (value f z) (Nat.add_pos_left pos _)
  · unfold value; rw [Nat.add_mod,Nat.mul_mod,base,flat]; simp
  rwa [cheap]

/-- Any positive unit is allowed; its own parity and factorization are unrestricted. -/
theorem stock_from_zero {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b v k : ℕ}
    (pos : 0<v) (budget : M*2^(max 75 (58+k))*v ≤ stock b) (below : Below stock P b) :
    label P v ↔ label P (2^k*v) := by
  have funds (r j : ℕ) (hr : r+j ≤ max 75 (58+k)) :
      (M*2^r)*(2^j*v) ≤ stock b := by
    calc (M*2^r)*(2^j*v) = M*2^(r+j)*v := by rw [pow_add]; ring
         _ ≤ _ := (Nat.mul_le_mul_right v (Nat.mul_le_mul_left M
           (Nat.pow_le_pow_right (by decide : 0<2) hr))).trans budget
  have joined := connect (fun i => label P (2^i*v)) k
  simp only [pow_zero,one_mul] at joined
  apply joined
  · intro j hr
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos j) pos))
    have limit := funds 65 j hr
    rw [hz] at limit
    have size : value seven.gate z < stock b := lt_of_lt_of_le
      (by change seven.gate.constant+(M*2^65)*z < (M*2^65)*(z+1)
          rw [Nat.mul_succ,Nat.add_comm seven.gate.constant]
          exact Nat.add_lt_add_left (by decide +kernel) _) limit
    have ok := pay_gate seven.gate below (by decide) (by decide) (by decide) (seven_stock z) size
    have eq := seven.sound seven_valid inv z ok
    rw [pow_add,hz,show 2^j*2^7*v=2^7*(2^j*v) by ring,hz]
    exact eq
  · intro j hr
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos j) pos))
    have limit := funds 70 j hr
    rw [hz] at limit
    have size : value ten.gate z < stock b := lt_of_lt_of_le
      (by change ten.gate.constant+(M*2^70)*z < (M*2^70)*(z+1)
          rw [Nat.mul_succ,Nat.add_comm ten.gate.constant]
          exact Nat.add_lt_add_left (by decide +kernel) _) limit
    have ok := pay_gate ten.gate below (by decide) (by decide) (by decide) (ten_stock z) size
    have eq := ten.sound ten_valid inv z ok
    rw [pow_add,hz,show 2^j*2^10*v=2^10*(2^j*v) by ring,hz]
    exact eq

def Covered (b : ℕ) : Prop := ∃ v i j, 0<v ∧
    M*2^(max 75 (58+max i j))*v ≤ 2^30*b ∧
    Meets b (M*(2^i*v)-1) ∧ Meets (9*b-1) (M*(2^j*v)-1)

theorem pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b m r : ℕ}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : b%m=r) (one : b%576=82)
    (hit : Covered b) (below : Below (Row314BatchShieldCrossed.cost extra) P b) : Q P b := by
  obtain ⟨v,i,j,hv,budget,lo,hi⟩ := hit
  have old := Row314BatchShieldCrossed.stock_below reg addr below
  have join (n : ℕ) (hn : n ≤ max i j) : label P v ↔ label P (2^n*v) := by
    apply stock_from_zero inv hv _ old
    have exp : max 75 (58+n) ≤ max 75 (58+max i j) := by omega
    exact ((Nat.mul_le_mul_right v (Nat.mul_le_mul_left M (Nat.pow_le_pow_right
      (by decide : 0<2) exp))).trans budget).trans (oneLower b one)
  exact (meet_labels inv lo).trans ((join i (Nat.le_max_left _ _)).symm.trans
    ((join j (Nat.le_max_right _ _)).trans (meet_labels inv hi).symm))

/-- On this Shield ray, the smaller normalized parameter is z+1 itself. -/
abbrev stride : ℕ := M*2^76
def caller : Form := ⟨stride-10775537514350,stride⟩
private theorem lower_port : endpoint caller 132 = endpoint (normal M) 56 := by decide +kernel
private theorem upper_port : endpoint (upper caller) 113 = endpoint (normal (M*2^7)) 44 := by decide +kernel

theorem ray15 (z : ℕ) : Covered (value caller z) := by
  refine ⟨z+1,0,7,by omega,?_,?_,?_⟩
  · have s : M*2^75 ≤ 2^30*caller.slope := by decide
    have a : M*2^75 ≤ 2^30*caller.constant := by decide
    change M*2^75*(z+1) ≤ 2^30*value caller z
    calc M*2^75*(z+1) = M*2^75*z+M*2^75 := Nat.mul_succ _ _
         _ ≤ (2^30*caller.slope)*z+2^30*caller.constant := Nat.add_le_add (Nat.mul_le_mul_right z s) a
         _ = 2^30*value caller z := by unfold value; ring
  · refine ⟨132,56,?_⟩
    have eq := congrArg (fun f : Form => value f z) lower_port
    rw [←endpoint_value caller 132 z (by decide),←endpoint_value (normal M) 56 z (by decide),
      normal_value (by decide)] at eq
    simpa only [pow_zero,one_mul] using eq
  · refine ⟨113,44,?_⟩
    have eq := congrArg (fun f : Form => value f z) upper_port
    rw [←endpoint_value (upper caller) 113 z (by decide),←endpoint_value (normal (M*2^7)) 44 z (by decide),
      upper_value caller z (by decide),normal_value (by decide)] at eq
    simpa only [Nat.mul_assoc] using eq

private theorem residue {m r : ℕ} (base : caller.constant%m=r) (step : caller.slope%m=0) (z : ℕ) :
    value caller z%m=r := by
  unfold value; rw [Nat.add_mod,Nat.mul_mod,base,step]; simp [←base]

theorem ray15_pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (z : ℕ) :
    Below (Row314BatchShieldCrossed.cost extra) P (value caller z) → Q P (value caller z) :=
  pay (m:=262144) (r:=133266) inv (by decide) (residue (by decide) (by decide) z)
    (residue (by decide) (by decide) z) (ray15 z)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  rw [Row314BatchFloorRay16.open_steps_iff_remaining]
  constructor
  · exact fun old h g cb np ns prev _ below => old h g cb np ns prev below
  intro rest h g cb np ns prev below
  by_cases hit : (parent h)%576=82 ∧ Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r
  · obtain ⟨one,paid,m,r,reg,addr⟩ := hit
    exact pay invariant reg addr one paid below
  exact rest h g cb np ns prev hit below

#print axioms connect
#print axioms stock_from_zero
#print axioms pay
#print axioms ray15
#print axioms ray15_pay
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchFloorAllScales
