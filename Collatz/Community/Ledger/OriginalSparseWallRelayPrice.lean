import Collatz.Community.Ledger.OriginalSparseWallTransfer

/-!
An affordable direct signed F1 lift arrives at least twenty-one grades
below the dyadic exponent of the original sparse parent. This compares
the actual height-six row-224 parent to the original sparse rank.
-/
namespace CollatzConjecture.OriginalSparseWallRelayPrice

open Function
open OneFamilyChainEndToEnd (V)
open OriginalSparseFirstFailure (Sparse)
open Profile214SameCofactorTariff (candidate signed_tower_exit)
open TriplingOneFamilySparseRequests (rank rank_at_sparse)
open TriplingSignedEvenBudget (evens_le of_signed_clock offset_le)

abbrev wallArm (z : ℕ) : ℕ := 1346 + 2187*z
abbrev wallParent (z : ℕ) : ℕ := 2836 + 4608*z

/-- The height-six row coordinates, its F1 bottom mass, and its parent. -/
theorem wall_coordinates (z : ℕ) :
    let n := 11 + 18*z
    let k := 9 + 16*z
    n%2=1 ∧ 56+72*k=2^6*n ∧ 81*n+7=(897+1458*z)+1 ∧
      wallParent z=244+288*k := by
  dsimp [wallParent]
  omega

theorem wall_linear (z : ℕ) : 243*wallParent z+4=512*wallArm z := by
  dsimp [wallParent, wallArm]
  omega

theorem wall_admission (z : ℕ) :
    0<wallParent z ∧ (wallParent z)%9=1 ∧ (wallParent z)%144=100 := by
  dsimp [wallParent]
  omega

theorem wall_rank (z : ℕ) : V (wallParent z)=1769481*wallParent z := by
  have nonsparse : ¬Sparse (wallParent z) := by
    intro inside
    have form := TriplingSparsePivotWallet.sparse_index inside
    change wallParent z=10+144*((wallParent z)/144) at form
    have residue := (wall_admission z).2.2
    omega
  unfold V rank
  exact ite_eq_right nonsparse

/-- If the physical F1 parent is affordable, both reindexed arms are
already grounded by the original source wallet. -/
theorem affordable_wall_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B z : ℕ} (sB : Sparse B) (below : TriplingAgreementBelowWith V P B)
    (paid : V (wallParent z)<V B) :
    (P (wallArm z) ↔ P 1) ∧ (P (3*wallArm z+2) ↔ P 1) := by
  have rankB : V B=B := rank_at_sparse sB
  rw [wall_rank,rankB] at paid
  have leftPos : 0<wallArm z := by dsimp [wallArm]; omega
  have rightPos : 0<3*wallArm z+2 := by omega
  have linear := wall_linear z
  have leftFee : 196609*wallArm z≤B := by omega
  have rightFee : 196609*(3*wallArm z+2)≤B := by omega
  exact ⟨OriginalSparseSourceWallet.label_of_sourceWallet hp sB below leftPos
      (OriginalSparseSourceWallet.sourceWallet_of_fee leftFee),
    OriginalSparseSourceWallet.label_of_sourceWallet hp sB below rightPos
      (OriginalSparseSourceWallet.sourceWallet_of_fee rightFee)⟩

/-- A full-clock signed lift ending in a tower with a ternary-unit
cofactor has the indicated minimum starting mass. -/
theorem lift_mass {a m p w l odds g q : ℕ}
    (wp : 0<w) (qp : 0<q) (unit : ¬ 3∣q)
    (room : l ≤ m) (positive : a<2^m*3^p*w)
    (cert : TriplingSignedClock a 1 l odds)
    (landing : shortcutStep^[m] (candidate m p w a)=3^g*q-1) :
    2^g*q≤candidate m p w a+1 := by
  let e := l-odds
  let j := p+odds+(m-l)
  have oddCount : odds≤l := by
    have ev := evens_le l a
    have eq := (of_signed_clock cert).2
    omega
  have balance : m+p=j+e := by
    dsimp [j,e]
    omega
  have replay : shortcutStep^[m] (candidate m p w a)=3^j*w-1 :=
    signed_tower_exit wp room positive cert
  have leftPos : 0<3^j*w := by positivity
  have rightPos : 0<3^g*q := by positivity
  have equal : 3^j*w=3^g*q := by omega
  have grade : j≤g := by
    by_contra! large
    have divides : (3:ℕ)^(g+1)∣3^j*w :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : g+1≤j)) _
    rw [equal, pow_succ] at divides
    exact unit (Nat.dvd_of_mul_dvd_mul_left (by positivity) divides)
  have factor : w=3^(g-j)*q := by
    have split : 3^g*q=3^j*(3^(g-j)*q) := by
      rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le grade]
    rw [split] at equal
    exact Nat.eq_of_mul_eq_mul_left (by positivity) equal
  have scale : 2^(e+g)*q≤2^m*3^p*w := calc
    2^(e+g)*q = 2^m*2^p*(2^(g-j)*q) := by
      rw [show e+g=m+p+(g-j) by omega, pow_add, pow_add]
      ring
    _ ≤ 2^m*3^p*(3^(g-j)*q) := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) p))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (g-j)))
    _ = 2^m*3^p*w := by rw [←factor]
  have aBound : a≤2^e := offset_le cert
  have remaining : 2^e*(2^g*q-1)≤candidate m p w a := by
    have massPos : 0<2^g*q := by positivity
    have split : 2^e*(2^g*q-1)+2^e=2^(e+g)*q := calc
      2^e*(2^g*q-1)+2^e = 2^e*((2^g*q-1)+1) := by rw [mul_add,mul_one]
      _ = 2^(e+g)*q := by
        rw [Nat.sub_add_cancel (show 1≤2^g*q by omega), pow_add]
        ring
    dsimp only [candidate]
    omega
  have base : 2^g*q-1≤2^e*(2^g*q-1) := by
    have powerPos : 0<(2:ℕ)^e := by positivity
    exact Nat.le_mul_of_pos_left _ powerPos
  omega

/-- The strict original sparse Below forces the endpoint of either
signed F1 arm below the target by the stated grade bound. -/
theorem affordable_grade {i d q z a m p w l odds g : ℕ}
    (phase : 17+243*i=2^d*q) (sB : Sparse (10+144*i))
    (paid : V (wallParent z)<V (10+144*i))
    (wp : 0<w) (room : l ≤ m) (positive : a<2^m*3^p*w)
    (cert : TriplingSignedClock a 1 l odds)
    (landing : shortcutStep^[m] (candidate m p w a)=3^g*q-1)
    (arm : candidate m p w a=wallArm z ∨ candidate m p w a=3*wallArm z+2) :
    g+21≤d := by
  have qp : 0<q := by
    by_contra! zero
    simp [show q=0 by omega] at phase
  have unit : ¬ 3∣q := by
    rintro ⟨r,eq⟩
    rw [eq,show 2^d*(3*r)=3*(2^d*r) by ring] at phase
    omega
  have lower := lift_mass wp qp unit room positive cert landing
  have size : candidate m p w a+1≤3*wallArm z+3 := by rcases arm with h|h <;> omega
  have linear := wall_linear z
  have minParent : 1548≤wallParent z := by dsimp [wallParent]; omega
  have massPrice : 512*(2^g*q)≤730*wallParent z := by omega
  have rankB : V (10+144*i)=10+144*i := rank_at_sparse sB
  rw [wall_rank,rankB] at paid
  have bound : 27*1769481*wallParent z<16*(2^d*q) := by omega
  have scaled : 16*730*(2^20*(2^g*q))<16*730*(2^d*q) := by omega
  have strict := Nat.lt_of_mul_lt_mul_left scaled
  rw [←Nat.mul_assoc,←pow_add,add_comm 20 g] at strict
  have powers := Nat.lt_of_mul_lt_mul_right strict
  have grade := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp powers
  omega

/-- Neither arm can be purchased directly when it lands at the
original lower-tower grade. -/
theorem target_unaffordable {i d q z a m p w l odds : ℕ}
    (phase : 17+243*i=2^d*q) (sB : Sparse (10+144*i))
    (wp : 0<w) (room : l ≤ m) (positive : a<2^m*3^p*w)
    (cert : TriplingSignedClock a 1 l odds)
    (landing : shortcutStep^[m] (candidate m p w a)=3^(d+2)*q-1)
    (arm : candidate m p w a=wallArm z ∨ candidate m p w a=3*wallArm z+2) :
    ¬ V (wallParent z)<V (10+144*i) := by
  intro paid
  have impossible := affordable_grade phase sB paid wp room positive cert landing arm
  omega

#print axioms wall_coordinates
#print axioms wall_linear
#print axioms wall_admission
#print axioms wall_rank
#print axioms affordable_wall_labels
#print axioms lift_mass
#print axioms affordable_grade
#print axioms target_unaffordable

end CollatzConjecture.OriginalSparseWallRelayPrice
