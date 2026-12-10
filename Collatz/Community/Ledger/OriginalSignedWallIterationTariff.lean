import Collatz.Community.Ledger.OriginalSignedWallIteration
import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # Exact full-tariff threshold for a composite signed-wall return

The centered balance prices a whole run at its original input. The first
step forces every subsequent endpoint above five billion, so the additive
constant in the centered coordinate cannot move the cutoff by a step.
-/
namespace CollatzConjecture.OriginalSignedWallIterationTariff

open OriginalSignedWallIteration (A Q Edge Run centered)
open OriginalSinglePairReduction (Coupled Invariant upper)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)

abbrev tariff : ℕ := 9*196609

private theorem before {k : ℕ} (early : k≤530) : Q^k≤1750000*A^k := by
  obtain ⟨r,eqn⟩:=Nat.exists_eq_add_of_le early
  have scaled : A^r*Q^k≤A^r*(1750000*A^k) := calc
       A^r*Q^k ≤ Q^r*Q^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
       _ = Q^530 := by rw [←pow_add,eqn,Nat.add_comm r k]
       _ ≤ 1750000*A^530 := by decide +kernel
       _ = A^r*(1750000*A^k) := by rw [eqn,pow_add];ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

private theorem after {k : ℕ} (long : 531≤k) : tariff*A^k<Q^k := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le long
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (by decide +kernel : tariff*A^531<Q^531) (by positivity : 0<A^r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

/-- A nonempty legal run contracts faster than the unshifted geometric factor. -/
theorem geometric {k x y : ℕ} (run : Run k x y) (nonempty : 0<k) : Q^k*y<A^k*x := by
  have rates:=Nat.pow_lt_pow_left (by decide : A<Q) nonempty.ne'
  have sums : 7551629537*(Q^k*y)+1747985061190*Q^k =
      7551629537*(A^k*x)+1747985061190*A^k := calc
    _ = Q^k*centered y := by unfold centered;ring
    _ = A^k*centered x := run.balance
    _ = _ := by unfold centered;ring
  by_contra! bad
  have reversed:=Nat.mul_le_mul_left 7551629537 bad
  have bias:=Nat.mul_lt_mul_of_pos_left rates (by decide : 0<1747985061190)
  exact (ne_of_gt (add_lt_add_of_le_of_lt reversed bias)) sums

private theorem endpoint_or_start {k x y : ℕ} (run : Run k x y) : x=y ∨ 5306122234≤y := by
  induction run with
  | zero => exact .inl rfl
  | succ e tail ih =>
    rcases ih with rfl | bound
    · exact .inr (by have form:=e.shape.2;omega)
    · exact .inr bound

private theorem centered_floor {k x y : ℕ} (cap : k≤530) (floor : 5306122234≤y)
    (balance : A^k*centered x≤Q^k*centered y) : x<tariff*y := by
  have scaled : A^k*centered x≤A^k*(1750000*centered y) := calc
    _ ≤ Q^k*centered y := balance
    _ ≤ (1750000*A^k)*centered y := Nat.mul_le_mul_right _ (before cap)
    _ = _ := by ring
  have upper:=Nat.le_of_mul_le_mul_left scaled (by positivity)
  unfold centered at upper
  change x<1769481*y
  omega

/-- Below the cutoff, even the smallest possible positive endpoint on this
physical progression costs more than its input at the full tariff. -/
theorem early_full_cost {k x y : ℕ} (run : Run k x y) (early : k≤530) (pos : 0<x) :
    x<tariff*y := by
  rcases endpoint_or_start run with rfl | floor
  · change x<1769481*x;omega
  · exact centered_floor early floor run.balance.symm.le

private theorem pay_from_geometric {k x y : ℕ} (long : 531≤k) (bound : Q^k*y<A^k*x) :
    tariff*y<x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A^k)
  calc A^k*(tariff*y) = (tariff*A^k)*y := by ring
       _ ≤ Q^k*y := Nat.mul_le_mul_right _ (after long).le
       _ < _ := bound

/-- At and after the cutoff the entire endpoint tariff fits strictly inside
the original input. No intermediate membership or rank enters the comparison. -/
theorem full_cost {k x y : ℕ} (run : Run k x y) (long : 531≤k) : tariff*y<x := by
  exact pay_from_geometric long (geometric run (by omega))

theorem threshold {k x y : ℕ} (run : Run k x y) (pos : 0<x) :
    tariff*y<x ↔ 531≤k := by
  refine ⟨fun cheap=>?_,full_cost run⟩
  by_contra! early
  exact (not_lt_of_ge (early_full_cost run (by omega) pos).le) cheap

/-- Count the nonstationary first edge from the genuine original source as
one. It has the same contraction factor and a smaller positive intercept. -/
theorem first_threshold {k b x y : ℕ} (start : Q*x+3009986450758=A*(b+6))
    (run : Run k x y) (pos : 0<x) : tariff*y<b ↔ 531≤k+1 := by
  have form : Q*x+1360719009094=A*b := by
    rw [show 3009986450758=1360719009094+A*6 by decide +kernel,Nat.mul_add,←Nat.add_assoc] at start
    exact Nat.add_right_cancel start
  have decreases : Q*x<A*b := by
    rw [←form]
    exact Nat.lt_add_of_pos_right (by decide)
  have coeff : A*centered b≤Q*centered x := by
    calc A*centered b = 7551629537*(A*b)+A*1747985061190 := by unfold centered;ring
         _ = 7551629537*(Q*x)+(7551629537*1360719009094+A*1747985061190) := by rw [←form];ring
         _ ≤ 7551629537*(Q*x)+Q*1747985061190 := Nat.add_le_add_left (by decide +kernel) _
         _ = Q*centered x := by unfold centered;ring
  constructor
  · intro cheap
    by_contra! early
    rcases endpoint_or_start run with id | floor
    · rw [←id] at cheap
      have high : A*b < A*(tariff*x) := calc
        _ = Q*x+1360719009094 := form.symm
        _ ≤ (Q+1360719009094)*x := by
          rw [Nat.add_mul];exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
        _ < (A*tariff)*x := Nat.mul_lt_mul_of_pos_right (by decide +kernel) pos
        _ = _ := by ring
      exact (not_lt_of_ge (Nat.lt_of_mul_lt_mul_left high).le) cheap
    · have combined : A^(k+1)*centered b≤Q^(k+1)*centered y := calc
        _ = A^k*(A*centered b) := by rw [pow_succ];ring
        _ ≤ A^k*(Q*centered x) := Nat.mul_le_mul_left _ coeff
        _ = Q*(A^k*centered x) := by ring
        _ = _ := by rw [←run.balance,pow_succ];ring
      exact (not_lt_of_ge (centered_floor (by omega) floor combined).le) cheap
  · intro long
    have geom:=geometric run (by omega : 0<k)
    apply pay_from_geometric long
    calc Q^(k+1)*y=Q*(Q^k*y) := by rw [pow_succ];ring
         _ ≤ Q*(A^k*x) := Nat.mul_le_mul_left _ geom.le
         _ = A^k*(Q*x) := by ring
         _ < A^k*(A*b) := Nat.mul_lt_mul_of_pos_left decreases (by positivity)
         _ = _ := by rw [pow_succ];ring

/-- The full-tariff endpoint exists exactly when the centered source
has the required number of factors of three, including admission. -/
theorem full_endpoint_iff (x : ℕ) (pos : 0<x) :
    (∃ k y, Run k x y ∧ y%9=1 ∧ tariff*y<x) ↔ 12746≤OriginalSignedWallIteration.grade x := by
  constructor
  · rintro ⟨k,y,run,phase,fit⟩
    have steps:=(threshold run pos).mp fit
    have room:=OriginalSignedWallIteration.admitted_time.mp ⟨y,run,phase⟩
    omega
  · intro room
    obtain ⟨y,run,phase⟩:=OriginalSignedWallIteration.admitted_time.mpr
      (show 24*531+2≤OriginalSignedWallIteration.grade x from room)
    exact ⟨531,y,run,phase,full_cost run le_rfl⟩

/-- The nonstationary first payment saves one block of twenty-four ternary
factors when the full tariff is measured against its original source. -/
theorem first_endpoint_iff {b x : ℕ} (start : Q*x+3009986450758=A*(b+6)) (pos : 0<x) :
    (∃ k y, Run k x y ∧ y%9=1 ∧ tariff*y<b) ↔ 12722≤OriginalSignedWallIteration.grade x := by
  constructor
  · rintro ⟨k,y,run,phase,fit⟩
    have steps:=(first_threshold start run pos).mp fit
    have room:=OriginalSignedWallIteration.admitted_time.mp ⟨y,run,phase⟩
    omega
  · intro room
    obtain ⟨y,run,phase⟩:=OriginalSignedWallIteration.admitted_time.mpr
      (show 24*530+2≤OriginalSignedWallIteration.grade x from room)
    exact ⟨530,y,run,phase,(first_threshold start run pos).mpr le_rfl⟩

private theorem rank_bounds (x : ℕ) : x≤V x ∧ V x≤tariff*x := by
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> dsimp only [tariff] <;> omega

/-- The same cutoff guarantees a strict full-rank callback even for an
endpoint that has lost the sparse tariff. -/
theorem paid {k x y : ℕ} (run : Run k x y) (long : 531≤k) : V y<V x :=
  (rank_bounds y).2.trans_lt ((full_cost run long).trans_le (rank_bounds x).1)

/-- At an original sparse input the only earlier way for this particular
endpoint to improve the rank is its own sparse tariff. -/
theorem sparse_price_iff {k x y : ℕ} (run : Run k x y) (nonempty : 0<k) (sx : S x) :
    V y<V x ↔ S y ∨ 531≤k := by
  have geo:=geometric run nonempty
  have small : y<x := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right y (Nat.pow_le_pow_left (by decide : A≤Q) k)).trans_lt geo)
  have start : V x=x := TriplingOneFamilySparseRequests.rank_at_sparse sx
  by_cases sy : S y
  · have last : V y=y := TriplingOneFamilySparseRequests.rank_at_sparse sy
    simp [start,last,sy,small]
  · have last : V y=tariff*y := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right sy
    simpa only [start,last,sy,false_or] using (threshold run (by omega))

/-- Agreement at one admitted terminal pair proves the invariant-label
callback at the original rank. -/
theorem callback {k x y : ℕ} (run : Run k x y) (long : 531≤k) (admitted : y%9=1)
    (paths : Coupled x y) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P x) : P x ↔ P (upper x) :=
  (paths.agreement inv).mpr (below y (by omega) admitted (paid run long))

/-- The same callback from the genuine original source uses 530 repeated
edges after the first one. The endpoint can take its full nonsparse price. -/
theorem first_callback {k b x y : ℕ} (start : Q*x+3009986450758=A*(b+6))
    (pos : 0<x) (run : Run k x y) (long : 530≤k) (admitted : y%9=1)
    (first : Coupled b x) (rest : Coupled x y) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P b) : P b ↔ P (upper b) := by
  have cheap := (first_threshold start run pos).mpr (by omega)
  have paidEnd := (rank_bounds y).2.trans_lt (cheap.trans_le (rank_bounds b).1)
  exact ((first.trans rest).agreement inv).mpr (below y (by omega) admitted paidEnd)

#print axioms threshold
#print axioms first_threshold
#print axioms full_endpoint_iff
#print axioms first_endpoint_iff
#print axioms sparse_price_iff
#print axioms callback
#print axioms first_callback
end CollatzConjecture.OriginalSignedWallIterationTariff
