import Collatz.Community.Ledger.Axis36ReturnPrice
import Collatz.Community.Ledger.Row314ShieldOwnOneFee

namespace CollatzConjecture.Row314EvenGradeSeed

open Row314CommonRank (parent Paid Below)
open Row314PositiveSeedNeighborhoods (Ready)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CostedPointed (K)
open Row314SeedLapDescent (buyer helper)
open Row314OwnOneFullGradeTable (grades grade)
open ThreeLowPairRank (Q)
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private actual_even from Collatz.Community.Ledger.Axis36ShortReturn
open private bounds rate from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private loop_of_cycle from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

def atPrice (x : ℕ) : ℕ := grade (((x%419904)-82)/576)

def laps : ℕ → ℕ
  | 1 => 1101
  | 2 => 1178
  | 3 => 1255
  | 4 => 1333
  | 5 => 1410
  | 6 => 1487
  | 7 => 1564
  | _ => 1641

theorem histogram :
    (List.range 8).map (fun i => (grades.toList.filter (fun g => g == i+1)).length) =
      [508,67,67,11,1,71,3,1] := by decide +kernel

theorem grade_bounds (q : ℕ) : 0 < grade q ∧ grade q ≤ 8 := by
  have all : ∀ i : Fin 729, grades.getD i.val 0 ≤ 8 := by decide +kernel
  exact ⟨Row314OwnOneFullGradeTable.positive q, all ⟨q%729,Nat.mod_lt _ (by decide)⟩⟩

def GoodLap (g r : ℕ) : Prop :=
  6 ≤ r ∧ K*2^(96+32*g)*(3^r+1) ≤ 4^r ∧
    4^(r-1) < K*2^(96+32*g)*(3^(r-1)+1)

instance (g r : ℕ) : Decidable (GoodLap g r) := by unfold GoodLap; infer_instance

theorem least_gaps : ∀ n : Fin 8, GoodLap (n.val+1) (laps (n.val+1)) := by decide +kernel

theorem choice (x : ℕ) : GoodLap (atPrice x) (laps (atPrice x)) := by
  let g := atPrice x
  have pos : 0 < g := (grade_bounds _).1
  have cap : g ≤ 8 := (grade_bounds _).2
  let n : Fin 8 := ⟨g-1,by omega⟩
  have eq : n.val+1 = g := by dsimp [n]; omega
  have hit := least_gaps n
  rw [eq] at hit
  exact hit

private theorem on_caller {a j : ℕ} (even : a%2=0) (pos : 0 < j) (n : ℕ) :
    parent (a+2^j*n)%576=82 := by
  have divides : 2 ∣ (2:ℕ)^j := pow_dvd_pow 2 (show 1 ≤ j by omega)
  obtain ⟨b,hb⟩ := divides
  unfold parent
  rw [hb,Nat.mul_assoc 2 b n]
  omega

theorem helper_grade {a j r : ℕ} (pos : 0 < j) (six : 6 ≤ r) (t : ℕ) :
    atPrice (parent (helper a j r t)) = atPrice (parent a) := by
  have two : 2 ∣ (2:ℕ)^j := pow_dvd_pow 2 (show 1 ≤ j by omega)
  have nine : 729 ∣ (3:ℕ)^r := pow_dvd_pow 3 six
  obtain ⟨d,hd⟩ := two
  obtain ⟨e,he⟩ := nine
  unfold atPrice
  rw [(forms a j r t).1,hd,he,
      show (729*e)*(288*(2*d)*t)=419904*(e*d*t) by ring]
  rw [show (parent a+419904*(e*d*t))%419904 = parent a%419904 by omega]

/-- The literal own-one fee may be the shield floor or the old grade tariff.
Both marked and unmarked choices of the terminal multiplier are bounded. -/
theorem original_cap {x : ℕ} (one : x%576=82) :
    rate x ≤ K*2^(96+32*atPrice x) := by
  have capfee : Row314TwoFamilyIndependentPointed.fee x ≤ 2^(96+32*atPrice x) := by
    rw [Row314ShieldOwnOneFee.original x one]
    unfold Row314ShieldOwnOneFee.rate
    by_cases covered : Row314ShieldOriginalLookup.check x = true
    · rw [if_pos covered]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [if_neg covered]
      have bound : grade (((x%419904)-82)/576) ≤ 15 :=
        (grade_bounds _).2.trans (by decide)
      rw [Nat.min_eq_right bound]
      exact le_rfl
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact Nat.mul_pos (Nat.succ_pos _) (by positivity)
  · exact Nat.mul_le_mul_left _ capfee

theorem global_cap {x : ℕ} (one : x%576=82) : rate x ≤ K*2^352 := by
  apply (original_cap one).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have gr : atPrice x ≤ 8 := (grade_bounds _).2
  omega

private theorem paid_at {a j r t : ℕ} (even : a%2=0) (pos : 0 < j)
    (ready : Ready a j) (size : parent a ≤ 288*2^j) (six : 6 ≤ r) (nt : 0 < t)
    (gap : K*2^(96+32*atPrice (parent a))*(3^r+1) ≤ 4^r) :
    Paid weight (buyer a j r t) := by
  have hc : parent (helper a j r t)%576=82 := on_caller even pos (3^r*t)
  have hb : parent (buyer a j r t)%576=82 :=
    on_caller even (show 0 < j+2*r by omega) t
  have helperCap := original_cap hc
  rw [helper_grade pos six t] at helperCap
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2) r t weight
  rw [actual_even hc,actual_even hb]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ helperCap)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (bounds _).1)
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  let R := K*2^(96+32*atPrice (parent a))
  have hd : parent a ≤ D := size.trans (Nat.le_mul_of_pos_right _ nt)
  have hp : 0 < parent a := by unfold parent; omega
  change R*(parent a+3^r*D) < 1*(parent a+4^r*D)
  calc
    R*(parent a+3^r*D) ≤ R*(D+3^r*D) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _)
    _ = (R*(3^r+1))*D := by ring
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ gap
    _ < 1*(parent a+4^r*D) := by rw [one_mul]; omega

private theorem funded_at {a j r : ℕ} (even : a%2=0) (pos : 0 < j)
    (ready : Ready a j) (size : parent a ≤ 288*2^j) (six : 6 ≤ r)
    (gap : K*2^(96+32*atPrice (parent a))*(3^r+1) ≤ 4^r) (t : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below weight P (parent (buyer a j r t))) : Q P (parent (buyer a j r t)) := by
  rcases Nat.eq_zero_or_pos t with ht|nt
  · subst t
    simpa [buyer] using Row314PositiveSeedNeighborhoods.centre ready inv
  · exact Row314CommonRank.pay inv (paid_at even pos ready size six nt gap) below

/-- Whole pure binary progression at its own actual grade, including the centre. -/
theorem original {a j : ℕ} (even : a%2=0) (pos : 0 < j) (ready : Ready a j)
    (size : parent a ≤ 288*2^j) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below weight P (parent (buyer a j (laps (atPrice (parent a))) t))) :
    Q P (parent (buyer a j (laps (atPrice (parent a))) t)) :=
  funded_at even pos ready size (choice _).1 (choice _).2.1 t inv below

theorem original1641 {a j : ℕ} (even : a%2=0) (pos : 0 < j) (ready : Ready a j)
    (size : parent a ≤ 288*2^j) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below weight P (parent (buyer a j 1641 t))) :
    Q P (parent (buyer a j 1641 t)) := by
  refine funded_at even pos ready size (by decide : 6 ≤ 1641) ?_ t inv below
  apply le_trans _ (show K*2^352*(3^1641+1) ≤ 4^1641 by decide +kernel)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have g : atPrice (parent a) ≤ 8 := (grade_bounds _).2
  omega

theorem ready178 : Ready 178 37 := by decide +kernel
theorem grade178 : atPrice (parent 178) = 1 := by decide +kernel

/-- First protected grade. Both original heads reach 2 at clock 37. -/
theorem centre178 (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below weight P (parent (178+2^2239*t))) :
    Q P (parent (178+2^2239*t)) := by
  have hit := original (a:=178) (j:=37) (by decide) (by decide) ready178
      (by decide +kernel) t inv
  rw [grade178] at hit
  exact hit below

theorem ready194 : Ready 194 61 := by decide +kernel
theorem grade194 : atPrice (parent 194) = 8 := by decide +kernel

#print axioms histogram
#print axioms grade_bounds
#print axioms least_gaps
#print axioms helper_grade
#print axioms original_cap
#print axioms global_cap
#print axioms original
#print axioms original1641
#print axioms ready178
#print axioms grade178
#print axioms centre178
#print axioms ready194
#print axioms grade194
end CollatzConjecture.Row314EvenGradeSeed
