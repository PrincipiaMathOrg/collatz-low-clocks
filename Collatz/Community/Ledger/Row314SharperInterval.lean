import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.TriplingReceiverUnionGraph

namespace CollatzConjecture.Row314SharperInterval

open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open ThreeLowPairRank (Q)
open Row314CostedPointed (K)
open Row314CommonRank (Below parent)
open Relation
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

abbrev multiplier := Row314TariffBottom.ceiling Row314FootRank.high
abbrev A := K*multiplier*scale^4*
  (ThreeLowPairRank.step budget*ThreeLowPairRank.step budget*cap*TriplingNineStackedThree.weight 5)

/-- Sufficient for the interval argument, independent of any particular
selection of charged or discounted callers. -/
def Capped (W : ℕ → ℕ) : Prop :=
  ∀ x, W x ≤ K*(multiplier*Row224FourHeights.weight scale x)

theorem capped {fee F Keep Extra} (tar : Row314TariffBottom.Protected Row314FootRank.high fee)
    (pos : ∀ b, 0 < fee b) :
    Capped (Row314CostedPointed.weight Row314FootRank.high fee F Keep Extra) := by
  intro x
  classical
  refine (Row314OwnTwoLift.subset_weight_le
    (cheap:=Row314CostedPointed.Discounted Row314FootRank.high fee F Keep Extra)
    (L:=scale) (C:=multiplier) (K:=K) (fee:=fee) Row314CostlyTerminalLift.admissible
    (Nat.succ_pos _) (fun h _ => pos (parent h)) x).trans ?_
  exact Nat.mul_le_mul_left K (ThreeRow314Price.weight_le tar.bounded x)

theorem old : Capped Row314CrossedFloorBatchCriterion.weight := capped tariff positive

theorem arithmetic : 2^2113 < A ∧ A ≤ 2^2114 ∧ A*152 ≤ 2^2121 ∧ A*196609 ≤ 2^2131 := by
  decide +kernel

theorem posA : 0 < A := (Nat.two_pow_pos _).trans arithmetic.1

private theorem from_rank {W : ℕ → ℕ} (capW : Capped W) (x D : ℕ)
    (base : TriplingNineStackedThree.rank x ≤ TriplingNineStackedThree.weight 5*D*x) :
    W x ≤ A*D*x := by
  let s := ThreeLowPairRank.step budget
  let u := TriplingNineStackedThree.weight 5*D
  have oldRow : ThreeRow303Closed.weight x ≤ (s*s*cap*u)*x := by
    have h := Nat.mul_le_mul (factor_bound budget x) ((cap_bound x).trans (Nat.mul_le_mul_left _ base))
    exact h.trans_eq (by simp only [Nat.mul_assoc,s,u])
  have row224 : Row224FourHeights.weight scale x ≤ scale^4*ThreeRow303Closed.weight x :=
    bound _ _ (fun w => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le w)) x
  apply (capW x).trans
  apply (Nat.mul_le_mul_left K (Nat.mul_le_mul_left multiplier
    (row224.trans (Nat.mul_le_mul_left _ oldRow)))).trans_eq
  simp only [A,Nat.mul_assoc,s,u]

theorem global_price {W : ℕ → ℕ} (capW : Capped W) (x : ℕ) : W x ≤ 2^2121*x := by
  apply le_trans _ (Nat.mul_le_mul_right x arithmetic.2.2.1)
  apply from_rank capW
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.mul_le_mul_right x ((rank_cap x).trans (Nat.le_mul_of_pos_right _ (by decide : 0<152)))
  exact (Nat.mul_assoc ..).symm.le

theorem low_free (k : ℕ) : TriplingNineStackedThree.Free (10+288*k) := by
  constructor
  · intro c hc
    change c ∈ ([(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
      (288,262),(288,136),(576,172),(576,280)] : List (ℕ × ℕ)) at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  omega

/-- The even cover only asks for the row 10 mod 288, where the large
factor 152 in the global price can also be omitted. -/
theorem low_price {W : ℕ → ℕ} (capW : Capped W) (k : ℕ) : W (10+288*k) ≤ A*(10+288*k) := by
  rw [← Nat.mul_one A]
  apply from_rank capW
  rw [TriplingNineStackedThree.rank,ite_eq_left (low_free k),Nat.mul_one]
  exact Nat.mul_le_mul_right _ (rank_cap _)

theorem interval {W : ℕ → ℕ} (capW : Capped W) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {B N : ℕ} (room : A*(196609*N)≤B)
    (below : ∀ c, 0<c → c%9=1 → W c<B → Q P c) :
    ∀ x, 0<x → x≤N → (P x ↔ P 1) :=
  EvenCoverCert.invariant_below_of_low0 inv N (fun k h =>
    below _ (by omega) (by omega)
      (((low_price capW k).trans_lt (Nat.mul_lt_mul_of_pos_left h posA)).trans_le room))

abbrev Path (W : ℕ → ℕ) (b x y : ℕ) :=
  EqvGen (TriplingReceiverUnionGraph.Edge W b (fun _ => True)) x y

def Touch (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ x y, Path W b b x ∧ Path W b (9*b-1) y ∧ 0<x ∧ 0<y ∧ A*(196609*max x y)≤W b

theorem pay {W : ℕ → ℕ} (capW : Capped W) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ} (hit : Touch W b)
    (below : Below W P b) : Q P b := by
  obtain ⟨x,y,l,r,xp,yp,bound⟩ := hit
  have eq := interval capW inv bound below
  have top : TriplingReceiverUnionGraph.BelowOn W P b (fun _ => True) :=
    fun c _ => below c
  have left := TriplingReceiverUnionGraph.label_of_eqvGen inv top l
  have right := TriplingReceiverUnionGraph.label_of_eqvGen inv top r
  exact (left.trans (eq x xp (le_max_left ..))).trans (right.trans (eq y yp (le_max_right ..))).symm

theorem connect {W : ℕ → ℕ} (capW : Capped W) {b : ℕ} (hit : Touch W b) :
    Path W b b (9*b-1) := by
  apply (TriplingReceiverUnionGraph.uniform_iff_connected W b (fun _ => True)).mp
  exact fun P inv below => pay capW inv hit (fun c => below c trivial)

theorem misses {W : ℕ → ℕ} (capW : Capped W) {b N : ℕ}
    (miss : ¬Path W b b (9*b-1)) (room : A*(196609*N)≤W b) :
    (∀ x, 0<x → x≤N → ¬Path W b b x) ∨ (∀ y, 0<y → y≤N → ¬Path W b (9*b-1) y) := by
  by_cases lo : ∃ x, 0<x ∧ x≤N ∧ Path W b b x
  · obtain ⟨x,xp,xn,l⟩ := lo
    exact Or.inr (fun y yp yn r => miss (connect capW ⟨x,y,l,r,xp,yp,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_le xn yn))).trans room⟩))
  exact Or.inl (fun x xp xn l => lo ⟨x,xp,xn,l⟩)

theorem enlargement (N : ℕ) : A*(196609*(2^1982*N)) ≤ 2^4096*(196609*N) := by
  calc
    _ = A*2^1982*(196609*N) := by ac_rfl
    _ ≤ 2^2114*2^1982*(196609*N) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ arithmetic.2.1)
    _ = _ := by rw [←pow_add]

#print axioms capped
#print axioms old
#print axioms arithmetic
#print axioms global_price
#print axioms low_price
#print axioms interval
#print axioms pay
#print axioms connect
#print axioms misses
#print axioms enlargement
end CollatzConjecture.Row314SharperInterval
