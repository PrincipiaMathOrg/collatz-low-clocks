import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

namespace CollatzConjecture.Row314SevenBudget
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314SharperInterval (Capped A posA Path)
open Row314CostedPointed (K)
open TriplingJoint224225Seven (Free rank marks)
open private from_rank from Collatz.Community.Ledger.Row314SharperInterval

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 8192

/-- The last inequality in the Seven tree check can be non-strict.
Every comparison used by the checked tree is still strictly cheaper. -/
theorem seven_closed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c n : ℕ} (low : Below rank P c) (np : 0<n) (room : 38*n ≤ rank c) :
    P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n np le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have fit : 38*(2+1*(x-2)) ≤ rank c := by
    rw [e]
    exact (Nat.mul_le_mul_left 38 bound).trans room
  obtain ⟨y,yp,lt,lab⟩ := TriplingChargedClassRank.gSafe_sound inv
    (TriplingChargedClassRank.prices marks) low TriplingJoint224225SevenInterval.cover
    2 1 (x-2) TriplingJoint224225SevenInterval.checked fit
  rw [e] at lt lab
  exact ⟨y,yp,by omega,lab⟩

/-- Minimize the cost of a disagreement at the Seven rank. Its base
simultaneously bounds all positive starts with label different from one. -/
theorem first_failure {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (np : 0<n) (bad : ¬(P n ↔ P 1)) :
    ∃ c, 0<c ∧ c%9=1 ∧ Free c ∧ Below rank P c ∧ ¬Q P c ∧
      ∀ y, 0<y → ¬(P y ↔ P 1) → c < 38*y := by
  classical
  have ex : ∃ k, ∃ c, 0<c ∧ c%9=1 ∧ rank c=k ∧ ¬Q P c := by
    by_contra none
    apply bad
    refine EvenCoverCert.invariant_of_low0 inv ?_ n np
    intro i
    by_contra fail
    exact none ⟨rank (10+288*i),10+288*i,by omega,by omega,rfl,fail⟩
  obtain ⟨c,cp,cu,eq,fail⟩ := Nat.find_spec ex
  have low : Below rank P c := by
    intro d dp du lt
    by_contra no
    exact Nat.find_min ex (lt.trans_eq eq) ⟨d,dp,du,rfl,no⟩
  have free : Free c := by
    by_contra banned
    exact fail (TriplingNineStackedThree.seven_charged inv cp banned low)
  refine ⟨c,cp,cu,free,low,fail,?_⟩
  intro y yp ne
  apply lt_of_not_ge
  intro le
  have e : rank c=c := TriplingChargedClassRank.rank_free free
  exact ne (seven_closed inv low yp (le.trans_eq e.symm))

theorem free_price {W : ℕ → ℕ} (capW : Capped W) {c : ℕ} (f : Free c) :
    W c ≤ A*c := by
  have h := TriplingNineStackedThree.rank_le_seven c
  have e : rank c=c := TriplingChargedClassRank.rank_free f
  rw [e] at h
  have base : TriplingNineStackedThree.rank c ≤ TriplingNineStackedThree.weight 5*1*c := by
    rw [Nat.mul_one]
    exact h
  simpa only [Nat.mul_one] using (from_rank capW c 1 base)

/-- A transfer to the absolute budget. The original price, including
all discounts, is kept on every comparison that is actually requested. -/
theorem interval {W : ℕ → ℕ} (capW : Capped W) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {B N : ℕ}
    (room : A*(38*N)≤B)
    (avail : ∀ c, 0<c → c%9=1 → W c<B → Q P c) :
    ∀ x, 0<x → x≤N → (P x ↔ P 1) := by
  intro x xp xn
  by_contra ne
  obtain ⟨c,cp,cu,f,_,fail,all⟩ := first_failure inv xp ne
  have small := (all x xp ne).trans_le (Nat.mul_le_mul_left 38 xn)
  exact fail (avail c cp cu (((free_price capW f).trans_lt
    (Nat.mul_lt_mul_of_pos_left small posA)).trans_le room))

def Touch (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ x y, Path W b b x ∧ Path W b (9*b-1) y ∧ 0<x ∧ 0<y ∧ A*(38*max x y)≤W b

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
    (miss : ¬Path W b b (9*b-1)) (room : A*(38*N)≤W b) :
    (∀ x, 0<x → x≤N → ¬Path W b b x) ∨ (∀ y, 0<y → y≤N → ¬Path W b (9*b-1) y) := by
  by_cases lo : ∃ x, 0<x ∧ x≤N ∧ Path W b b x
  · obtain ⟨x,xp,xn,l⟩ := lo
    exact Or.inr (fun y yp yn r => miss (connect capW ⟨x,y,l,r,xp,yp,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_le xn yn))).trans room⟩))
  exact Or.inl (fun x xp xn l => lo ⟨x,xp,xn,l⟩)

theorem constants :
    2^2113 < A ∧ A ≤ 2^2114 ∧ A*38 < 2^2119 ∧
    K*2^1759*2^30 < A*38 ∧ A*38 ≤ K*2^1760*2^30 := by decide +kernel

theorem improvement (N : ℕ) :
    A*(38*(5173*N)) ≤ A*(196609*N) :=
  Nat.mul_le_mul_left A (by omega)

/-- For an original retained buyer, the numerical cutoff only applies
to the two final vertices. Intermediate paths use the actual buyer price. -/
theorem retained {W : ℕ → ℕ} (capW : Capped W) {b x y : ℕ}
    (fee : K*(2^30*b)≤W b) (lo : Path W b b x) (hi : Path W b (9*b-1) y)
    (xp : 0<x) (yp : 0<y) (small : 2^1760*max x y≤b) : Path W b b (9*b-1) := by
  apply connect capW
  refine ⟨x,y,lo,hi,xp,yp,?_⟩
  calc
    _ = A*38*max x y := (Nat.mul_assoc ..).symm
    _ ≤ K*2^1760*2^30*max x y := Nat.mul_le_mul_right _ constants.2.2.2.2
    _ = K*(2^30*(2^1760*max x y)) := by ac_rfl
    _ ≤ K*(2^30*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ ≤ W b := fee

#print axioms seven_closed
#print axioms first_failure
#print axioms free_price
#print axioms interval
#print axioms connect
#print axioms misses
#print axioms constants
#print axioms improvement
#print axioms retained
end CollatzConjecture.Row314SevenBudget
