import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.NativeBottom1024

namespace CollatzConjecture.Row314ProtectedCoverRadius

open TriplingAffineRoute (value)
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (permit gSafe Prices)
open Row314CommonRank (Below)
open Row314SharperInterval (Capped A multiplier)
open Row314CostedPointed (K)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Forget the terminal tier only after applying its actual stacked rank. -/
abbrev bottomRate := K*multiplier*scale^4*
  (ThreeLowPairRank.step budget*ThreeLowPairRank.step budget*cap)

theorem stacked_price {W : ℕ → ℕ} (capW : Capped W) (c : ℕ) :
    W c ≤ bottomRate*TriplingNineStackedThree.rank c := by
  let s := ThreeLowPairRank.step budget
  have r303 : ThreeRow303Closed.weight c ≤ (s*s*cap)*TriplingNineStackedThree.rank c := by
    have h := Nat.mul_le_mul (factor_bound budget c) (cap_bound c)
    exact h.trans_eq (by simp only [s,Nat.mul_assoc])
  have r224 : Row224FourHeights.weight scale c ≤ scale^4*ThreeRow303Closed.weight c :=
    bound _ _ (fun w => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le w)) c
  apply (capW c).trans
  apply (Nat.mul_le_mul_left K (Nat.mul_le_mul_left multiplier
    (r224.trans (Nat.mul_le_mul_left _ r303)))).trans_eq
  simp only [bottomRate,s,Nat.mul_assoc]

/-- Transfer any accepted descent tree into the caller's actual Below. The synthetic
cut is used solely as a parameter of the published tree soundness theorem. -/
theorem of_cover {bl : List (ℕ × ℕ)} {F : ℕ} {tree : NCover}
    (accepted : gSafe bl F F tree 2 1 = true) {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b N : ℕ} (below : Below W P b)
    (fund : ∀ x k, permit bl x = true → value x k < F*N → W (value x k) < W b) :
    ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  let V : ℕ → ℕ := fun c => if W c < W b then 0 else F*N
  have atBuyer : V b = F*N := by simp [V]
  have price : Prices bl V := by
    intro x k ok
    by_cases h : value x k < F*N
    · simp [V,fund x k ok h]
    · have large := Nat.le_of_not_gt h
      dsimp only [V]
      split
      · exact Nat.zero_le _
      · exact large
  have allowed : TriplingAgreementBelowWith V P b := by
    intro c pos unit lt
    apply below c pos unit
    by_contra h
    rw [show V c = F*N by simp [V,h],atBuyer] at lt
    exact (lt_irrefl _ lt)
  intro n hn hlimit
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=N) ?_ n hn hlimit
  intro x hx hN
  have eqn : 2+1*(x-2)=x := by omega
  have room : F*(2+1*(x-2)) ≤ V b := by
    rw [eqn,atBuyer]
    exact Nat.mul_le_mul_left F hN
  obtain ⟨y,pos,smaller,label⟩ := TriplingChargedClassRank.gSafe_sound inv price allowed
    tree 2 1 (x-2) accepted room
  rw [eqn] at smaller label
  exact ⟨y,pos,Nat.lt_of_mul_lt_mul_left smaller,label⟩

theorem seven {W : ℕ → ℕ} (capW : Capped W) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b N : ℕ} (below : Below W P b)
    (room : A*(38*N-1) < W b) : ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  apply of_cover TriplingJoint224225SevenInterval.checked inv below
  intro x k ok small
  have sevenFree := TriplingChargedClassRank.permit_free ok k
  obtain ⟨h9,_,h28⟩ := TriplingJoint224225Seven.free_parts.mp sevenFree
  have free : TriplingNineStackedThree.Free (value x k) := ⟨h9,h28⟩
  have tier : TriplingNineStackedThree.rank (value x k) ≤
      TriplingNineStackedThree.weight 5 * value x k := by
    rw [TriplingNineStackedThree.rank,if_pos free]
    exact Nat.mul_le_mul_right _ (rank_cap _)
  have h := (stacked_price capW (value x k)).trans (Nat.mul_le_mul_left bottomRate tier)
  have regroup : bottomRate*(TriplingNineStackedThree.weight 5*value x k) = A*value x k := by
    simp only [bottomRate,A,Nat.mul_assoc]
  rw [regroup] at h
  exact (h.trans (Nat.mul_le_mul_left A (show value x k ≤ 38*N-1 by omega))).trans_lt room

theorem bottom {W : ℕ → ℕ} (capW : Capped W) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b N : ℕ} (below : Below W P b)
    (room : bottomRate*(1024*N-1) < W b) : ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  apply of_cover NativeBottom1024.accepted inv below
  intro x k ok small
  have hc := TriplingBottomNativeInterval.prices_blB x k ok
  exact ((stacked_price capW _).trans (Nat.mul_le_mul_left bottomRate
    (hc.trans (show value x k ≤ 1024*N-1 by omega)))).trans_lt room

/-- No guard, source profile, fee lookup, or computational callback at the original caller. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b N : ℕ}
    (below : Below Row314CrossedFloorBatchCriterion.weight P b)
    (room : bottomRate*(1024*N-1) < Row314CrossedFloorBatchCriterion.weight b) :
    ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) :=
  bottom Row314SharperInterval.old inv below room

#print axioms stacked_price
#print axioms of_cover
#print axioms seven
#print axioms bottom
#print axioms original
end CollatzConjecture.Row314ProtectedCoverRadius
