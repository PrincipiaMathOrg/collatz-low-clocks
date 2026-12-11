import Collatz.Community.Ledger.ExactEvenGatePrice
import Collatz.Community.Ledger.HeightThreeOuterWallet
import Collatz.Community.Ledger.ScaledOuterTrajectories

namespace CollatzConjecture.ScaledOuterWallet
open Function Finset TriplingNineStackedThree EvenCoverActualParent EvenCoverParentDensity
open ExactEvenGatePrice (rate)
open HeightThreeOuterWallet (residual)
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private theorem orbit {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- An old successful helper can spend at any caller with enough scaled
room, regardless of the helper's own rank or row. -/
theorem spend {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {d B : ℕ}
    (paid : Accepted d=true) (room : d≤152*W B+1)
    (below : TriplingAgreementBelowWith W P B) : P d ↔ P (9*d-1) := by
  rcases Bool.or_eq_true_iff.mp paid with ready|hit
  · obtain ⟨j,_,ok⟩:=List.any_eq_true.mp ready
    obtain ⟨lp,rp,l,r⟩:=of_decide_eq_true ok
    have eq : CommonRankParentTail.budget=152*(rate*196609) := by
      calc _ = cost := by decide +kernel
           _ = _ := ExactEvenGatePrice.factor
    rw [eq] at l r
    have buy {x : ℕ} (pos : 0<x) (cash : 152*(rate*196609)*x<d) : P x ↔ P 1 := by
      apply wallet inv below pos
      intro k inside
      rw [ExactEvenGatePrice.price]
      have len:=Nat.mul_lt_mul_of_pos_left inside (show 0<rate by decide +kernel)
      rw [←Nat.mul_assoc] at len
      rw [Nat.mul_assoc 152] at cash
      have bound:=Nat.le_of_lt_succ (cash.trans_le room)
      exact len.trans_le (Nat.le_of_mul_le_mul_left bound (by decide : 0<152))
    exact ((orbit inv j d).trans (buy lp l)).trans ((orbit inv j (9*d-1)).trans (buy rp r)).symm
  obtain ⟨_,_,ok⟩:=List.any_eq_true.mp hit
  exact direct inv ok

/-- Uniform lower bound for all three bottom rows of the actual common
rank. It includes the exceptional height-39-or-higher 224 adjustment. -/
theorem floor {B : ℕ} (bot : Bottom B) : 60831*B≤ W B := by
  have rate0 : 81≤ residueMultiplier B := by
    unfold residueMultiplier weight224
    split_ifs <;> decide
  have rk : rank B=B := ThreeOriginalPrices.rank_bottom B bot
  have low : 81*B≤ residueRank B := by
    unfold residueRank
    rw [rk]
    exact Nat.mul_le_mul_right B rate0
  have ext : 81*B≤ ThreeExtendedSkipRank.W B := by
    unfold ThreeExtendedSkipRank.W
    split
    · rw [rk];omega
    split
    · rw [rk];omega
    exact low
  unfold W ThreeLow224RankWindow.W
  split
  · exact le_rfl
  split <;> omega

/-- With the expanded wallet, all well-priced or accepted even callbacks
are automatically available over an entire physical interval. -/
theorem funded {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B N : ℕ}
    (room : 196609*N≤152*W B+2) (below : TriplingAgreementBelowWith W P B)
    (holes : ∀ d∈residual B (196609*N), P d ↔ P (9*d-1))
    {x : ℕ} (pos : 0<x) (limit : x≤N) : P x ↔ P 1 := by
  apply EvenCoverCert.invariant_below_of_low0 inv N _ x pos limit
  intro k inside
  let d:=10+288*k
  change d<196609*N at inside
  change P d ↔ P (9*d-1)
  by_cases cheap : W d<W B
  · exact below d (by dsimp [d];omega) (by dsimp [d];omega) cheap
  by_cases paid : Accepted d=true
  · exact spend inv paid (by omega) below
  exact holes d (mem_filter.mpr ⟨mem_range.mpr inside,by dsimp [d];omega,by omega,paid⟩)

def outstanding (B : ℕ) := residual B (196609*ScaledOuterTrajectories.top B)

/-- At every bottom caller both full even intervals use one sparse list,
with only three or four positive ordinary steps required on the upper
arm. The lower arm stays at the caller. -/
theorem bottom {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (bot : Bottom B) (below : TriplingAgreementBelowWith W P B)
    (holes : ∀ d∈outstanding B, P d ↔ P (9*d-1)) : P B ↔ P (9*B-1) := by
  obtain ⟨pos,ordered,_,price⟩:=ScaledOuterTrajectories.compact bot
  have f:=floor bot
  have fit : 196609*ScaledOuterTrajectories.top B≤152*W B+2 := by omega
  have l:=funded inv fit below holes pos ordered
  have r:=funded inv fit below holes (pos.trans_le ordered) le_rfl
  exact l.trans ((orbit inv (ScaledOuterTrajectories.clock B) (9*B-1)).trans r).symm

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff≤196609*ScaledOuterTrajectories.top B) :
    (outstanding B).card^20≤ WholeParentPowerBlocks.constant*(196609*ScaledOuterTrajectories.top B)^19 :=
  HeightThreeOuterWallet.residual_count large

/-- The complete residue-agreement problem is equivalent to the new
bounded helper obligations at the common caller rank. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B →
        ∀ d∈outstanding B, P d ↔ P (9*d-1)) := by
  constructor
  · intro all B _ _ d hd
    obtain ⟨_,row,_,_⟩:=Finset.mem_filter.mp hd
    exact all d (by omega) (by omega)
  intro obligations
  apply (SeparateWalletCriterion.criterion inv).mpr
  have discharge (B : ℕ) (bot : Bottom B) (below : TriplingAgreementBelowWith W P B) :=
    bottom inv bot below (obligations B bot below)
  exact ⟨fun _ _ _ => discharge _ (Or.inl (by omega)),
    fun _ _ _ => discharge _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => discharge _ (Or.inr (Or.inr (by omega)))⟩

#print axioms spend
#print axioms floor
#print axioms funded
#print axioms bottom
#print axioms count
#print axioms criterion
end CollatzConjecture.ScaledOuterWallet
