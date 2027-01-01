import Collatz.Community.Ledger.Row314WeightedRepresentatives
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314CoupledMinima
open Row314CrossedFloorBatchCriterion (weight Remaining)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open Row314CommonRank (Below)
open Row314JointPhysicalCharges (Unread)
open private complete from Collatz.Community.Ledger.Row314WeightedRepresentatives

def Fails (b : ℕ) := 0 < b ∧ b%9=1 ∧ ¬Q ReachesOne b

structure Minimum (cost : ℕ → ℕ) (b : ℕ) : Prop where
  fail : Fails b
  best : ∀ c, Fails c → cost b ≤ cost c

private theorem choose_min (cost : ℕ → ℕ) (ex : ∃ b, Fails b) : ∃ b, Minimum cost b := by
  classical
  let AtCost (z : ℕ) := ∃ b, Fails b ∧ cost b=z
  obtain ⟨a,bad⟩ := ex
  have someCost : ∃ z, AtCost z := ⟨_,a,bad,rfl⟩
  obtain ⟨b,fail,eqn⟩ := Nat.find_spec someCost
  exact ⟨b,fail,fun c hc => eqn ▸ Nat.find_min' someCost ⟨c,hc,rfl⟩⟩

theorem below {cost : ℕ → ℕ} {b : ℕ} (m : Minimum cost b) :
    TriplingAgreementBelowWith cost ReachesOne b := by
  intro c pc ac price
  by_contra no
  exact (Nat.not_le_of_lt price) (m.best c ⟨pc,ac,no⟩)

theorem three_active {b : ℕ} (m : Minimum weight b) : Row314CriticalTransfer.Active weight b :=
  ⟨⟨m.fail.1,m.fail.2.1⟩,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
    below m,m.fail.2.2⟩

private theorem supported {s : ℕ} (m : Minimum V s) : S s := by
  by_contra off
  have hi : V s=9*196609*s := by unfold V TriplingOneFamilySparseRequests.rank; exact ite_eq_right off
  have paid (d : ℕ) (p : 0<d) (h : S d) (lt : d<V s) : Q ReachesOne d := by
    apply below m d p
    · have := TriplingOneFamilySparseRequests.sparse_profile h; omega
    · rwa [show V d=d from TriplingOneFamilySparseRequests.rank_at_sparse h]
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have pos := m.fail.1
  have l := OriginalSparseFirstFailure.paid_of_earlier inv paid pos (by omega : 196609*s≤V s)
  have u := OriginalSparseFirstFailure.paid_of_earlier inv paid
    (by omega : 0<9*s-1) (by omega : 196609*(9*s-1)≤V s)
  exact m.fail.2.2 (l.trans u.symm)

/-- The two buyers are chosen independently over the same actual rooted disagreements. -/
structure Pair (x s : ℕ) : Prop where
  three : Minimum weight x
  sparse : Minimum V s
  raw : Row314CriticalOriginal.Two weight x
  live : S s
  fourth : Residual4 s
  physical : V s=s
  foreign : V x=1769481*x
  strictThree : weight x < weight s
  strictSparse : s < V x
  avoids : ∀ A, OneFamilyResidual.StepOn A → ¬A s

theorem witnesses {n : ℕ} (pos : 0<n) (missing : ¬ReachesOne n) : ∃ x s, Pair x s := by
  obtain ⟨b,first⟩ := Row314WeightedRepresentatives.exists_first 1 pos missing
  have seed : ∃ b, Fails b := ⟨b,first.pos,first.adm,first.fail⟩
  obtain ⟨x,mx⟩ := choose_min weight seed
  obtain ⟨s,ms⟩ := choose_min V seed
  have live := supported ms
  have ph : V s=s := TriplingOneFamilySparseRequests.rank_at_sparse live
  have act := three_active mx
  have raw := Row314CriticalOriginal.two_original act
  have off : ¬S x := by
    intro hit
    have phase := TriplingOneFamilySparseRequests.sparse_profile hit
    have other := raw.1
    omega
  have foreign : V x=1769481*x := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right off
  have sprofile := TriplingOneFamilySparseRequests.sparse_profile live
  have avoids (A : ℕ → Prop) (solved : OneFamilyResidual.StepOn A) : ¬A s :=
    fun seen => ms.fail.2.2 (solved ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      s ms.fail.1 live seen (below ms))
  have r4 : Residual4 s := by
    by_contra off
    exact avoids _ TriplingFullHorizonResidual.outside_r4_step off
  have strictThree : weight x < weight s := by
    by_contra! reverse
    have also : Minimum weight s := ⟨ms.fail,fun c h => reverse.trans (mx.best c h)⟩
    have diff := (Row314CriticalOriginal.two_original (three_active also)).1
    omega
  have weak := ms.best x mx.fail
  have ss := ms.fail.2.1
  exact ⟨x,s,mx,ms,raw,live,r4,ph,foreign,strictThree,by omega,avoids⟩

/-- Exact value of every weighted minimum, even for the ratio matching the two prices. -/
theorem all_weights {x s c : ℕ} (p : Pair x s) (h : Fails c) (A D : ℕ) :
    min (A*weight x) (D*s) ≤ min (A*weight c) (D*V c) := by
  apply min_le_min (Nat.mul_le_mul_left A (p.three.best c h))
  exact Nat.mul_le_mul_left D (p.physical ▸ p.sparse.best c h)

/-- The certified interval uses the actual least Sparse price, independent of the Three price. -/
theorem interval {x s n : ℕ} (p : Pair x s) (pos : 0<n) (cash : 196609*n ≤ s) : ReachesOne n := by
  by_contra miss
  obtain ⟨b,pb,sb,_,lt,_,bad,_⟩ := OneFamilySparseLocalizedFailure.localized_of_missing_through
    (Z:=n) ⟨n,pos,le_rfl,miss⟩
  have admissible := TriplingOneFamilySparseRequests.sparse_profile sb
  exact (Nat.not_le_of_lt (lt.trans_le cash)) (p.physical ▸ p.sparse.best b ⟨pb,by omega,bad⟩)

private theorem upper {b : ℕ} (pos : 0<b) : ReachesOne (4*b-1) ↔ ReachesOne (9*b-1) := by
  have first : shortcutStep (4*b-1)=6*b-1 := by
    rw [shortcutStep,ite_eq_right (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  have second : shortcutStep (6*b-1)=9*b-1 := by
    rw [shortcutStep,ite_eq_right (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  exact (first ▸ inv (4*b-1)).trans (second ▸ inv (6*b-1))

theorem sparse_cap {x s : ℕ} (p : Pair x s) : s < 196609*(4*x-1) := by
  have pos := p.three.fail.1
  by_contra! enough
  have l := interval p pos (by omega : 196609*x ≤ s)
  have u := (upper pos).mp (interval p (by omega : 0<4*x-1) enough)
  exact p.three.fail.2.2 ⟨fun _ => u,fun _ => l⟩

theorem original_interfaces (rules : ∀ x s, Pair x s → False) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply complete
  intro n pos
  by_contra miss
  obtain ⟨x,s,p⟩ := witnesses pos miss
  exact rules x s p

/-- At a given pair it suffices to pay either comparison with its own hypotheses. -/
theorem either_port (pay : ∀ x s, Pair x s → Q ReachesOne x ∨ Q ReachesOne s) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply original_interfaces
  intro x s p
  exact (pay x s p).elim p.three.fail.2.2 p.sparse.fail.2.2

/-- Original Sparse Below is available at s along with every Three comparison
strictly below the actual minimum Three price. -/
theorem sparse_only_of_cap {M : ℕ} (cap : ∀ x s, Pair x s → s ≤ M*weight x)
    (left : Row314WeightedRepresentatives.Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply original_interfaces
  intro x s p
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have unread : Unread s := by
    constructor
    · intro flag
      obtain ⟨l,u⟩ := HeightOneSparseSixCharge.payment inv flag (below p.sparse)
      exact p.sparse.fail.2.2 (l.trans u.symm)
    · intro flag
      obtain ⟨l,u⟩ := OneFamilySparseBinaryJacobi.extended_payment inv flag (below p.sparse)
      exact p.sparse.fail.2.2 (l.trans u.symm)
  apply p.sparse.fail.2.2 (left s p.sparse.fail.1 p.live p.fourth unread (below p.sparse) ?_)
  intro d pd adm cheap
  by_contra bad
  have minPrice := p.three.best d ⟨pd,adm,bad⟩
  exact (Nat.not_le_of_lt cheap) ((cap x s p).trans (Nat.mul_le_mul_left M minPrice))

theorem sparse_only_baseline (left : Row314WeightedRepresentatives.Sparse 786436) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply sparse_only_of_cap _ left
  intro x s p
  have floor : x ≤ weight x := by
    rcases p.raw.2 with light|heavy
    · omega
    · rw [heavy]; exact Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp
  have := sparse_cap p
  omega

#print axioms sparse_only_baseline
#print axioms either_port
#print axioms all_weights
#print axioms interval
#print axioms witnesses
#print axioms sparse_cap
#print axioms original_interfaces
end CollatzConjecture.Row314CoupledMinima
