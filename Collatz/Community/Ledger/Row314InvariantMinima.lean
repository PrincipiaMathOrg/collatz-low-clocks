import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.OneFamilySparseLocalizedFailure

namespace CollatzConjecture.Row314InvariantMinima

open Row314CriticalOriginal (old Two)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4)

def Fails (P : ℕ → Prop) (b : ℕ) : Prop := 0<b ∧ b%9=1 ∧ ¬Q P b

structure Minimum (P : ℕ → Prop) (cost : ℕ → ℕ) (b : ℕ) : Prop where
  fail : Fails P b
  best : ∀ c, Fails P c → cost b ≤ cost c

private theorem minimize {P : ℕ → Prop} (cost : ℕ → ℕ) (ex : ∃ b, Fails P b) :
    ∃ b, Minimum P cost b := by
  classical
  let AtCost (z : ℕ) := ∃ b, Fails P b ∧ cost b=z
  obtain ⟨a,bad⟩ := ex
  have someCost : ∃ z, AtCost z := ⟨_,a,bad,rfl⟩
  obtain ⟨b,fail,eqn⟩ := Nat.find_spec someCost
  exact ⟨b,fail,fun c hc => eqn ▸ Nat.find_min' someCost ⟨c,hc,rfl⟩⟩

theorem below {P : ℕ → Prop} {cost : ℕ → ℕ} {b : ℕ} (m : Minimum P cost b) :
    TriplingAgreementBelowWith cost P b := by
  intro c pc ac price
  by_contra no
  exact (Nat.not_le_of_lt price) (m.best c ⟨pc,ac,no⟩)

private theorem active {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (m : Minimum P old b) : Row314CriticalTransfer.Active old b :=
  ⟨⟨m.fail.1,m.fail.2.1⟩,P,inv,below m,m.fail.2.2⟩

private theorem supported {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s : ℕ} (m : Minimum P V s) : S s := by
  by_contra off
  have hi : V s=9*196609*s := by unfold V TriplingOneFamilySparseRequests.rank; exact ite_eq_right off
  have paid (d : ℕ) (p : 0<d) (h : S d) (lt : d<V s) : Q P d := by
    apply below m d p
    · have := TriplingOneFamilySparseRequests.sparse_profile h; omega
    · rwa [show V d=d from TriplingOneFamilySparseRequests.rank_at_sparse h]
  have pos := m.fail.1
  have l := OriginalSparseFirstFailure.paid_of_earlier inv paid pos (by omega : 196609*s≤V s)
  have u := OriginalSparseFirstFailure.paid_of_earlier inv paid
    (by omega : 0<9*s-1) (by omega : 196609*(9*s-1)≤V s)
  exact m.fail.2.2 (l.trans u.symm)

structure Pair (P : ℕ → Prop) (x s : ℕ) : Prop where
  three : Minimum P old x
  sparse : Minimum P V s
  raw : Two old x
  live : S s
  fourth : Residual4 s
  physical : V s=s
  foreign : V x=1769481*x
  strictThree : old x < old s
  strictSparse : s < V x

/-- A change in either direction of a shortcut-invariant label has two original minimum-price
disagreements. The initial positive witness already bounds the Sparse price. -/
theorem witnesses {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (pos : 0<n) (diff : ¬(P n ↔ P 1)) :
    ∃ x s, Pair P x s ∧ s<196609*n := by
  classical
  let E := fun z => P z ↔ P 1
  have eqv (a b : ℕ) : (E a ↔ E b) ↔ (P a ↔ P b) := by
    by_cases h₁ : P a <;> by_cases h₂ : P b <;> by_cases h₃ : P 1 <;> simp [E,h₁,h₂,h₃]
  have einv : ∀ z, E z ↔ E (shortcutStep z) := fun z => (eqv _ _).mpr (inv z)
  obtain ⟨b,pb,sb,_,lt,_,ebad,_⟩ := OneFamilySparseLocalizedFailure.localized_of_label_failure
    (P:=E) einv Iff.rfl pos diff
  have bphase := TriplingOneFamilySparseRequests.sparse_profile sb
  have fb : Fails P b := ⟨pb,by omega,fun ok => ebad ((eqv _ _).mpr ok)⟩
  obtain ⟨x,mx⟩ := minimize old ⟨b,fb⟩
  obtain ⟨s,ms⟩ := minimize V ⟨b,fb⟩
  have live := supported inv ms
  have ph : V s=s := TriplingOneFamilySparseRequests.rank_at_sparse live
  have raw := Row314CriticalOriginal.two_original (active inv mx)
  have off : ¬S x := by
    intro hit
    have phase := TriplingOneFamilySparseRequests.sparse_profile hit
    have other := raw.1
    omega
  have foreign : V x=1769481*x := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right off
  have sphase := TriplingOneFamilySparseRequests.sparse_profile live
  have r4 : Residual4 s := by
    by_contra off4
    exact ms.fail.2.2 (TriplingFullHorizonResidual.outside_r4_step P inv s ms.fail.1 live off4 (below ms))
  have strictThree : old x < old s := by
    by_contra! reverse
    have also : Minimum P old s := ⟨ms.fail,fun c h => reverse.trans (mx.best c h)⟩
    have other := (Row314CriticalOriginal.two_original (active inv also)).1
    omega
  have weak := ms.best x mx.fail
  have ss := ms.fail.2.1
  exact ⟨x,s,⟨mx,ms,raw,live,r4,ph,foreign,strictThree,by omega⟩,ph ▸ (ms.best b fb).trans_lt lt⟩

theorem three_floor {P : ℕ → Prop} {x s : ℕ} (p : Pair P x s) : x≤old x := by
  rcases p.raw.2 with h|h
  · rw [h]
  · rw [h]
    exact Nat.le_mul_of_pos_left x Row314CriticalOriginal.lp

#print axioms witnesses
#print axioms three_floor
end CollatzConjecture.Row314InvariantMinima
