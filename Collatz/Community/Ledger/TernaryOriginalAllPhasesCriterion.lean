import Collatz.Community.Ledger.TernaryOriginalAllPhases

/-!
# Criterion with the whole surviving 81st exponent family removed

Uses `TernaryOriginalAllPhases.pay_all` (all `u`) as the prior guard of
`TernaryOriginalSmallPhase.criterionWith`.  Part think-529f2dfddafb (Fable 5.2).
-/

namespace CollatzConjecture.TernaryOriginalAllPhasesCriterion
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open TernaryOriginalSmallPhase (K primitive a X parent parent_shape)
open TernaryOriginalAllPhases (pay_all)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2500

/-- The whole surviving 81st exponent family, as a Boolean guard on callers. -/
def coversAll (b : ℕ) : Bool :=
  let e:=((b+101)/K).log2
  decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%4374=0)

theorem coversAll_parent (u : ℕ) : coversAll (parent u)=true := by
  have time : 786≤a u := by unfold a;omega
  have large : 101≤K*2^(a u) := by
    have bound := Nat.le_mul_of_pos_right K (Nat.two_pow_pos (a u))
    exact (by decide +kernel : 101≤K).trans bound
  have h : parent u+101=K*2^(a u) := by rw [parent_shape,Nat.sub_add_cancel large]
  have exp : ((parent u+101)/K).log2=a u := by
    rw [h,show K*2^(a u)=2^(a u)*K by ring,Nat.mul_div_cancel _ (by decide +kernel : 0<K),Nat.log2_two_pow]
  unfold coversAll
  rw [exp,decide_eq_true_eq]
  exact ⟨h,time,by unfold a;omega⟩

theorem pay_guard {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (b : ℕ) (below : TriplingAgreementBelowWith W P b) (hit : coversAll b=true) : Q P b := by
  let e:=((b+101)/K).log2
  change decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%4374=0)=true at hit
  obtain ⟨form,early,residue⟩:=of_decide_eq_true hit
  let u:=(e-786)/4374
  have height : e=a u := by unfold a u;omega
  have origin : b=parent u := by
    have shape:=parent_shape u
    rw [←height] at shape
    omega
  rw [origin] at below ⊢
  exact pay_all inv u below

/-- The positive mod-nine comparison criterion with the whole family removed from the
residual frontier. -/
theorem criterion_all {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈TernaryOriginalSmallPhase.frontierWith coversAll b,Q P d) :=
  TernaryOriginalSmallPhase.criterionWith inv coversAll
    (fun b _ below hit=>pay_guard inv b below hit)

/-- Every parent of the family keeps a live old gate but has empty new frontier. -/
theorem strict_all (u : ℕ) : (TernaryOriginalSmallPhase.oldMenu (parent u)).Nonempty ∧
    TernaryOriginalSmallPhase.frontierWith coversAll (parent u)=∅ := by
  have hit := coversAll_parent u
  exact ⟨⟨_,(TernaryOriginalSmallPhase.live u).1⟩,
    by simp [TernaryOriginalSmallPhase.frontierWith,TernaryReversal33Frontier.frontierOf,hit]⟩

#print axioms criterion_all
#print axioms strict_all
end CollatzConjecture.TernaryOriginalAllPhasesCriterion
