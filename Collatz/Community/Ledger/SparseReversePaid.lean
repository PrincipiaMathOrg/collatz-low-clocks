import Collatz.Community.Ledger.SparseReverseObstruction
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyBoundedRank

namespace CollatzConjecture.SparseReversePaid
open Function SparseReverseBlocks Row314ReverseTernary SparseReverseObstruction
open OneFamilyBoundedRank (Step)
open OneFamilyChainEndToEnd (V StepOnS label_iterate)
open TriplingOneFamilySparseRequests (Q RequestRay drops rank_at_sparse sparse_of_request)
open TriplingMersenneSupport (S paperRequests)
set_option maxRecDepth 35000
set_option maxHeartbeats 1500000

private theorem survives {n x f : ℕ} (h : ∀ i≤f, n≤ shortcutStep^[i] x) :
    drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have e : n≤x := h 0 (by omega)
    simp [drops,e.not_gt]
  | succ f ih =>
    have e : n≤x := h 0 (by omega)
    have s : drops n f (shortcutStep x)=false := ih (by
      intro i hi;rw [←iterate_succ_apply];exact h _ (by omega))
    simp [drops,e.not_gt,s]

theorem member {B H : ℕ} (bad : Blocked H B) : S B := by
  obtain ⟨j,form,_,alive⟩:=bad.1
  let r : RequestRay:=⟨615,576,154,144⟩
  have mem : r∈paperRequests := List.mem_of_getElem? (show paperRequests[0]?=some r from rfl)
  rw [form]
  exact sparse_of_request (fuel:=Nat.size) mem (t:=j) (by decide)
    (by change (154+144*j)%144=10;omega) (survives alive)

theorem compare {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pair : PairSmall 196609 B)
    (small : ∀ x, 0<x → 196609*x≤B → (P x ↔ P 1)) : Q P B := by
  obtain ⟨x,y,i,g,xp,yp,lo,hi,fee⟩:=pair
  have a:=label_iterate inv i x
  have b:=label_iterate inv g y
  rw [lo] at a;rw [hi] at b
  have l := small x xp ((Nat.mul_le_mul_left _ (le_max_left x y)).trans fee.le)
  have r := small y yp ((Nat.mul_le_mul_left _ (le_max_right x y)).trans fee.le)
  exact a.symm.trans (l.trans (r.symm.trans b))

theorem step_of_reverse {k : ℕ} (pair : PairSmall 196609 (buyer k))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Step P k :=
  fun _ small => compare inv pair small

def Paid (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith V P B → Q P B

theorem paid {B : ℕ} (mem : S B) (pair : PairSmall 196609 B) : Paid B := by
  intro P inv below
  apply compare inv pair
  intro x xp cash
  have price : V B=B := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) mem
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq price.symm)

/-- The literal sparse rank on the same unbounded-depth witnesses, with all later binary depths. -/
theorem paid_blocks (H a b : ℕ) :
    ∃ M, H+b≤M ∧ ∀ N≥M, ∃ k₀, ∀ j<3^(N-M),
      let k:=k₀+width N*3^M*j
      let B:=buyer k
      Prefix H a b k ∧ S B ∧ Blocked H B ∧ PairSmall 196609 B ∧ Paid B ∧
      (∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → Step P k) ∧
      ∃ y g, 0<y ∧ 196609*y<B ∧ shortcutStep^[g] y=9*B-1 ∧ H<g+3 := by
  obtain ⟨M,hm,all⟩:=both (H:=H) (a:=a) (b:=b) (D:=196609) le_rfl
  refine ⟨M,hm,?_⟩
  intro N hn
  obtain ⟨k₀,hit⟩:=all N hn
  refine ⟨k₀,?_⟩
  intro j hj
  obtain ⟨pre,bad,pair,long⟩:=hit j hj
  exact ⟨pre,member bad,bad,pair,paid (member bad) pair,fun _ => step_of_reverse pair,long⟩

def Remaining : Prop := ∀ B, 0<B → S B → ¬PairSmall 196609 B → Paid B

theorem step_iff : StepOnS ↔ Remaining := by
  constructor
  · intro all B pos mem _ P inv
    exact all P inv B pos mem
  intro left P inv B pos mem below
  by_cases pair : PairSmall 196609 B
  · exact paid mem pair P inv below
  exact left B pos mem pair P inv below

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.trans step_iff

#print axioms member
#print axioms step_of_reverse
#print axioms paid
#print axioms paid_blocks
#print axioms collatz_iff
end CollatzConjecture.SparseReversePaid
