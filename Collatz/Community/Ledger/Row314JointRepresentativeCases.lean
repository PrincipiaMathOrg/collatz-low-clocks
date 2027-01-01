import Collatz.Community.Ledger.Row314JointRootedMinimum
import Collatz.Community.Ledger.Row314MixedFirstMarkPrefix
import Collatz.Community.Ledger.Row314BoardB16Family
import Collatz.Community.Ledger.Row314BoardChargePartition

namespace CollatzConjecture.Row314JointRepresentativeCases
open Row314BoardChargePartition (cell charge packet Member)
open Row314BoardOriginalRemaining (Required)
open Row314CommonRank (parent)
open Row314NestedSiblingRule (Mark)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open Row314JointRootedMinimum (First rank)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The eighteen early original tiles. The E8 charge of each parameter
selects its exact row. Required retains both original exclusions and Below. -/
def ThreeCases : Prop :=
  ∀ i : Fin 19, i.val ≠ 15 → ∀ u : ℕ,
    0 < (PowerSeries.coeff (u^2) (packet ⟨i.val, by omega⟩ (charge u))).re →
    Mark Extra (parent (2*u)) →
    (∀ c, 0 < c → S c → Residual4 c → 2 * V c < parent (2*u) →
      TriplingAgreementBelowWith V ReachesOne c → Q ReachesOne c) →
    Required ReachesOne u

/-- At the Sparse representative all strictly cheaper Three Rows comparisons
in the common order can be used in addition to the original Sparse Below. -/
def SparseCase : Prop := ∀ b, 0 < b → S b → Residual4 b →
  TriplingAgreementBelowWith V ReachesOne b →
  (∀ d, 0 < d → d % 9 = 1 → weight d < 2*b → Q ReachesOne d) →
  Q ReachesOne b

private theorem active {b : ℕ} (h : First b) (wins : weight b ≤ 2*V b) :
    Row314CriticalTransfer.Active weight b :=
  ⟨⟨h.positive,h.admissible⟩,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
    Row314JointRootedMinimum.three_below h wins,h.fails⟩

/-- The entire nineteen-bit prefix is absent at a first rooted disagreement. -/
theorem excludes_prefix (j : ℕ) (h : First (204762898+301989888*j)) : False := by
  by_cases wins : weight (204762898+301989888*j) ≤ 2*V (204762898+301989888*j)
  · have act := active h wins
    obtain ⟨s,eqn⟩ := Row314MixedFirstMark.prefix_parameter act wins
    exact Row314JointRootedMinimum.excludes_marked_address s _ (by
      unfold Row314BoardPrefixRepresentatives.buyer Row314BoardPrefixRepresentatives.markedIndex
      rw [eqn]) h wins (Row314MixedFirstMark.actual_mark act wins).2.1
  · have sb := (Row314JointRootedMinimum.sparse_branch h (by omega)).1
    have profile := TriplingOneFamilySparseRequests.sparse_profile sb
    omega

private theorem tail_residues : ∀ i : Fin 35, 19 ≤ i.val →
    (cell i).residue % 524288 = 355491 ∧ (cell i).stride % 524288 = 0 := by
  decide +kernel

theorem three_branch {b : ℕ} (h : First b) (wins : weight b ≤ 2*V b)
    (early : ThreeCases) : False := by
  have act := active h wins
  obtain ⟨one,full,mark⟩ := Row314MixedFirstMark.actual_mark act wins
  obtain ⟨k,addr,guard,call,unpaid,uncovered⟩ := Row314CriticalOriginal.critical act
  obtain ⟨u,ku⟩ : ∃ u, k=2*u := ⟨k/2,by unfold parent at addr; omega⟩
  subst k
  have below := Row314JointRootedMinimum.three_below h wins
  have no : ¬ Required ReachesOne u := by
    intro ready
    apply h.fails
    rw [addr] at below ⊢
    exact ready guard call unpaid uncovered below
  obtain ⟨i,mem,_⟩ := Row314BoardChargePartition.total u
  have rep := Nat.mod_add_div u (cell i).stride
  change u % (cell i).stride = (cell i).residue at mem
  rw [mem] at rep
  by_cases inside : i.val < 19
  · by_cases b16 : i.val = 15
    · have eqn : i=15 := Fin.ext b16
      subst i
      apply no
      rw [←rep]
      exact Row314BoardB16Family.b16 ReachesOne _
    · apply no
      apply early ⟨i.val,inside⟩ b16 u
      · have hit : Member i u := mem
        change 0 < (PowerSeries.coeff (u^2) (packet i (charge u))).re
        rw [Row314BoardChargePartition.coefficient,if_pos hit]
        norm_num
      · exact addr ▸ mark
      · intro c pc sc _ cheap _
        have profile := TriplingOneFamilySparseRequests.sparse_profile sc
        apply h.earlier c pc (by omega) (Or.inr ?_)
        change weight b = b at full
        rw [rank,min_eq_left wins,full,addr]
        exact cheap
  · obtain ⟨r,d⟩ := tail_residues i (by omega)
    have residue : u % 524288 = 355491 := by
      calc
        _ = ((cell i).residue + (cell i).stride * (u/(cell i).stride)) % 524288 :=
          congrArg (· % 524288) rep.symm
        _ = _ := by simp [Nat.add_mod,Nat.mul_mod,r,d]
    have eqn : b=204762898+301989888*(u/524288) := by
      have expand := Nat.mod_add_div u 524288
      unfold parent at addr
      omega
    exact excludes_prefix _ (eqn ▸ h)

theorem reaches (early : ThreeCases) (sparse : SparseCase) (n : ℕ) (pos : 0<n) :
    ReachesOne n := by
  by_contra miss
  obtain ⟨b,h,_⟩ := Row314JointRootedMinimum.exists_first pos miss
  by_cases wins : weight b ≤ 2*V b
  · exact three_branch h wins early
  · obtain ⟨hit,r4,below,_,earlier⟩ := Row314JointRootedMinimum.sparse_branch h (by omega)
    exact h.fails (sparse b h.positive hit r4 below earlier)

private theorem label_at_root {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (rooted : ReachesOne x) : P x ↔ P 1 := by
  obtain ⟨k,hit⟩ := (reachesOne_iff_shortcut x).mp rooted
  have iter (j y : ℕ) : P y ↔ P (shortcutStep^[j] y) := by
    induction j generalizing y with
    | zero => exact Iff.rfl
    | succ j ih => simpa only [Function.iterate_succ_apply] using (inv y).trans (ih (shortcutStep y))
  simpa only [hit] using iter k x

/-- Conditional end-to-end coverage at both original interfaces. The Sparse
target below quantifies over every shortcut-invariant predicate. -/
theorem original_interfaces (early : ThreeCases) (sparse : SparseCase) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  have all := reaches early sparse
  constructor
  · intro h _ _ _ _ _
    have pos : 0 < parent h := by unfold parent; omega
    exact ⟨fun _ => all (9*parent h-1) (by omega), fun _ => all (parent h) pos⟩
  · intro P inv b pos _ _ _
    exact (label_at_root inv (all b pos)).trans (label_at_root inv (all (9*b-1) (by omega))).symm

#print axioms excludes_prefix
#print axioms three_branch
#print axioms reaches
#print axioms original_interfaces
end CollatzConjecture.Row314JointRepresentativeCases
