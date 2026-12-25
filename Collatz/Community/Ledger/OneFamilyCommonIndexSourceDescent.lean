import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilyCommonIndexSourceDescent
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyComponentMinimum

def SmallSender (B x : ℕ) : Prop :=
  ∃ y, 0 < y ∧ 196609 * y ≤ B ∧ OneFamilyComponentMinimum.Joined x y

def Both (B : ℕ) : Prop := SmallSender B B ∧ SmallSender B (9 * B - 1)

/-- Both ordinary sender prices are charged at the issued parent. The conclusion is
    ordinary descent by a meeting, with no Below hypothesis at any parent. -/
theorem source_smaller {m : ℕ} (hm : 1 < m)
    (paid : ∀ r ∈ paperRequests, ∀ j, source r j = m → Both (parent r j)) :
    HasSmaller m := by
  classical
  by_contra none
  have least : ComponentMin m := not_hasSmaller_iff.mp none
  obtain ⟨r, mem, j, src, bad⟩ := request_fails_at_min
    OneFamilyPaperSourceRule.sourceRule_paperRequests hm least
  obtain ⟨_, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨_, _, price⟩ := bounds j
  rw [src] at price
  have out (x : ℕ) (small : SmallSender (parent r j) x) : ¬ OneFamilyComponentMinimum.Joined m x := by
    intro hit
    obtain ⟨y, pos, cash, join⟩ := small
    have earlier : y < m := by omega
    have same : OneFamilyComponentMinimum.Joined m y := (joined_label (joined_step m) join).mp hit
    exact (Nat.not_le_of_lt earlier) (least y pos same)
  obtain ⟨low, high⟩ := paid r mem j src
  exact bad ⟨fun hit => False.elim (out _ low hit), fun hit => False.elim (out _ high hit)⟩

/-- Common index follows from the actual source-residue disjointness plus positive
    stride. The numerical roster certificate verifies this synchronization separately. -/
theorem common_index {m t : ℕ} (hm : 1 < m)
    (aligned : ∀ r ∈ paperRequests, ∀ j, source r j = m → j = t)
    (paid : ∀ r ∈ paperRequests, Both (parent r t)) : HasSmaller m := by
  apply source_smaller hm
  intro r mem j src
  rw [aligned r mem j src]
  exact paid r mem

#print axioms source_smaller
#print axioms common_index
end CollatzConjecture.OneFamilyCommonIndexSourceDescent
