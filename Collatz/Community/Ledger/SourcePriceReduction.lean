import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.StepFailsAtComponentMin
import Collatz.Community.Ledger.TriplingUnpaidSparseResidual

/-! Removing whole request rays when both labels have smaller representatives
at the original source. The numerical filter uses two ordinary inverse steps
on the upper arm and makes no additional purchases. -/

namespace CollatzConjecture.SourcePriceReduction

open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open TriplingUnpaidSparseResidual (Meet meet_sound meet_of_convergence)

/-- A failed comparison on this ray already gives a smaller label witness
    for its source, for every cofactor and every shortcut-invariant label. -/
def RepresentedBelow (r : RequestRay) : Prop :=
  ∀ t, ∃ x y, 0 < x ∧ x < source r t ∧ 0 < y ∧ y < source r t ∧
    OneFamilyComponentMinimum.Joined (parent r t) x ∧
    OneFamilyComponentMinimum.Joined (9 * parent r t - 1) y

theorem sourceRule_filter {rays : List RequestRay} {keepRay : RequestRay → Bool}
    (raw : SourceRule rays)
    (removed : ∀ r ∈ rays, keepRay r = false → RepresentedBelow r) :
    SourceRule (rays.filter keepRay) := by
  classical
  intro P hp n hn available
  by_cases complete : ∀ r ∈ rays, ∀ t, source r t = n → Q P (parent r t)
  · exact raw P hp n hn complete
  · have witness : ∃ r ∈ rays, ∃ t, source r t = n ∧ ¬ Q P (parent r t) := by
      by_contra none
      apply complete
      intro r mem t src
      by_contra failed
      exact none ⟨r, mem, t, src, failed⟩
    obtain ⟨r, mem, t, src, failed⟩ := witness
    have discarded : keepRay r = false := by
      cases h : keepRay r with
      | false => rfl
      | true =>
        exact False.elim (failed (available r (List.mem_filter.mpr ⟨mem, h⟩) t src))
    obtain ⟨x, y, px, hx, py, hy, jx, jy⟩ := removed r mem discarded t
    have left := OneFamilyComponentMinimum.joined_label hp jx
    have right := OneFamilyComponentMinimum.joined_label hp jy
    have different : ¬ (P x ↔ P y) := fun same => failed (left.trans (same.trans right.symm))
    have choose : (P n ↔ P x) ∨ (P n ↔ P y) := by tauto
    rw [src] at hx hy
    rcases choose with same | same
    · exact ⟨x, px, hx, same⟩
    · exact ⟨y, py, hy, same⟩

def keep (r : RequestRay) : Bool :=
  decide (¬ (4*r.parentBase ≤ r.sourceBase ∧ 4*r.parentStride ≤ r.sourceStride))

theorem represented_of_price {r : RequestRay} (positive : ∀ t, 0 < parent r t)
    (discarded : keep r = false) : RepresentedBelow r := by
  have coeff : 4*r.parentBase ≤ r.sourceBase ∧ 4*r.parentStride ≤ r.sourceStride := by
    by_contra no
    simp [keep, no] at discarded
  intro t
  have p := positive t
  have price : 4*parent r t ≤ source r t := by
    calc
      4*parent r t = 4*r.parentBase+(4*r.parentStride)*t := by unfold parent; ring
      _ ≤ source r t := Nat.add_le_add coeff.1 (Nat.mul_le_mul_right t coeff.2)
  refine ⟨parent r t, 4*parent r t-1, p, by omega, by omega, by omega, ⟨0, 0, rfl⟩, ?_⟩
  exact ⟨0, 2, (StepFailsAtComponentMin.two_steps _ p).symm⟩

abbrev retained := TriplingMersenneSupport.paperRequests.filter keep
def Support (B : ℕ) : Prop := sparse Nat.size retained B = true

theorem retained_sourceRule : SourceRule retained := by
  apply sourceRule_filter OneFamilyPaperSourceRule.sourceRule_paperRequests
  intro r mem h
  exact represented_of_price (fun t => ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).1) h

theorem retained_bounds : RayBounds retained 196609 := by
  intro r mem
  exact OneFamilyPaperRequestBounds.paper_ray_bounds r (List.mem_filter.mp mem).1

theorem support_sub {B : ℕ} (h : Support B) : TriplingMersenneSupport.S B := by
  obtain ⟨r, mem, live⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r, (List.mem_filter.mp mem).1, live⟩

/-- This uses literal ordinary meetings of the two physical arms at every
    retained parent. Their clocks are independent and unbounded. -/
theorem collatz_iff_retained_meet :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B, 0 < B → Support B → Meet B := by
  constructor
  · intro all B pb _
    exact meet_of_convergence (all _ pb) (all _ (by omega))
  · intro meetings n pn
    apply (constant_of_sparse (fuel := Nat.size) retained_sourceRule retained_bounds
      reachesOne_shortcut_invariant (fun B pb live => meet_sound reachesOne_shortcut_invariant
        (meetings B pb live)) n pn).mpr
    exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

abbrev retainedRank := rank Nat.size retained 196609

def RetainedStep : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → Support B →
    TriplingAgreementBelowWith retainedRank P B → Q P B

theorem collatz_iff_retained_step : (∀ n, 0 < n → ReachesOne n) ↔ RetainedStep := by
  constructor
  · intro all P hp B pb live _
    exact meet_sound hp (collatz_iff_retained_meet.mp all B pb live)
  · intro step n pn
    have labels (B : ℕ) (pb : 0 < B) (live : Support B) : Q ReachesOne B := by
      have profile : B % 144 = 10 := sparse_profile live
      exact agreement retained_sourceRule retained_bounds reachesOne_shortcut_invariant
        (step _ reachesOne_shortcut_invariant) pb (by omega)
    exact (constant_of_sparse (fuel := Nat.size) retained_sourceRule retained_bounds
      reachesOne_shortcut_invariant labels n pn).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- Removing rays never lowers a helper's price. Every retained parent keeps
    its original price, so a proof at its restricted wallet gives the old
    literal callback at the same parent. -/
theorem original_rank_le_retained (c : ℕ) : OneFamilyChainEndToEnd.V c ≤ retainedRank c := by
  by_cases h : Support c
  · exact le_of_eq ((rank_at_sparse (support_sub h)).trans (rank_at_sparse h).symm)
  · have miss : sparse Nat.size retained c = false := by
      change ¬ sparse Nat.size retained c = true at h
      cases e : sparse Nat.size retained c <;> simp_all
    change rank Nat.size TriplingMersenneSupport.paperRequests 196609 c ≤ rank Nat.size retained 196609 c
    unfold rank
    rw [miss]
    split <;> simp <;> omega

theorem old_callback_on_retained (step : RetainedStep)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pb : 0 < B) (live : Support B)
    (old : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) : Q P B := by
  apply step P hp B pb live
  intro c pc ac cheap
  apply old c pc ac
  have rb : retainedRank B = B := rank_at_sparse live
  have ob : OneFamilyChainEndToEnd.V B = B := rank_at_sparse (support_sub live)
  exact (original_rank_le_retained c).trans_lt (by simpa only [rb, ob] using cheap)

theorem original_step_iff_retained_meet :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → Support B → Meet B :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans collatz_iff_retained_meet

#print axioms sourceRule_filter
#print axioms retained_sourceRule
#print axioms collatz_iff_retained_meet
#print axioms collatz_iff_retained_step
#print axioms old_callback_on_retained
#print axioms original_step_iff_retained_meet

end CollatzConjecture.SourcePriceReduction
