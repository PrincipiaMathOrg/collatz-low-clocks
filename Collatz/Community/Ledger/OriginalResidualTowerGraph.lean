import Collatz.Community.Ledger.OriginalGateSubstitution
import Collatz.Community.Ledger.OriginalSparseTowerZero
import Collatz.Community.Ledger.OneFamilyResidualLadder
import Collatz.Community.Ledger.RowZeroResidualShare

/-! The original one-family rank graph can be expressed entirely with
surviving tower comparisons. Both nonsparse gates and gates outside
Residual4 have original-rank derivations and can be replaced everywhere.
The resulting graph uses strict numerical order on the surviving parents.
-/
namespace CollatzConjecture.OriginalResidualTowerGraph

open OriginalFiniteGateReduction (Endpoints Equation Linked Forces Allowed Chain original Earlier tip)
open OriginalGateSubstitution (Before Admitted Derived)
open OriginalSinglePairReduction (Invariant Q)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4 test4)
open TriplingOneFamilySparseRequests (sparse rank_at_sparse)
open OriginalSparseTowerZero (node)

set_option maxRecDepth 4096

/-- Exactly the literal sparse parents retained by the fourth residual. -/
def Active (B : ℕ) : Prop := 0 < B ∧ S B ∧ Residual4 B

def Below (K c : ℕ) : Prop := Active c ∧ c < K

/-- Every remaining parent B=2w gives the pair (27w−1,w). -/
def towers : Endpoints := fun B => (node 3 (B/2), B/2)

private theorem off_step {B : ℕ} (pos : 0 < B) (off : ¬Active B)
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  by_cases live : S B
  · exact TriplingFullHorizonResidual.outside_r4_step P inv B pos live
      (fun residual => off ⟨pos,live,residual⟩) below
  · have miss : sparse Nat.size paperRequests B = false := by
      cases yes : sparse Nat.size paperRequests B with
      | false => rfl
      | true => exact (live yes).elim
    exact TriplingOneFamilySparseRequests.outside
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv pos miss below

private theorem before_at (B : ℕ) : Before Admitted V (V B) = Earlier V B := by
  funext c
  apply propext
  change (0 < c ∧ c % 9 = 1) ∧ V c < V B ↔ 0 < c ∧ c % 9 = 1 ∧ V c < V B
  exact ⟨fun ⟨⟨pos, profile⟩, smaller⟩ => ⟨pos, profile, smaller⟩,
    fun ⟨pos, profile, smaller⟩ => ⟨⟨pos, profile⟩, smaller⟩⟩

private theorem outside_derived : Derived original Admitted V (fun B => ¬Active B) := by
  intro B admitted off
  change Linked original (Before Admitted V (V B)) B (OriginalSinglePairReduction.upper B)
  rw [before_at]
  exact (OriginalFiniteGateReduction.ranked_iff V B).mp
    (fun _ inv below => off_step admitted.1 off inv below)

private theorem cheaper_active (K : ℕ) :
    (fun c => Before Admitted V K c ∧ ¬¬Active c) = Below K := by
  classical
  funext c
  apply propext
  constructor
  · rintro ⟨earlier, not_not⟩
    have active := Classical.byContradiction not_not
    have rank : V c = c := rank_at_sparse active.2.1
    exact ⟨active, by simpa only [rank] using earlier.2⟩
  · rintro ⟨active, smaller⟩
    have rank : V c = c := rank_at_sparse active.2.1
    exact ⟨⟨⟨active.1, OneFamilyChainEndToEnd.S_mod_nine active.2.1⟩,
      by simpa only [rank] using smaller⟩, fun absent => absent active⟩

/-- Surviving gates alone generate the exact original enlarged components,
for every cutoff and every pair of endpoints. -/
theorem linked_residual (K x y : ℕ) :
    Linked original (Before Admitted V K) x y ↔ Linked original (Below K) x y := by
  have sub := OriginalGateSubstitution.substitute outside_derived K x y
  rw [cheaper_active] at sub
  exact sub

private theorem gate_to_tower {P : ℕ → Prop} (inv : Invariant P)
    {B : ℕ} (live : S B) : Equation original P B ↔ Equation towers P B :=
  OriginalSparseTowerZero.original_gate_iff_zero inv live

/-- Replacing each surviving gate by its tower endpoints preserves all the
original components at the same cutoff. -/
theorem linked_towers (K x y : ℕ) :
    Linked original (Before Admitted V K) x y ↔ Linked towers (Below K) x y := by
  refine (linked_residual K x y).trans ?_
  rw [←OriginalFiniteGateReduction.forces_iff, ←OriginalFiniteGateReduction.forces_iff]
  constructor
  · intro original_forces P inv h
    exact original_forces P inv (fun c hc => (gate_to_tower inv hc.1.2.1).mpr (h c hc))
  · intro tower_forces P inv h
    exact tower_forces P inv (fun c hc => (gate_to_tower inv hc.1.2.1).mp (h c hc))

/-- One open tower statement. Its hypotheses are exactly the lower
surviving tower comparisons, ordered by the physical parent. -/
def TowerStep : Prop := ∀ P : ℕ → Prop, Invariant P → ∀ B, Active B →
    (∀ c, Below B c → Equation towers P c) → Equation towers P B

private theorem topology_at {B : ℕ} (hB : Active B) :
    Linked original (Earlier V B) B (OriginalSinglePairReduction.upper B) ↔
    Linked towers (Below B) (towers B).1 (towers B).2 := by
  have rank : V B = B := rank_at_sparse hB.2.1
  rw [←before_at B, linked_towers, rank]
  rw [←OriginalFiniteGateReduction.forces_iff, ←OriginalFiniteGateReduction.forces_iff]
  constructor
  · intro old P inv h
    exact (gate_to_tower inv hB.2.1).mp (old P inv h)
  · intro new P inv h
    exact (gate_to_tower inv hB.2.1).mpr (new P inv h)

theorem step_iff_towers : OneFamilyResidual.StepOn Residual4 ↔ TowerStep := by
  constructor
  · intro old P inv B hB earlier
    have originalLink := (OriginalFiniteGateReduction.ranked_iff V B).mp
      (fun Q invQ below => old Q invQ B hB.1 hB.2.1 hB.2.2 below)
    have link := (topology_at hB).mp originalLink
    exact (OriginalFiniteGateReduction.forces_iff towers (Below B) _ _).mpr link P inv earlier
  · intro new P inv B pos live residual below
    have hB : Active B := ⟨pos,live,residual⟩
    have link := (OriginalFiniteGateReduction.forces_iff towers (Below B) _ _).mp
      (fun Q invQ earlier => new Q invQ B hB earlier)
    exact (OriginalFiniteGateReduction.ranked_iff V B).mpr ((topology_at hB).mpr link) P inv below

theorem collatz_iff_towers : (∀ n, 0 < n → ReachesOne n) ↔ TowerStep :=
  OneFamilyResidualLadder.collatz_iff_stepOn_R4.trans step_iff_towers

/-- A computable list of the exact tower gates available at parent B. -/
def gates (B : ℕ) : List ℕ :=
  (List.range B).filter fun c => decide (0 < c) && sparse Nat.size paperRequests c && !test4 (c/144)

theorem mem_gates {B c : ℕ} : c ∈ gates B ↔ Below B c := by
  have not_true (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  change c ∈ (List.range B).filter
    (fun b => decide (0 < b) && sparse Nat.size paperRequests b && !test4 (b/144)) ↔ Below B c
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true_iff, decide_eq_true_eq, not_true]
  constructor
  · rintro ⟨small, ⟨positive, live⟩, residual⟩
    exact ⟨⟨positive, live, residual⟩, small⟩
  · rintro ⟨⟨positive, live, residual⟩, small⟩
    exact ⟨small, ⟨positive, live⟩, residual⟩

def Certificate (B : ℕ) : Prop :=
  ∃ l, Allowed (· ∈ gates B) l ∧ Chain towers l (towers B).1 (towers B).2 ∧
    l.Nodup ∧ l.length ≤ (gates B).toFinset.card

theorem certificate_iff_linked (B : ℕ) :
    Certificate B ↔ Linked towers (Below B) (towers B).1 (towers B).2 := by
  have same : Below B = (· ∈ gates B) := funext fun _ => propext mem_gates.symm
  rw [same, ←OriginalFiniteGateReduction.forces_iff, OriginalFiniteGateReduction.finite_iff] <;> rfl

theorem collatz_iff_certificates : (∀ n, 0 < n → ReachesOne n) ↔
    ∀ B, Active B → Certificate B := by
  rw [collatz_iff_towers]
  constructor
  · intro step B active
    apply (certificate_iff_linked B).mpr
    exact (OriginalFiniteGateReduction.forces_iff towers (Below B) _ _).mp
      (fun P inv below => step P inv B active below)
  · intro certificates P inv B active below
    exact (OriginalFiniteGateReduction.forces_iff towers (Below B) _ _).mpr
      ((certificate_iff_linked B).mp (certificates B active)) P inv below

/-- A failing tower test still produces a separator satisfying all
lower original gates, including those removed from the graph. -/
theorem original_cut {B : ℕ} (hB : Active B) : ¬Certificate B ↔
    ∃ P : ℕ → Prop, Invariant P ∧ TriplingAgreementBelowWith V P B ∧
      P B ∧ ¬P (OriginalSinglePairReduction.upper B) := by
  rw [certificate_iff_linked, ←topology_at hB]
  constructor
  · exact OriginalFiniteGateReduction.paper_cut
  · rintro ⟨P, inv, below, left, right⟩ linked
    exact right (((OriginalFiniteGateReduction.ranked_iff V B).mpr linked P inv below).mp left)

open OriginalParentReturnWords (Meet)
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction

private theorem collapse {l x y} (path : Chain towers l x y)
    (met : ∀ c ∈ l, Meet (towers c).1 (towers c).2) : Meet x y := by
  induction path with
  | done final => exact final
  | @cross cs x y c side entry tail ih =>
    have current := met c (List.mem_cons_self ..)
    have oriented : Meet (tip towers side c) (tip towers (!side) c) := by
      cases side
      · exact current
      · exact sym current
    exact trans (trans entry oriented)
      (ih fun d member => met d (List.mem_cons_of_mem _ member))

private theorem direct_certificate {B : ℕ} (m : Meet (towers B).1 (towers B).2) : Certificate B :=
  (certificate_iff_linked B).mpr ⟨[], by simp [Allowed], .done m⟩

/-- At a rank prefix all the augmented conclusions hold precisely when
all of its prescribed tower pairs already meet by ordinary iteration. -/
theorem prefix_iff_meet (K : ℕ) :
    (∀ B, Below K B → Certificate B) ↔ ∀ B, Below K B → Meet (towers B).1 (towers B).2 := by
  constructor
  · intro certified B
    induction B using Nat.strong_induction_on with
    | ind B ih =>
      intro hB
      obtain ⟨l, approved, path⟩ := (certificate_iff_linked B).mp (certified B hB)
      apply collapse path
      intro c member
      obtain ⟨active, small⟩ := approved c member
      exact ih c small ⟨active,small.trans hB.2⟩
  · intro meet B live
    exact direct_certificate (meet B live)

/-- A fully certified lower prefix contributes no new connectivity to the
ordinary components. This applies to arbitrary endpoints, not just targets. -/
theorem prefix_graph_iff_meet {K : ℕ} (h : ∀ B, Below K B → Certificate B) (x y : ℕ) :
    Linked towers (Below K) x y ↔ Meet x y := by
  constructor
  · rintro ⟨l, allowed, path⟩
    exact collapse path (fun c hc => (prefix_iff_meet K).mp h c (allowed c hc))
  · intro ordinary
    exact ⟨[], by simp [Allowed], .done ordinary⟩

/-- The first failed rank with all previous targets certified is therefore
an ordinary nonmeeting of the two physical tower components. -/
theorem first_failure_iff_nonmeeting {B : ℕ} (h : ∀ c, Below B c → Certificate c) :
    ¬ Certificate B ↔ ¬ Meet (towers B).1 (towers B).2 := by
  rw [certificate_iff_linked, prefix_graph_iff_meet h]

open Classical in
/-- The all-band size of the domain actually retained by these tower tests. -/
theorem domain (L : ℕ) :
    (RegistryParentCover.actual L).card ≤
      (if 3000 < L then 431 else 525) * ((RegistryParentCover.actual L).filter Residual4).card := by
  have same : (RegistryParentCover.actual L).filter Residual4 =
      @Finset.filter ℕ Residual4 (fun b => Classical.propDecidable (Residual4 b))
        (RegistryParentCover.actual L) := by
    ext b
    simp only [Finset.mem_filter]
  rw [same]
  split
  · exact RowZeroResidualShare.original_tail ‹3000 < L›
  · exact RowZeroResidualShare.original_residual _

#print axioms linked_towers
#print axioms step_iff_towers
#print axioms collatz_iff_certificates
#print axioms original_cut
#print axioms prefix_iff_meet
#print axioms prefix_graph_iff_meet
#print axioms first_failure_iff_nonmeeting
#print axioms domain
end CollatzConjecture.OriginalResidualTowerGraph
