import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.TriplingReceiverUnionGraph
namespace CollatzConjecture
namespace Row314BatchFloorRay16
open Row314CommonRank (parent)
theorem source_invariant_bridge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) : Row314CrossedFloorBatchCriterion.Remaining P ↔ Remaining P := by
  constructor
  · exact fun old h g cb np ns _ below => old h g cb np ns below
  intro rest h g cb np ns below
  by_cases hit : Cut (parent h)
  · exact successor_pay inv hit below
  exact rest h g cb np ns hit below
end Row314BatchFloorRay16
namespace Row314BatchFloorAllScales
open Row314CommonRank (parent)
theorem source_invariant_bridge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) : Row314BatchFloorRay16.Remaining P ↔ Remaining P := by
  constructor
  · exact fun old h g cb np ns prev _ below => old h g cb np ns prev below
  intro rest h g cb np ns prev below
  by_cases hit : (parent h)%576=82 ∧ Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r
  · obtain ⟨one,paid,m,r,reg,addr⟩ := hit
    exact pay inv reg addr one paid below
  exact rest h g cb np ns prev hit below
end Row314BatchFloorAllScales
namespace Row314BatchMixedPrice
open Row314CommonRank (parent)
theorem source_invariant_bridge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) : Row314BatchFloorAllScales.Remaining P ↔ Remaining P := by
  constructor
  · exact fun old h g cb np ns prev scale _ below => old h g cb np ns prev scale below
  intro rest h g cb np ns prev scale below
  by_cases hit : (parent h)%576=82 ∧ Covered (parent h)
  · exact pay inv hit.1 hit.2 below
  exact rest h g cb np ns prev scale hit below
end Row314BatchMixedPrice
namespace OriginalSourceOrbitGraph
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40ThreeGates (Remaining Funded)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private purchases remaining_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
theorem agreement {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n,0<n → n%9=1 → Q P n) ↔ Remaining P := by
  exact (Row314CostedPointed.criterion inv tariff positive (purchases inv)).trans ((remaining_iff inv).trans (
    (Row314BatchFloorRay16.source_invariant_bridge inv).trans ((Row314BatchFloorAllScales.source_invariant_bridge inv).trans ((Row314BatchMixedPrice.source_invariant_bridge inv).trans ((Row314BatchJointFrontier.remaining_iff inv).trans ((Row314PrimitiveJointFrontier.remaining_iff inv).trans ((Row314FloorSourceJointFrontier.remaining_iff inv).trans ((Row314FloorSquareFrontier.remaining_iff inv).trans ((Row314PrepaidFrontier.remaining_iff inv).trans ((Row314ExternalFrontier.remaining_iff inv).trans ((Row314ResidualBuyerRank.remaining_iff inv).trans ((Row314Ray40CommonBudget.remaining_iff inv).trans ((Row314Ray40ThreeGates.remaining_iff inv))))))))))))))

private theorem uniform {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (closed : Remaining P) (n : ℕ) (hp : 0<n) : P n ↔ P 1 := by
  have q:=(agreement inv).mpr closed
  exact EvenCoverCert.invariant_below_of_low0 inv n (fun k _=>q (10+288*k) (by omega) (by omega)) n hp le_rfl

theorem cut {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {a b : ℕ} (ap : 0<a) (bp : 0<b) (apart : ¬(P a ↔ P b)) :
    ∃ h, Source h ∧ ¬Purchased (parent h) ∧
      (∀ t,parent h=value caller t → ¬Funded t) ∧ Below rank P (parent h) ∧ ¬Q P (parent h) := by
  classical
  have fail : ¬Remaining P := fun closed=>apart ((uniform inv closed a ap).trans (uniform inv closed b bp).symm)
  unfold Remaining at fail
  push Not at fail
  obtain ⟨h,s,np,nf,below,split⟩:=fail
  refine ⟨h,s,np,nf,below,?_⟩
  rcases split with ⟨l,r⟩|⟨l,r⟩
  · exact fun q=>r (q.mp l)
  · exact fun q=>l (q.mpr r)

def Edge (x y : ℕ) : Prop := shortcutStep x=y ∨ ∃ h, Source h ∧ x=parent h ∧ y=9*parent h-1
abbrev Linked := Relation.EqvGen Edge
private theorem edge_iff (a : ℕ) {x y : ℕ} (e : Edge x y) : Linked a x ↔ Linked a y :=
  ⟨fun prev=>.trans _ _ _ prev (.rel _ _ e),fun next=>.trans _ _ _ next (.symm _ _ (.rel _ _ e))⟩

theorem connected (a b : ℕ) (ap : 0<a) (bp : 0<b) : Linked a b := by
  have step (x : ℕ) : Linked a x↔Linked a (shortcutStep x) := edge_iff a (.inl rfl)
  have closed : Remaining (Linked a) := by
    intro h source _ _ _
    exact edge_iff a (.inr ⟨h,source,rfl,rfl⟩)
  exact (uniform step closed b bp).mpr ((uniform step closed a ap).mp (.refl a))

theorem component_boundary {a b : ℕ} (ap : 0<a) (bp : 0<b) (distinct : ¬Meets a b) :
    ∃ h, Source h ∧ ¬Purchased (parent h) ∧
      (∀ t,parent h=value caller t → ¬Funded t) ∧ Below rank (Meets a) (parent h) ∧
      ¬(Meets a (parent h) ↔ Meets a (9*parent h-1)) := by
  have step (n : ℕ) : Meets a n ↔ Meets a (shortcutStep n) := by
    unfold Meets
    rw [←TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep a n,
        ←TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep a (shortcutStep n)]
    have edge : Relation.EqvGen (fun i j=>j=shortcutStep i) n (shortcutStep n) := .rel _ _ rfl
    exact ⟨fun p=>.trans _ _ _ p edge,fun p=>.trans _ _ _ p (.symm _ _ edge)⟩
  exact cut step ap bp (fun labels=>distinct (labels.mp ⟨0,0,rfl⟩))
#print axioms agreement
#print axioms cut
#print axioms connected
#print axioms component_boundary
end OriginalSourceOrbitGraph
end CollatzConjecture

namespace CollatzConjecture.OriginalSourceOpenSteps

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

def Bounded (n : ℕ) : Prop :=
  ∃ B, ∀ m, collatzStep^[m] n ≤ B

def CycleSafe (n : ℕ) : Prop :=
  Bounded n → ReachesOne n

theorem bounded_step (n : ℕ) : Bounded n ↔ Bounded (collatzStep n) := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun m => by simpa only [Function.iterate_succ_apply] using hB (m + 1)⟩
  · rintro ⟨B, hB⟩
    refine ⟨max n B, ?_⟩
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply]
      exact (hB m).trans (le_max_right n B)

theorem reaches_step (n : ℕ) : ReachesOne n ↔ ReachesOne (collatzStep n) := by
  change (∃ m, collatzStep^[m] n = 1) ↔ (∃ m, collatzStep^[m] (collatzStep n) = 1)
  constructor
  · rintro ⟨m, hit⟩
    cases m with
    | zero =>
      have hn : n = 1 := by simpa using hit
      subst n
      exact ⟨2, by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_zero_apply, collatzStep_one, collatzStep_four, collatzStep_two]⟩
    | succ m =>
      exact ⟨m, by simpa only [Function.iterate_succ_apply] using hit⟩
  · rintro ⟨m, hit⟩
    exact ⟨m + 1, by simpa only [Function.iterate_succ_apply] using hit⟩

private theorem iterate_label (f : ℕ → ℕ) (P : ℕ → Prop)
    (inv : ∀ n, P n ↔ P (f n)) (m n : ℕ) : P n ↔ P (f^[m] n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

private theorem shortcut_clock (n : ℕ) : ∃ m, collatzStep^[m] n = shortcutStep n := by
  by_cases h : Even n
  · exact ⟨1, by simp [collatzStep, shortcutStep, h]⟩
  · have he : Even (3 * n + 1) := by
      rw [Nat.even_iff] at h ⊢
      omega
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show collatzStep n = 3 * n + 1 by simp [collatzStep, h]]
    simp [collatzStep, shortcutStep, h, he]

theorem bounded_shortcut (n : ℕ) : Bounded n ↔ Bounded (shortcutStep n) := by
  obtain ⟨m, hm⟩ := shortcut_clock n
  exact hm ▸ iterate_label _ _ bounded_step m n

theorem cycle_safe_step (n : ℕ) : CycleSafe n ↔ CycleSafe (collatzStep n) := by
  unfold CycleSafe
  rw [← bounded_step n, ← reaches_step n]

theorem cycle_safe_shortcut (n : ℕ) : CycleSafe n ↔ CycleSafe (shortcutStep n) := by
  obtain ⟨m, hm⟩ := shortcut_clock n
  exact hm ▸ iterate_label _ _ cycle_safe_step m n

theorem labels_of_meeting {a b i j : ℕ} (hit : collatzStep^[i] a = collatzStep^[j] b) :
    (Bounded a ↔ Bounded b) ∧ (CycleSafe a ↔ CycleSafe b) := by
  constructor
  · exact (iterate_label _ _ bounded_step i a).trans
      (hit.symm ▸ (iterate_label _ _ bounded_step j b).symm)
  · exact (iterate_label _ _ cycle_safe_step i a).trans
      (hit.symm ▸ (iterate_label _ _ cycle_safe_step j b).symm)

theorem bounded_eventually_periodic {n : ℕ} (hn : 0 < n) (bound : Bounded n) :
    ∃ i p, 0 < p ∧ 0 < collatzStep^[i] n ∧
      collatzStep^[p] (collatzStep^[i] n) = collatzStep^[i] n := by
  obtain ⟨B, hB⟩ := bound
  obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hB
  exact ⟨i, p, hp, iterate_collatzStep_pos hn i, hper⟩

private theorem cycle_safe_of_no_cycle (hc : NoNontrivialCycle) {n : ℕ} (hn : 0 < n) :
    CycleSafe n := by
  intro bound
  obtain ⟨i, p, hp, hpos, hper⟩ := bounded_eventually_periodic hn bound
  have hdel : ReachesOne (collatzStep^[i] n) := by
    change ∃ j, collatzStep^[j] (collatzStep^[i] n) = 1
    rcases hc _ p hpos hp hper with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simp [h, collatzStep_two]⟩
    · exact ⟨2, by
        rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_zero_apply, collatzStep_four, collatzStep_two]⟩
  exact (iterate_label _ _ reaches_step i n).mpr hdel

private theorem bounded_of_periodic {n p : ℕ} (hp : 0 < p) (hper : collatzStep^[p] n = n) :
    Bounded n := by
  have pt : Function.IsPeriodicPt collatzStep p n := hper
  refine ⟨∑ k ∈ Finset.range p, collatzStep^[k] n, fun m => ?_⟩
  rw [← pt.iterate_mod_apply m]
  exact Finset.single_le_sum (f := fun k => collatzStep^[k] n)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.mod_lt _ hp))

private theorem trivial_of_periodic_reaches {n p : ℕ} (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (reached : ReachesOne n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨m, hm⟩ := reached
  have pt : Function.IsPeriodicPt collatzStep p n := hper
  have times : collatzStep^[p * m] n = n := (pt.mul_const m).eq
  have le : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have eq : collatzStep^[p * m] n = collatzStep^[p * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel le]
  rw [times] at eq
  rw [eq]
  exact iterate_one_mem _

private theorem pos_arms (h : ℕ) : 0 < parent h ∧ 0 < 9 * parent h - 1 := by
  unfold parent
  omega

private theorem source_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (arms : ∀ h, Source h → P (parent h) ∧ P (9 * parent h - 1))
    (one : P 1) {n : ℕ} (hn : 0 < n) : P n := by
  by_contra absent
  obtain ⟨h, source, _, _, _, split⟩ :=
    OriginalSourceOrbitGraph.cut inv (a := 1) (b := n) (by decide) hn
      (fun eq => absent (eq.mp one))
  obtain ⟨lo, hi⟩ := arms h source
  exact split ⟨fun _ => hi, fun _ => lo⟩

theorem noDivergentOrbit_iff :
    NoDivergentOrbit ↔ ∀ h, Source h → Bounded (parent h) ∧ Bounded (9 * parent h - 1) := by
  constructor
  · intro hnd h _
    exact ⟨hnd _ (pos_arms h).1, hnd _ (pos_arms h).2⟩
  · intro arms n hn
    have one : Bounded 1 := by
      refine ⟨4, fun m => ?_⟩
      rcases iterate_one_mem m with hm | hm | hm <;> rw [hm] <;> decide
    exact source_label bounded_shortcut arms one hn

theorem noNontrivialCycle_iff :
    NoNontrivialCycle ↔ ∀ h, Source h →
      (Bounded (parent h) → ReachesOne (parent h)) ∧
      (Bounded (9 * parent h - 1) → ReachesOne (9 * parent h - 1)) := by
  constructor
  · intro hc h _
    exact ⟨cycle_safe_of_no_cycle hc (pos_arms h).1, cycle_safe_of_no_cycle hc (pos_arms h).2⟩
  · intro arms n p hn hp hper
    have one : CycleSafe 1 := fun _ => ⟨0, rfl⟩
    exact trivial_of_periodic_reaches hp hper
      (source_label cycle_safe_shortcut arms one hn (bounded_of_periodic hp hper))

#print axioms bounded_eventually_periodic
#print axioms labels_of_meeting
#print axioms noDivergentOrbit_iff
#print axioms noNontrivialCycle_iff

end CollatzConjecture.OriginalSourceOpenSteps
