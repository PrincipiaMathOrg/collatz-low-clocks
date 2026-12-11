import Collatz.Community.Ledger.MixedAffineSourceRule
import Collatz.Community.Ledger.ForwardSourceCofinal

/-!
The mixed affine certificate can be applied to cofactor branches. Source
descent needs coverage of each occurrence at its own source. A physical
parent disappears only after all its remaining live occurrences are pruned.
-/

namespace CollatzConjecture.AdaptiveMixedSourceRule

open Function TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (joined_label)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open TriplingAffineRoute (initial_segment_of_integer_descent)
open TriplingUnpaidSparseResidual (Meet meet_of_convergence meet_sound)

local notation "Joined" => OneFamilyComponentMinimum.Joined

/-- The original source and parent evaluated at cofactors offset + period*t. -/
def reindex (r : RequestRay) (offset period : ℕ) : RequestRay :=
  ⟨source r offset, r.sourceStride * period, parent r offset, r.parentStride * period⟩

theorem source_reindex (r : RequestRay) (offset period t : ℕ) :
    source (reindex r offset period) t = source r (offset + period * t) := by
  change (r.sourceBase + r.sourceStride * offset) + (r.sourceStride * period) * t =
    r.sourceBase + r.sourceStride * (offset + period * t)
  ring

theorem parent_reindex (r : RequestRay) (offset period t : ℕ) :
    parent (reindex r offset period) t = parent r (offset + period * t) := by
  change (r.parentBase + r.parentStride * offset) + (r.parentStride * period) * t =
    r.parentBase + r.parentStride * (offset + period * t)
  ring

/-- The two proofs are priced against exactly the same original source. -/
def AtSource (r : RequestRay) (t : ℕ) : Prop :=
  ∃ x y, 0 < x ∧ x < source r t ∧ 0 < y ∧ y < source r t ∧
    Joined (parent r t) x ∧ Joined (9 * parent r t - 1) y

structure Branch where
  request : RequestRay
  offset : ℕ
  period : ℕ
  lower : MixedAffineSourceRule.Arm
  upper : MixedAffineSourceRule.Arm

def Branch.entry (b : Branch) : MixedAffineSourceRule.Entry :=
  ⟨reindex b.request b.offset b.period, b.lower, b.upper⟩

def Branch.valid (b : Branch) : Bool :=
  decide (b.offset < b.period) && MixedAffineSourceRule.valid b.entry

def Branch.covers (b : Branch) (r : RequestRay) (t : ℕ) : Bool :=
  decide (r = b.request ∧ t % b.period = b.offset)

theorem branch_sound {b : Branch} (valid : b.valid = true) {r : RequestRay} {t : ℕ}
    (hit : b.covers r t = true) : AtSource r t := by
  obtain ⟨same, residue⟩ : r = b.request ∧ t % b.period = b.offset := of_decide_eq_true hit
  subst r
  have checked := (Bool.and_eq_true_iff.mp valid).2
  have h := MixedAffineSourceRule.represented checked (t / b.period)
  change AtSource (reindex b.request b.offset b.period) (t / b.period) at h
  have recover : b.offset + b.period * (t / b.period) = t := by
    rw [← residue]
    exact Nat.mod_add_div t b.period
  obtain ⟨x,y,hx,px,hy,py,lo,hi⟩ := h
  rw [source_reindex, recover] at px py
  rw [parent_reindex, recover] at lo hi
  exact ⟨x,y,hx,px,hy,py,lo,hi⟩

def prune (branches : List Branch) (r : RequestRay) (t : ℕ) : Bool :=
  branches.any (fun b => b.covers r t)

theorem prune_sound {branches : List Branch} (checked : branches.all Branch.valid = true)
    {r : RequestRay} {t : ℕ} (yes : prune branches r t = true) : AtSource r t := by
  obtain ⟨b, mem, hit⟩ := List.any_eq_true.mp yes
  exact branch_sound ((List.all_eq_true.mp checked) b mem) hit

/-- Only occurrences not rejected by the supplied test remain as hypotheses
of source descent. -/
def SourceRuleOn (rays : List RequestRay) (removed : RequestRay → ℕ → Bool) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ n, 1 < n →
    (∀ r ∈ rays, ∀ t, source r t = n → removed r t = false → Q P (parent r t)) →
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)

theorem sourceRuleOn_of_certified_pruning {rays : List RequestRay} {removed : RequestRay → ℕ → Bool}
    (raw : SourceRule rays)
    (sound : ∀ r ∈ rays, ∀ t, removed r t = true → AtSource r t ∨ Meet (parent r t)) :
    SourceRuleOn rays removed := by
  classical
  intro P hp n pn active
  by_cases complete : ∀ r ∈ rays, ∀ t, source r t = n → Q P (parent r t)
  · exact raw P hp n pn complete
  · have failed : ∃ r ∈ rays, ∃ t, source r t = n ∧ ¬Q P (parent r t) := by
      by_contra none
      apply complete
      intro r mem t src
      by_contra wrong
      exact none ⟨r,mem,t,src,wrong⟩
    obtain ⟨r, mem, t, src, wrong⟩ := failed
    have taken : removed r t = true := by
      cases test : removed r t with
      | false => exact False.elim (wrong (active r mem t src test))
      | true => rfl
    rcases sound r mem t taken with atSource | meeting
    · obtain ⟨x,y,hx,px,hy,py,lo,hi⟩ := atSource
      have left := joined_label hp lo
      have right := joined_label hp hi
      have different : ¬(P x ↔ P y) := fun same => wrong (left.trans (same.trans right.symm))
      have pick : (P n ↔ P x) ∨ (P n ↔ P y) := by tauto
      rw [src] at px py
      rcases pick with pick | pick
      · exact ⟨x,hx,px,pick⟩
      · exact ⟨y,hy,py,pick⟩
    · exact False.elim (wrong (meet_sound hp meeting))

theorem sourceRuleOn_of_pruning {rays : List RequestRay} {removed : RequestRay → ℕ → Bool}
    (raw : SourceRule rays)
    (sound : ∀ r ∈ rays, ∀ t, removed r t = true → AtSource r t) :
    SourceRuleOn rays removed :=
  sourceRuleOn_of_certified_pruning raw (fun r mem t h => Or.inl (sound r mem t h))

/-- A remaining physical parent has at least one live, unpruned occurrence. -/
def SupportOn (rays : List RequestRay) (removed : RequestRay → ℕ → Bool) (B : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, 0 < r.parentStride ∧ parent r t = B ∧ B % 144 = 10 ∧
    drops (source r t) (Nat.size (source r t)) (source r t) = false ∧ removed r t = false

def testSupport (rays : List RequestRay) (removed : RequestRay → ℕ → Bool) (B : ℕ) : Bool :=
  rays.any fun r => liveRay Nat.size r B && !(removed r ((B - r.parentBase) / r.parentStride))

theorem testSupport_iff {rays : List RequestRay} {removed : RequestRay → ℕ → Bool} {B : ℕ} :
    testSupport rays removed B = true ↔ SupportOn rays removed B := by
  constructor
  · intro h
    obtain ⟨r,mem,h⟩ := List.any_eq_true.mp h
    have checks := Bool.and_eq_true_iff.mp h
    have held : removed r ((B-r.parentBase)/r.parentStride) = false :=
      Bool.eq_false_of_not_eq_true' checks.2
    have single : sparse Nat.size [r] B = true :=
      List.any_eq_true.mpr ⟨r, by simp, checks.1⟩
    obtain ⟨r', mem', t, stride, parentEq, profile, live⟩ := sparse_iff.mp single
    have same : r' = r := List.mem_singleton.mp mem'
    subst r'
    have cofactor : (B-r.parentBase)/r.parentStride = t := by
      rw [← parentEq]
      change (r.parentBase+r.parentStride*t-r.parentBase)/r.parentStride = t
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ stride]
    exact ⟨r,mem,t,stride,parentEq,profile,live, cofactor ▸ held⟩
  · rintro ⟨r,mem,t,stride,parentEq,profile,live,keep⟩
    have cofactor : (B-r.parentBase)/r.parentStride = t := by
      rw [← parentEq]
      change (r.parentBase+r.parentStride*t-r.parentBase)/r.parentStride = t
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ stride]
    apply List.any_eq_true.mpr
    refine ⟨r,mem,Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← parentEq]
      exact liveRay_of_survives stride (parentEq ▸ profile) live
    · rw [cofactor, keep]
      rfl

theorem support_sub {rays : List RequestRay} {removed : RequestRay → ℕ → Bool} {B : ℕ}
    (h : SupportOn rays removed B) : sparse Nat.size rays B = true := by
  obtain ⟨r,mem,t,stride,eq,profile,live,_⟩ := h
  exact sparse_iff.mpr ⟨r,mem,t,stride,eq,profile,live⟩

/-- The original ordinary-meeting criterion remains exact after pruning
arbitrary certified occurrences. -/
theorem collatz_iff_support_meet {rays : List RequestRay} {removed : RequestRay → ℕ → Bool}
    (raw : SourceRuleOn rays removed) (bounds : RayBounds rays 196609) :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B, 0 < B → SupportOn rays removed B → Meet B := by
  constructor
  · intro all B pb _
    exact meet_of_convergence (all B pb) (all _ (by omega))
  · intro meet n pn
    have descent (x : ℕ) (hx : 1 < x) (_ : x ≤ n) :
        ∃ y, 0 < y ∧ y < x ∧ (ReachesOne x ↔ ReachesOne y) := by
      cases test : drops x (Nat.size x) x with
      | true => exact drops_sound reachesOne_shortcut_invariant x _ _ test
      | false =>
        apply raw ReachesOne reachesOne_shortcut_invariant x hx
        intro r mem t src keep
        obtain ⟨stride, details⟩ := bounds r mem
        obtain ⟨pos, profile, _⟩ := details t
        have active : SupportOn rays removed (parent r t) :=
          ⟨r,mem,t,stride,rfl,profile,by simpa only [src] using test,keep⟩
        exact meet_sound reachesOne_shortcut_invariant (meet _ pos active)
    exact (initial_segment_of_integer_descent descent n pn le_rfl).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

theorem original_step_iff_branches {branches : List Branch}
    (checked : branches.all Branch.valid = true) :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → SupportOn MixedAffineSourceRule.remaining (prune branches) B → Meet B :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans
    (collatz_iff_support_meet
      (sourceRuleOn_of_pruning MixedAffineSourceRule.source_rule
        (fun _ _ _ hit => prune_sound checked hit)) MixedAffineSourceRule.bounds)

#print axioms branch_sound
#print axioms sourceRuleOn_of_pruning
#print axioms testSupport_iff
#print axioms original_step_iff_branches


namespace Row1398

open FullHorizonOccupancy

abbrev ray : RequestRay := ⟨555099, 497664, 126316090, 113246208⟩

def branches : List Branch :=
  [⟨ray, 0, 12, ⟨16,14,389863,4194304⟩, ⟨20,1,526911,5668704⟩⟩,
   ⟨ray, 1, 12, ⟨24,5,999303,5668704⟩, ⟨20,1,999303,5668704⟩⟩,
   ⟨ray, 3, 12, ⟨16,14,1438439,4194304⟩, ⟨20,1,1944087,5668704⟩⟩,
   ⟨ray, 5, 12, ⟨24,5,2888871,5668704⟩, ⟨20,1,2888871,5668704⟩⟩,
   ⟨ray, 6, 12, ⟨16,14,2487015,4194304⟩, ⟨20,1,3361263,5668704⟩⟩,
   ⟨ray, 9, 12, ⟨16,14,3535591,4194304⟩, ⟨20,1,4778439,5668704⟩⟩]

set_option maxRecDepth 100000 in
theorem checked : branches.all Branch.valid = true := by decide +kernel

theorem pruned_iff (t : ℕ) :
    prune branches ray t = true ↔ t % 12 ∈ [0, 1, 3, 5, 6, 9] := by
  simp [prune, branches, Branch.covers]

theorem original_step_iff_cofactor_filter :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → SupportOn MixedAffineSourceRule.remaining (prune branches) B → Meet B :=
  original_step_iff_branches checked

open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxRecDepth 120000 in
theorem paper_ray : TriplingMersenneSupport.paperRequests[1398]? = some ray := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 1398 = 2+1396 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

theorem retained : ray ∈ MixedAffineSourceRule.remaining :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_of_getElem? paper_ray, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩

abbrev parentAt (u : ℕ) := 692547130 + 1358954496 * u
abbrev sourceAt (u : ℕ) := 3043419 + 5971968 * u

/-- The two arms of this branch meet directly at the same 24th shortcut. -/
theorem meet_on_five (u : ℕ) : Meet (parentAt u) := by
  refine ⟨24,24,?_⟩
  have upper : 9 * parentAt u - 1 = 6232924169 + 12230590464*u := by
    change 9*(692547130+1358954496*u)-1 = _
    omega
  rw [upper]
  change shortcutStep^[24] (692547130+1358954496*u) =
    shortcutStep^[24] (6232924169+12230590464*u)
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 1358954496),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 12230590464)]
  rfl

/-- This test certifies a comparison of the physical arms directly. It can
remove every occurrence of the parent, irrespective of its source. -/
def physicalMeet (B : ℕ) : Bool :=
  decide (692547130 ≤ B ∧ B % 1358954496 = 692547130 % 1358954496)

theorem physicalMeet_sound {B : ℕ} (yes : physicalMeet B = true) : Meet B := by
  obtain ⟨lower, res⟩ : 692547130 ≤ B ∧ B % 1358954496 = 692547130 % 1358954496 :=
    of_decide_eq_true yes
  have e : 692547130 ≡ B [MOD 1358954496] := res.symm
  obtain ⟨u, h⟩ := (Nat.modEq_iff_dvd' lower).mp e
  have shape : B = parentAt u := by unfold parentAt; omega
  exact shape ▸ meet_on_five u

def removed (r : RequestRay) (t : ℕ) : Bool :=
  prune branches r t || physicalMeet (parent r t)

theorem original_step_iff :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → SupportOn MixedAffineSourceRule.remaining removed B → Meet B := by
  have sound (r : RequestRay) (_ : r ∈ MixedAffineSourceRule.remaining) (t : ℕ)
      (yes : removed r t = true) : AtSource r t ∨ Meet (parent r t) := by
    rcases Bool.or_eq_true_iff.mp yes with branch | meeting
    · exact Or.inl (prune_sound checked branch)
    · exact Or.inr (physicalMeet_sound meeting)
  exact OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans
    (collatz_iff_support_meet
      (sourceRuleOn_of_certified_pruning MixedAffineSourceRule.source_rule sound)
      MixedAffineSourceRule.bounds)

private theorem binary_length {n : ℕ} (hn : 0 < n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

theorem removed_at (u : ℕ) :
    ¬SupportOn MixedAffineSourceRule.remaining removed (parentAt u) := by
  have hit : physicalMeet (parentAt u) = true := by
    apply decide_eq_true
    constructor
    · exact Nat.le_add_right _ _
    · change (692547130+1358954496*u)%1358954496 = 692547130%1358954496
      rw [Nat.add_mul_mod_self_left]
  rintro ⟨r, _, j, _, eq, _, _, keep⟩
  have all : removed r j = true := by
    apply Bool.or_eq_true_iff.mpr
    exact Or.inr (eq.symm ▸ hit)
  exact Bool.noConfusion (all.symm.trans keep)

theorem in_old_support {u : ℕ} (h : Live (sourceAt u)) :
    MixedAffineSourceRule.Support (parentAt u) := by
  apply sparse_iff.mpr
  refine ⟨ray, retained, 5+12*u, by decide, ?_, ?_, ?_⟩
  · change 126316090+113246208*(5+12*u) = 692547130+1358954496*u
    omega
  · change (692547130+1358954496*u)%144 = 10
    omega
  · have src : source ray (5+12*u) = sourceAt u := by
      change 555099+497664*(5+12*u) = 3043419+5971968*u
      omega
    rw [src, binary_length h.1]
    exact (live_iff_drops h.1).mp h

/-- At t = 5 the original surviving physical parent is already removed. -/
theorem strict : MixedAffineSourceRule.Support 692547130 ∧
    ¬SupportOn MixedAffineSourceRule.remaining removed 692547130 := by
  have pn : 0 < sourceAt 0 := by decide
  have live : Live (sourceAt 0) := (live_iff_drops pn).mpr (by decide +kernel)
  change MixedAffineSourceRule.Support (parentAt 0) ∧
    ¬SupportOn MixedAffineSourceRule.remaining removed (parentAt 0)
  exact ⟨in_old_support (u := 0) live, removed_at 0⟩

/-- The six branch certificates remove cofinally many actual physical parents
from the previous support. This statement is separate from their one-half
coverage of cofactor classes on the selected ray. -/
theorem cofinal_removed (K : ℕ) :
    ∃ B, K < B ∧ MixedAffineSourceRule.Support B ∧
      ¬SupportOn MixedAffineSourceRule.remaining removed B := by
  have forced : ∀ i ≤ (5971968 : ℕ).factorization 2,
      2^i ≤ shortcutSlope i 3043419 := by
    have fin : ∀ i : Fin 14, 2^(i:ℕ) ≤ shortcutSlope (i:ℕ) 3043419 := by decide +kernel
    have eq : (5971968 : ℕ).factorization 2 = 13 := by decide +kernel
    intro i hi
    exact fin ⟨i, by omega⟩
  obtain ⟨n,far,res,live⟩ :=
    (progression_iff 3043419 5971968 (by decide)).mpr forced (K+3043419)
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' (by omega : 3043419 ≤ n)).mp res.symm
  have shape : n = sourceAt u := by unfold sourceAt; omega
  rw [shape] at far live
  refine ⟨parentAt u, ?_, in_old_support live, removed_at u⟩
  change K + 3043419 < 3043419+5971968*u at far
  change K < 692547130+1358954496*u
  omega

#print axioms checked
#print axioms original_step_iff
#print axioms meet_on_five
#print axioms strict
#print axioms cofinal_removed

end Row1398
end CollatzConjecture.AdaptiveMixedSourceRule
