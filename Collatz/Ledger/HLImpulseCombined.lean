import Collatz.Ledger.HLImpulseOld

/-!
# All packet cuts on the same hypothetical escape

Make a single global choice of a primary test. Only the case
in which the response exists but the bounded long-run gate is
empty needs the contraction argument from HLImpulsePacket.
-/

namespace CollatzConjecture.HLImpulseCombined

open HLScopeLift HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine HLScopeTerminal
open HLImpulse (Avoid)

variable {x y e f g m : Seq} {K N H n : ℕ} {L : List Test}

def Special (H : ℕ) : Prop :=
  ¬ Available HLTwosPriority.preferred.holds ∧ Available (HLImpulse.test H).holds

open Classical in
noncomputable def combined (K N H : ℕ) : Test :=
  if Special H then HLImpulse.test H else HLRestartPads.test K N H

theorem prefix_combined (K N H : ℕ) : Prefix (combined K N H) := by
  unfold combined
  split
  · exact HLImpulse.menu_stable _
  exact HLRestartPads.stable _ _ _

theorem keeps (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H)
    (h : Preferred (combined K N H) L m g) (p : combined K N H ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) :
    HLLevelEscape.Kept K x e ∧ Avoid H e := by
  unfold combined at h p
  by_cases v : Special H
  · simp only [v,↓reduceIte] at h p
    exact ⟨HLImpulse.keep_response lo v.1 hx esc (w _ (by simp [tests,p]) (h.priority v.2)),
      HLImpulse.avoid lo h p w hx esc⟩
  simp only [v,↓reduceIte] at h p
  refine ⟨HLRestartPads.kept pos h p le w hx esc,?_⟩
  by_cases av : Available HLTwosPriority.preferred.holds
  · exact HLImpulse.old_avoid pos h p w hx esc av
  exact HLImpulse.absent_avoid lo (fun q => v ⟨av,q⟩) hx esc

#print axioms prefix_combined
#print axioms keeps

noncomputable def suite (K N H : ℕ) (L : List Test) :=
  HLScopeTile.allTests (combined K N H :: L)

theorem stable (K N H : ℕ) (st : Stable L) : Stable (suite K N H L) := by
  apply HLScopeTile.all_stable
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact prefix_combined K N H
  exact st _ u

theorem mem (K N H : ℕ) (L : List Test) : combined K N H ∈ suite K N H L := by
  simp [suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra]

structure Remaining (K N H : ℕ) (L : List Test) (x e : Seq) : Prop where
  chosen : Preferred (combined K N H) (suite K N H L) x e
  keepAll : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    keep (tests (suite K N H L)) e f → HLLevelEscape.Kept K y f ∧ Avoid H f
  prices : ∀ {z a b}, Reach (suite K N H L) x e z a b → b ≤ a
  inverse : ∀ {z a b f k}, Reach (suite K N H L) x e z a b → Column f k z →
    (∀ i < k, 0 < f i) → b*3^k ≤ a*2^date f k
  discount : ∀ p k, 2^date e p*4^date (HLBlockRestart.discount e p) k ≤ 3^p
  highLow : ∀ i, ¬ HighLow (drop e i)
  distances : ∀ i P s r, r ≤ 2*s → ¬ HLTwoDistances.Code (drop e i) P s r
  spacing : ∀ i P d s r, ¬ HLScopeSpacing.Code (drop e i) P d s r
  isolated : ∀ i P s r, ¬ HLScopeMali.Isolated (drop e i) P s r
  bands : Safe HLScopeRenewal.Target e
  interleaved : Safe HLScopeWindows.Any e
  holes : Safe HLScopeDichotomy.Target e
  wide : Safe HLScopeWide.Target e
  reflected : Safe HLScopeMirror.Target e
  tiles : Safe HLScopeTile.Target e
  critical : ∀ i, 2^date e i ≤ 3^i

theorem reduce (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H) (st : Stable L) {n : ℕ}
    (hp : 0<n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K N H L x e := by
  obtain ⟨x,e,h⟩ := HLPrimePacket.choose (mem K N H L) hp hu
  have a := h.min
  have b := stable K N H st
  have pad : HLScopePadic.packetTest ∈ tests (suite K N H L) := by
    simp [tests,suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeWide.allTests,HLScopeHoles.suite,
       HLScopePhases.suite,HLScopeBands.suite,HLScopeMali.suite,HLScopeMali.extra]
  refine ⟨x,e,h,fun hy u w => keeps le pos lo h (mem K N H L) w hy u,
    fun u => u.le a,
    fun u c v => column_price a b u c v,discount_bound a b,
    a.no_highLow,fun i _ _ _ c t => HLTwoDistances.no_tail a i t c,
    fun i _ _ _ _ t => HLScopeSpacing.no_tail a pad i t,
    fun i _ _ _ t => HLScopeMali.no_tail a i t,?_,?_,?_,?_,?_,?_,?_⟩
  · intro f v
    exact HLScopeRenewal.no_above a b (HLScopeBands.mem _) v
  · intro f v
    exact HLScopeWindows.no_above a b (HLScopePhases.mem _) v
  · intro f v
    exact HLScopeDichotomy.no_above a b (HLScopeHoles.mem _) v
  · intro f v
    exact HLScopeWide.no_above a b (HLScopeWide.mem _) v
  · intro f v
    exact HLScopeMirror.no_above a b (HLScopeMirror.mem _) v
  · intro f v
    exact HLScopeTile.no_above a b (HLScopeTile.mem _) v
  · intro i
    simpa [date] using discount_bound a b i 0

theorem noDivergentOrbit_iff (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K N H L x e := by
  constructor
  · rintro h ⟨x,e,v⟩
    have a := v.chosen.min
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp a.escapes)
      (h _ (HLScopeCommon.pos_shift a.marks 0))
  intro h n hp
  by_contra bad
  exact h (reduce le pos lo st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms stable
#print axioms mem
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLImpulseCombined
