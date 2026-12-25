import Collatz.Ledger.HLLevelEleven

/-!
# Common obligation after the long-run restart

Keep the old survivor consequences on each comparison. Add the
long-run test, all reflected tile cuts, and the explicit prefix
inequalities to that same witness.
-/

namespace CollatzConjecture.HLLevelEscape

open HLScopeLift HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine HLScopeTerminal

variable {x y e f g m : Seq} {K n : ℕ} {L : List Test}

noncomputable def suite (K : ℕ) (L : List Test) :=
  HLScopeTile.allTests (HLTwosPriority.test K :: L)

theorem stable (K : ℕ) (st : Stable L) : Stable (suite K L) := by
  apply HLScopeTile.all_stable
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact HLTwosPriority.test_stable K
  exact st _ u

theorem mem (K : ℕ) (L : List Test) : HLTwosPriority.test K ∈ suite K L := by
  simp [suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra]

open HLFlatPrimitive (Twos)
open HLFlatLevels (Long)

structure Kept (K : ℕ) (x e : Seq) : Prop where
  old : HLJointEscape.Survivor K x e
  eleven : (¬ Bounded e ∨ Long e) → ¬ Concatenation HLHighEleven.Block e
  restart : Bounded e → ∀ {s D a b r C f q} {t : ℕ}, Path e f s D a b r C →
    b=q*3^t → (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0 → Twos f → Twos e

structure Remaining (K : ℕ) (L : List Test) (x e : Seq) : Prop where
  chosen : Preferred (HLTwosPriority.test K) (suite K L) x e
  keepAll : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    keep (tests (suite K L)) e f → Kept K y f
  prices : ∀ {z a b}, Reach (suite K L) x e z a b → b ≤ a
  inverse : ∀ {z a b f k}, Reach (suite K L) x e z a b → Column f k z →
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

theorem reduce (le : 2 ≤ K) (st : Stable L) {n : ℕ}
    (hp : 0<n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K L x e := by
  obtain ⟨x,e,h⟩ := HLPrimePacket.choose (mem K L) hp hu
  have a := h.min
  have b := stable K st
  have pad : HLScopePadic.packetTest ∈ tests (suite K L) := by
    simp [tests,suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeWide.allTests,HLScopeHoles.suite,
       HLScopePhases.suite,HLScopeBands.suite,HLScopeMali.suite,HLScopeMali.extra]
  refine ⟨x,e,h,fun hy u w => ⟨HLTwosPriority.survives h (mem K L) le hy u w,
    HLLevelEleven.no_kept h (mem K L) le w hy u,
    fun bd {_ _ _ _ _ _ _ _ _} p bq start hit => HLTwosPriority.eventual h (mem K L) w hy u bd p bq start hit⟩,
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

theorem noDivergentOrbit_iff (le : 2 ≤ K) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K L x e := by
  constructor
  · rintro h ⟨x,e,v⟩
    have a := v.chosen.min
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp a.escapes)
      (h _ (HLScopeCommon.pos_shift a.marks 0))
  intro h n hp
  by_contra bad
  exact h (reduce le st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms stable
#print axioms mem
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLLevelEscape
