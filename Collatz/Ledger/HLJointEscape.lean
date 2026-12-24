import Collatz.Ledger.HLJointRestart
import Collatz.Ledger.HLScopeClusters

/-!
# A common escape obligation for bounded and unbounded packet restarts

Apply the signed comparison, inverse-column and spacing results to
the same preferred witness as the finite-machine and delayed-scale
tests. The earlier global preference for the −2 root is not assumed.
-/

namespace CollatzConjecture.HLJointEscape

open HLScopeLift HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine HLScopeTerminal

variable {x y e f g m : Seq} {K n : ℕ} {L : List Test}

noncomputable def suite (K : ℕ) (L : List Test) :=
  HLScopeMirror.allTests (HLJointRestart.test K :: L)

theorem stable (K : ℕ) (st : Stable L) : Stable (suite K L) := by
  apply HLScopeMirror.all_stable
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact HLJointRestart.stable K
  exact st _ u

theorem mem (K : ℕ) (L : List Test) : HLJointRestart.test K ∈ suite K L := by
  simp [suite,HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra]

structure Survivor (K : ℕ) (y f : Seq) : Prop where
  packet : ¬ Packet f
  mixed : ¬ Concatenation HLRestartMixed.Block f
  eleven : ¬Bounded f → ¬ Concatenation HLHighEleven.Block f
  bounded : HLJointRestart.Restricted f
  delay : ¬Bounded f → HLDelayLevels.Optimal (HLDelayLevels.rule K) f
  path : ¬Bounded f → ∀ {w s D a b C z}, Path f w s D a b 0 C →
    At (node a b 0 s D 0) (y 0) z →
    HLClippedClock.Same K b a ∧ ((∃ n, HLDelayLevels.FullFrom f n) → a=b)

theorem survives (h : Preferred (HLJointRestart.test K) L m g)
    (p : HLJointRestart.test K ∈ L) (le : 2 ≤ K)
    (hy : Marks y f) (v : HasUnboundedOrbit (y 0)) (w : keep (tests L) g f) :
    Survivor K y f := by
  have o := HLJointRestart.optimal h p w
  refine ⟨h.no_kept_packet (HLJointRestart.accepts K) p hy v w,
    HLJointRestart.mixed h p w hy v,fun un c => HLJointRestart.eleven h p w hy v un c le,
    (HLJointRestart.retained h p w).2,o,?_⟩
  intro un r s D a b C z t q
  constructor
  · by_contra bad
    exact HLDelayLevels.no_path (o un) un hy v t q (.inl bad)
  intro u
  by_contra bad
  exact HLDelayLevels.no_path (o un) un hy v t q (.inr ⟨u,bad⟩)

structure Remaining (K : ℕ) (L : List Test) (x e : Seq) : Prop where
  chosen : Preferred (HLJointRestart.test K) (suite K L) x e
  keepAll : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    keep (tests (suite K L)) e f → Survivor K y f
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

theorem reduce (le : 2 ≤ K) (st : Stable L) {n : ℕ}
    (hp : 0<n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K L x e := by
  obtain ⟨x,e,h⟩ := HLPrimePacket.choose (mem K L) hp hu
  have a := h.min
  have b := stable K st
  have pad : HLScopePadic.packetTest ∈ tests (suite K L) := by
    simp [tests,suite,HLScopeMirror.allTests,HLScopeWide.allTests,HLScopeHoles.suite,
       HLScopePhases.suite,HLScopeBands.suite,HLScopeMali.suite,HLScopeMali.extra]
  refine ⟨x,e,h,fun hy u w => survives h (mem K L) le hy u w,fun u => u.le a,
    fun u c v => column_price a b u c v,discount_bound a b,
    a.no_highLow,fun i _ _ _ c t => HLTwoDistances.no_tail a i t c,
    fun i _ _ _ _ t => HLScopeSpacing.no_tail a pad i t,
    fun i _ _ _ t => HLScopeMali.no_tail a i t,?_,?_,?_,?_,?_⟩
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
#print axioms survives
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLJointEscape
