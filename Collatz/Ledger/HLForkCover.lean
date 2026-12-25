import Collatz.Ledger.HLForkTable
import Collatz.Ledger.HLForkPad

/-!
# Two-center exclusions at any suffix, at a single common minimum

Prefer a stable output with recurrent gaps above two if available.
Otherwise the two machines preclude an escape in either of their
input classes. Both branches retain the earlier signed inequalities,
the inverse comparisons and the separated-train exclusions.
-/

namespace CollatzConjecture.HLForkCover

open HLScopeLift HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine HLScopeTerminal
open HLImpulse (Avoid)

open HLForkGate (Wins Short Big)
open HLForkMachine (Block)

variable {x y e f g m : Seq} {K N H i n : ℕ} {L : List Test}

structure Avoids (H : ℕ) (e : Seq) : Prop where
  priority : Available (Wins H) → Wins H e
  both : ∀ i, ¬ Concatenation (Block 13 37) (drop e i)
  long : ∀ i, Concatenation (Block 13 16) (drop e i) → Short (drop e i)

theorem no_binary {A B : ℕ} (h : Big e) (w : Concatenation (Block A B) e) : False := by
  obtain ⟨i,_,m⟩ := h 0
  exact m.not_ge (HLForkMachine.binary w i)

theorem exclude (hi : H ≤ 7) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (pr : Available (Wins H) → Wins H e) : Avoids H e := by
  have l (i : ℕ) (w : Concatenation (Block 13 16) (drop e i)) : Short (drop e i) := by
    by_contra t
    have av := HLForkPad.long (HLScopeCommon.shift hx i)
      (HLScopeCommon.unb_shift hx esc i) w t hi
    exact no_binary (((pr av).big hx).tail i) w
  refine ⟨pr,?_,l⟩
  intro i w
  have z : Concatenation (Block 13 16) (drop e i) := by
    obtain ⟨c,g,v⟩ := w
    refine ⟨c,g,fun j => ?_⟩
    obtain ⟨u,a,b,d,k⟩ := v j
    exact ⟨u,HLForkMachine.shorter (by decide) a,b,d,k⟩
  have av := HLForkTable.short (HLScopeCommon.shift hx i)
    (HLScopeCommon.unb_shift hx esc i) w (l i z) H
  exact no_binary (((pr av).big hx).tail i) w

open Classical in
noncomputable def primary (K N H : ℕ) : Test :=
  if Available (Wins H) then HLForkGate.gate H else HLImpulseCombined.combined K N H

theorem stable_primary (K N H : ℕ) : Prefix (primary K N H) := by
  unfold primary
  split
  · exact HLForkGate.stable _
  exact HLImpulseCombined.prefix_combined _ _ _

theorem keeps (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H) (hi : H ≤ 7)
    (h : Preferred (primary K N H) L m g) (p : primary K N H ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) :
    HLLevelEscape.Kept K x e ∧ Avoid H e ∧ Avoids H e := by
  unfold primary at h p
  by_cases av : Available (Wins H)
  · simp only [av,↓reduceIte] at h p
    have v : Wins H e := w _ (by simp [tests,p]) (h.priority av)
    exact ⟨v.kept hx K,v.avoid,exclude hi hx esc (fun _ => v)⟩
  simp only [av,↓reduceIte] at h p
  obtain ⟨k,a⟩ := HLImpulseCombined.keeps le pos lo h p w hx esc
  exact ⟨k,a,exclude hi hx esc (fun u => (av u).elim)⟩

#print axioms no_binary
#print axioms exclude
#print axioms stable_primary
#print axioms keeps

noncomputable def suite (K N H : ℕ) (L : List Test) :=
  HLScopeTile.allTests (primary K N H :: L)

theorem stable (K N H : ℕ) (st : Stable L) : Stable (suite K N H L) := by
  apply HLScopeTile.all_stable
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact stable_primary K N H
  exact st _ u

theorem mem (K N H : ℕ) (L : List Test) : primary K N H ∈ suite K N H L := by
  simp [suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra]

structure Remaining (K N H : ℕ) (L : List Test) (x e : Seq) : Prop where
  chosen : Preferred (primary K N H) (suite K N H L) x e
  keepAll : ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    keep (tests (suite K N H L)) e f → HLLevelEscape.Kept K y f ∧ Avoid H f ∧ Avoids H f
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

theorem reduce (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H) (hi : H ≤ 7) (st : Stable L) {n : ℕ}
    (hp : 0<n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K N H L x e := by
  obtain ⟨x,e,h⟩ := HLPrimePacket.choose (mem K N H L) hp hu
  have a := h.min
  have b := stable K N H st
  have pad : HLScopePadic.packetTest ∈ tests (suite K N H L) := by
    simp [tests,suite,HLScopeTile.allTests,HLScopeTile.more,HLScopeMirror.allTests,HLScopeWide.allTests,HLScopeHoles.suite,
       HLScopePhases.suite,HLScopeBands.suite,HLScopeMali.suite,HLScopeMali.extra]
  refine ⟨x,e,h,fun hy u w => keeps le pos lo hi h (mem K N H L) w hy u,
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

theorem noDivergentOrbit_iff (le : 2 ≤ K) (pos : 0 < N) (lo : 3 ≤ H) (hi : H ≤ 7) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K N H L x e := by
  constructor
  · rintro h ⟨x,e,v⟩
    have a := v.chosen.min
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp a.escapes)
      (h _ (HLScopeCommon.pos_shift a.marks 0))
  intro h n hp
  by_contra bad
  exact h (reduce le pos lo hi st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms stable
#print axioms mem
#print axioms reduce
#print axioms noDivergentOrbit_iff


end CollatzConjecture.HLForkCover
