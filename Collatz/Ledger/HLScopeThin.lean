import Collatz.Ledger.HLScopePeriodLimit

/-!
# Persistent reflected supplies force low complexity throughout a cone

Choose the barrier for the whole reflected family. If any model occurs
above the comparison, every descendant admits arbitrarily large models
further on. In particular a Hot or fixed-period witness anywhere in the
cone rules out all models, even on other branches.
-/

namespace CollatzConjecture.HLScopeThin

open HLPriority HLScopeFilter HLRestartPrice HLScopeTerminal
open HLScopeMirror (Model stages stages_stable Fixed escape_fixed)
open HLScopeFactors (cap period_cap Limit ZeroRate Hot)
open HLScopeRange (Bounded)
open HLScopeTies (Levels Mark row_mark)

variable {x e f g P X Q K : Seq} {m r U C d j : ℕ} {L : List Test}

def Row (e : Seq) (r : ℕ) := ∃ P X Q m U C d j, Model e P X Q m r U C d j

def Target (e : Seq) := ∃ r, Row e r

def Supply (e : Seq) :=
  ∀ {f}, Above e f → ∀ A : ℕ, ∃ g r, Above f g ∧ Row g r ∧ A < r

theorem supply (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) (c : Target f) : Supply e := by
  intro g p N
  obtain ⟨y,t,b⟩ := maximize p (stages_stable N)
  obtain ⟨a,ha,ua⟩ := t.2
  by_contra! bad
  have safe : Safe Target y := by
    intro z q w
    obtain ⟨r,m⟩ := w
    have le := bad z r (t.trans q) m
    obtain ⟨P,X,Q,m,U,C,d,j,c⟩ := m
    have F0 : Fixed r z := ⟨U,C,d,j,c.row⟩
    have u : barrier (Fixed r) ∈ stages N :=
      List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨x',hx',ux'⟩ := q.2
    obtain ⟨z',p',k⟩ := escape_fixed hx' ux' F0
    have r0 : Safe (Fixed r) y := b (q.trans p') _ u k
    exact r0 q F0
  have w := (h.compare ha ua ((p.trans t).1.keep (stable_tests st))).1
  have se : Safe Target e := w (barrier Target) (by simp [tests,mem]) safe
  exact se v c

theorem Supply.levels (s : Supply e) (p : Above e f) (A n : ℕ) :
    ∃ g, Above f g ∧ Levels (Mark g) A n := by
  induction n generalizing f A with
  | zero =>
    obtain ⟨x,hx,u⟩ := p.2
    exact ⟨f,Above.refl hx u,Levels.nil _⟩
  | succ n ih =>
    obtain ⟨g,r,t,⟨_,_,_,_,_,_,_,_,c⟩,l⟩ := s p A
    obtain ⟨x,hx,u⟩ := t.2
    obtain ⟨g',p',m⟩ := row_mark c.row hx u
    obtain ⟨w,v,h⟩ := ih (p.trans (t.trans p')) r
    exact ⟨w,t.trans (p'.trans v),Levels.cons l (m.retain v) h⟩

theorem Supply.cold (s : Supply e) (p : Above e f) (k : ℕ) : ¬ Hot k f := by
  intro b
  obtain ⟨g,r,t,⟨_,_,_,_,_,_,_,_,c⟩,l⟩ := s p (k*(2*k+1))
  exact (cap c (b.retain t.1)).not_ge l.le

theorem Supply.zero (s : Supply e) (p : Above e f) (b : Bounded f) : ZeroRate f := by
  intro k pos
  by_contra! bad
  exact s.cold p k ⟨pos,b,bad⟩

theorem Supply.aperiodic (s : Supply e) (p : Above e f) {a : ℕ} (pos : 0<a) :
    ¬ Limit a f := by
  intro b
  obtain ⟨g,r,t,⟨_,_,_,_,_,_,_,_,c⟩,l⟩ := s p a
  obtain ⟨y,hy,u⟩ := t.2
  exact l.not_ge (period_cap c hy u pos (b.retain t.1))

theorem alternatives (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L) :
    Safe Target e ∨ Supply e := by
  by_cases a : Safe Target e
  · exact Or.inl a
  right
  unfold Safe at a
  push Not at a
  obtain ⟨f,v,c⟩ := a
  exact supply h st mem v c

theorem entropy_safe (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L) :
    Safe HLScopeFactors.Target e := by
  rintro f p ⟨⟨k,b⟩,P,X,Q,m,r,U,C,d,j,c⟩
  exact Supply.cold (supply h st mem p ⟨r,_,_,_,_,_,_,_,_,c⟩) p k b

def more (L : List Test) := barrier Target :: L

noncomputable def allTests (K : Seq) (L : List Test) := HLScopeTies.allTests K (more L)

theorem more_stable (st : Stable L) : Stable (more L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem all_stable (K : Seq) (st : Stable L) : Stable (allTests K L) :=
  HLScopeTies.all_stable K (more_stable st)

theorem mem (K : Seq) (L : List Test) : barrier Target ∈ allTests K L := by
  simp [allTests,HLScopeTies.allTests,HLScopeTies.more,HLScopeTile.allTests,HLScopeTile.more,
    HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra,more]

structure Remaining (K : Seq) (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeTies.Remaining K (more L) x e
  entropy : Safe HLScopeFactors.Target e
  branch : Safe Target e ∨ Supply e

theorem reduce (K : Seq) (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K L x e := by
  obtain ⟨x,e,h⟩ := HLScopeTies.reduce K (more_stable st) hp hu
  have t : Compared (allTests K L) x e :=
    h.prior.prior.prior.prior.prior.prior.prior.prior.prior.first.compared
  exact ⟨x,e,h,entropy_safe t (all_stable K st) (mem K L),
    alternatives t (all_stable K st) (mem K L)⟩

theorem noDivergentOrbit_iff (K : Seq) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeTies.noDivergentOrbit_iff K (more_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce K st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms supply
#print axioms Supply.levels
#print axioms Supply.zero
#print axioms Supply.aperiodic
#print axioms entropy_safe
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLScopeThin
