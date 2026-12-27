import Collatz.Ledger.HLScopeSync

/-! # All positive-entropy reflected models at a single comparison -/

namespace CollatzConjecture.HLScopeFactors

open HLPriority HLScopeFilter HLRestartPrice HLScopeTerminal
open HLScopeMirror (Model stages stages_stable Fixed escape_fixed)

variable {x e f P X Q K : Seq} {m r U C d j : ℕ} {L : List Test}

def Positive (e : Seq) := ∃ k, Hot k e

def ZeroRate (e : Seq) :=
  ∀ k : ℕ, 0 < k → ∃ M : ℕ, ∀ n, count e (k*n) ≤ M*2^n

def Target (e : Seq) :=
  Positive e ∧ ∃ P X Q m r U C d j, Model e P X Q m r U C d j

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) : ¬ Target f := by
  rintro ⟨⟨k,b⟩,m⟩
  obtain ⟨_,y,t⟩ := v.2
  let N := k*(2*k+1)
  apply close h st mem v (Above.refl y t) (stages_stable N) _ ⟨⟨k,b⟩,m⟩
  intro g p w
  obtain ⟨_,P,X,Q,m,r,U,C,d,j,a⟩ := w
  have l : r < N := cap a (b.retain p.1)
  obtain ⟨x',hx',ux'⟩ := p.2
  have F0 : Fixed r g := ⟨U,C,d,j,a.row⟩
  have q : barrier (Fixed r) ∈ stages N :=
    List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩
  obtain ⟨g',a',b'⟩ := escape_fixed hx' ux' F0
  exact ⟨_,q,fun no => no (Above.refl hx' ux') F0,g',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (i : ℕ) : ¬ Target (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

theorem zero_of_model (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) (c : Model f P X Q m r U C d j) : ZeroRate f := by
  intro k pos
  by_contra! bad
  exact no_above h st mem v ⟨⟨k,pos,c.src.bounded,bad⟩,_,_,_,_,_,_,_,_,_,c⟩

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
  safe : Safe Target e
  complexity : ∀ {f P X Q m r U C d j}, Above e f →
    Model f P X Q m r U C d j → ZeroRate f

theorem reduce (K : Seq) (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining K L x e := by
  obtain ⟨x,e,h⟩ := HLScopeTies.reduce K (more_stable st) hp hu
  have t : Compared (allTests K L) x e :=
    h.prior.prior.prior.prior.prior.prior.prior.prior.prior.first.compared
  exact ⟨x,e,h,fun a => no_above t (all_stable K st) (mem K L) a,
    fun a c => zero_of_model t (all_stable K st) (mem K L) a c⟩

theorem noDivergentOrbit_iff (K : Seq) (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining K L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeTies.noDivergentOrbit_iff K (more_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce K st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms no_above
#print axioms zero_of_model
#print axioms all_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLScopeFactors
