import Collatz.Ledger.HLScopeTileCode

/-! # Countably many reflected tile alphabets at one comparison -/

namespace CollatzConjecture.HLScopeTile

open HLPriority HLScopeFilter HLRestartPrice HLScopeTerminal
open HLScopeDecay
open HLScopeTwoRoot (F)
open HLScopeMirror (Model Cluster Row Fixed stages stages_stable escape_fixed)
open HLScopeField (Light)

variable {x e f P X Q A R : Seq} {m t b U r C d j p q : ℕ} {L : List Test}

def Deep (e : Seq) (r U d : ℕ) :=
  ∀ {x b t z y}, Marks x e → HasUnboundedOrbit (x 0) → U ≤ b*d →
    2*b < t → HLScopeTwoRoot.Unit t z → Carries z y → 1 < y → 2 < y^r → ¬ Light (2*z) e

def Fit (e : Seq) (U d : ℕ) := ∀ {x}, Marks x e → HasUnboundedOrbit (x 0) → d ≤ U

def Target (e : Seq) :=
  ∃ r U C d j, Row e r U C d j ∧ Fit e U d ∧ Deep e r U d

theorem target (c : Model e P X Q m r U C d j) (w : Binary Q m) : Target e :=
  ⟨_,_,_,_,_,c.row,fun hx u => fits c hx u,
    fun hx u => decode c hx u w⟩

theorem cluster (c : Cluster e P R A r p q j) : Target e :=
  target c.model (cluster_binary c)

theorem gain (c : Row e r U C d j) (k : Fit e U d)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (big : 2*U < r*d) :
    ∃ z y g, HLScopeTwoRoot.Unit r z ∧ Carries z y ∧ 1 < y ∧ Above e g ∧ Light (2*z) g := by
  obtain ⟨y,v,h⟩ := HLScopeDichotomy.param (r*j) (c.pj.trans_le c.small) c.pj (k hx u)
  obtain ⟨z,p,b,w,t⟩ := HLScopeConjugate.conjugate c.pu c.pr c.pj big v h
  obtain ⟨g,f,l⟩ := c.win.visit hx u (z:=z) p
  exact ⟨z,w,g,b,t.2,t.1,f,l⟩

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) : ¬ Target f := by
  rintro ⟨r,U,C,D,J,b,s,entry⟩
  obtain ⟨y,hy,uy⟩ := v.2
  let B := U+r*J
  have den := b.win.strong.lower hy (Nat.add_pos_left b.pu _) b.win.bounded
  have ub {g a u c d j} (p : Above f g) (t : Row g a u c d j) : u ≤ B*d := by
    have le := t.win.weak.ratio (den.retain p.1)
    exact (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ b.pj)).trans le
  have cap : ∃ g N, Above f g ∧
      ∀ {w R u c d j}, Above g w → Row w R u c d j → Fit w u d → Deep w R u d → R ≤ N := by
    by_cases p : ∃ g a u c d j, Above f g ∧ Row g a u c d j ∧ Fit g u d ∧ 2*B < a
    · obtain ⟨g,a,u,c,d,j,t,k,l,q⟩ := p
      obtain ⟨x',hx',ux'⟩ := t.2
      have big : 2*u < a*d := by
        nlinarith only [ub t k,Nat.mul_lt_mul_of_pos_right q (k.pj.trans_le k.small)]
      obtain ⟨z,y,g',un,rel,py,zg,light⟩ := gain k l hx' ux' big
      obtain ⟨N,pow⟩ := pow_unbounded_of_one_lt (2:ℝ) py
      refine ⟨g',N,t.trans zg,?_⟩
      intro w R U' c' d' j' p' k' _ deep
      by_contra! gt
      obtain ⟨y',hy',uy'⟩ := p'.2
      have lt : 2 < y^R := pow.trans (pow_lt_pow_right₀ py gt)
      exact deep hy' uy' (ub ((t.trans zg).trans p') k') q un rel py lt
        (p'.1 (fieldTest (2*z)) (field_prefix (mul_ne_zero two_ne_zero un.nz)) light)
    exact ⟨f,2*B,Above.refl hy uy,fun v w fit _ => le_of_not_gt
      (fun g => p ⟨_,_,_,_,_,_,v,w,fit,g⟩)⟩
  obtain ⟨g,N,t,k⟩ := cap
  apply close h st mem v t (stages_stable N) _ ⟨r,U,C,D,J,b,s,entry⟩
  intro w p a
  obtain ⟨a,u,c,d,j,row,fit,deep⟩ := a
  obtain ⟨x',hx',ux'⟩ := p.2
  have F0 : Fixed a w := ⟨u,c,d,j,row⟩
  have m : barrier (Fixed a) ∈ stages N :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le (k p row fit deep)),rfl⟩
  obtain ⟨g',a',b'⟩ := escape_fixed hx' ux' F0
  exact ⟨_,m,fun no => no (Above.refl hx' ux') F0,g',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (i : ℕ) : ¬ Target (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

def more (L : List Test) := barrier Target :: L

noncomputable def allTests (L : List Test) := HLScopeMirror.allTests (more L)

theorem more_stable (st : Stable L) : Stable (more L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem all_stable (st : Stable L) : Stable (allTests L) :=
  HLScopeMirror.all_stable (more_stable st)

theorem mem (L : List Test) : barrier Target ∈ allTests L := by
  simp [allTests,HLScopeMirror.allTests,HLScopeMirror.more,HLScopeWide.allTests,HLScopeWide.more,
    HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,
    HLScopeBands.suite,HLScopeBands.extra,HLScopeMali.suite,HLScopeMali.extra,more]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeMirror.Remaining (more L) x e
  terminal : ∀ i, ¬ Target (fun n => e (i+n))
  binary : ∀ i P X Q m r U C d j, Binary Q m →
    ¬ Model (fun n => e (i+n)) P X Q m r U C d j
  word : ∀ i P R A r p q j, ¬ Cluster (fun n => e (i+n)) P R A r p q j

theorem reduce (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeMirror.reduce (more_stable st) hp hu
  have t : Compared (allTests L) x e :=
    h.prior.prior.prior.prior.prior.prior.prior.first.compared
  have no := no_tail t (all_stable st) (mem L)
  exact ⟨x,e,h,no,fun i _ _ _ _ _ _ _ _ _ b c => no i (target c b),
    fun i _ _ _ _ _ _ _ c => no i (cluster c)⟩

theorem noDivergentOrbit_iff (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeMirror.noDivergentOrbit_iff (more_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms target
#print axioms cluster
#print axioms gain
#print axioms no_above
#print axioms all_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLScopeTile
