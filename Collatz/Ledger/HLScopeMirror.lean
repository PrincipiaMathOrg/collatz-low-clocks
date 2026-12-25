import Collatz.Ledger.HLScopeTwoAct

/-! # Reflected two-window visitors and finite termination -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open HLScopeRange (Bounded)
open HLScopeDecay HLScopeTerminal
open HLScopeDichotomy (plus minus out)
open HLScopeTwoRoot (F rate Root)
open HLScopeField (Light)

variable {x e f : Seq} {U H D J r c d j : ℕ} {L : List Test} {z : F}

structure Window (e : Seq) (U H D J : ℕ) : Prop where
  bounded : Bounded e
  weak : Weak U D e
  strong : Strong (U+H) (D+J) e
  exact : ∀ i, date e (i+U)=date e i+U+D ∨ date e (i+(U+H))=date e i+(U+H)+(D+J)
  strict : ∀ i, e i < e (i+U)+e (i+(U+H))

theorem Window.mono (a : Window e U H D J) : StrictMono (out e U H D) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := a.strict i
  have := a.exact i
  unfold out
  rw [show i+1+(U+H)=i+(U+H)+1 by omega,show i+1+U=i+U+1 by omega,date,date,date]
  omega

theorem Window.powers (a : Window e U H D J) (i : ℕ) :
    dot (plus U H J) (power e) i = dot (minus U H D J) (power e) i + 1*2^(out e U H D i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases a.exact i with h|h
  · rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=date e (i+(U+H)) by omega,
      show H+J+date e (i+U)=U+H+D+J+date e i by omega,add_comm]
  rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+D)=H+J+date e (i+U) by omega,
    show date e (i+(U+H))=U+H+D+J+date e i by omega]

theorem Window.schedule (a : Window e U H D J) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    Schedule x e (plus U H J) (minus U H D J) (U+H) 1 (out e U H D) := by
  refine ⟨hx,?_,?_,?_,by decide,a.mono,a.powers,?_⟩
  · simp [Fits,plus]
  · simp [Fits,minus]
  · simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
    have b := a.strong.positive hx u
    rw [← Nat.add_assoc (U+H) D J] at b
    exact b.trans_lt (Nat.lt_add_of_pos_right (by positivity))
  · simp [Nat.ModEq,Nat.mod_one]

theorem Window.visit (a : Window e U H D J) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) {F : Type} [Field F] [CharZero F] {z : F}
    (q : z^(U+H)+2^J*z^U=2^(D+J)) :
    ∃ f, Above e f ∧ HLScopeField.Light (2*z) f := by
  have v := a.schedule hx u
  have p := v.admissible (HLScopeCommon.pos_shift hx 0) u
  refine ⟨_,⟨HLAllPrimes.schedule v,_,p.output,p.unbounded u⟩,
    HLScopeField.entry v a.bounded ?_⟩
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero,mul_pow]
  rw [show U+H+D+J=U+H+(D+J) by omega,pow_add (2:F) (U+H) (D+J),
    pow_add (2:F) H J,pow_add (2:F) U H]
  linear_combination (2:F)^U*2^H*q

def Good (r j : ℕ) (z : F) :=
  HLScopeTwoRoot.Unit r z ∧ (rate r z=1 ∨ rate r z^j≠1)

structure Row (e : Seq) (r U c d j : ℕ) : Prop where
  pr : 0 < r
  pu : 0 < U
  pc : 0 < c
  pj : 0 < j
  small : j ≤ d
  grid : U+c=r*d
  win : Window e U (r*j) d j
  unit : ∀ {x z}, Marks x e → HasUnboundedOrbit (x 0) → Good r j z → ¬ Light (2*z) e

theorem Row.gain (a : Row e r U c d j) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ∃ z g, Root r U d j z ∧ Good r j z ∧ Above e g ∧ Light (2*z) g := by
  obtain ⟨t,q,b,h⟩ := HLScopeTwoRoot.entry a.pr a.pc a.pj a.grid
  obtain ⟨g,v,l⟩ := a.win.visit hx u (z:=t) q
  refine ⟨t,g,q,⟨b,?_⟩,v,l⟩
  by_cases t0 : c=r
  · exact Or.inl (h t0)
  exact Or.inr (q.own b a.grid t0)

def key (r j : ℕ) : Test where
  holds f := ∃ z, Good r j z ∧ Light (2*z) f
  tail := by
    rintro e ⟨z,h,l⟩ i
    exact ⟨z,h,(fieldTest (2*z)).tail l i⟩
  signed := by
    rintro x e p q d D w a ⟨z,h,l⟩
    exact ⟨z,h,HLScopeField.transfer a l⟩

def table (r N : ℕ) := (List.range (N+1)).map (key r)

theorem key_stable (r j : ℕ) : Prefix (key r j) := by
  rintro e ⟨z,h,l⟩ i
  exact ⟨z,h,field_prefix (mul_ne_zero two_ne_zero h.1.nz) l i⟩

theorem stable (r N : ℕ) : Stable (table r N) := by
  intro t m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact key_stable _ _

def Fixed (r : ℕ) (e : Seq) : Prop := ∃ U c d j, Row e r U c d j

theorem escape_fixed (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (a : Fixed r e) :
    ∃ f, Above e f ∧ Safe (Fixed r) f := by
  obtain ⟨U,C,D,J,b⟩ := a
  by_cases wide : ∃ f v c d j, Above e f ∧ Row f r v c d j ∧ r < c
  · obtain ⟨f,v,c,d,j,h,t,gt⟩ := wide
    obtain ⟨y,hy,uy⟩ := h.2
    obtain ⟨w,g,q,hg,p,l⟩ := t.gain hy uy
    refine ⟨g,h.trans p,?_⟩
    intro e' v a
    obtain ⟨_,_,_,j',k⟩ := a
    obtain ⟨x',hx',ux'⟩ := v.2
    exact k.unit hx' ux' (z:=w) ⟨hg.1,Or.inr (q.all hg.1 t.grid gt k.pj)⟩
      (v.1 (fieldTest (2*w)) (field_prefix (mul_ne_zero two_ne_zero hg.1.nz)) l)
  have den := b.win.strong.lower hx (Nat.add_pos_left b.pu _) b.win.bounded
  let N := r*(D+J)
  obtain ⟨f,h,m⟩ := maximize (Above.refl hx u) (stable r N)
  refine ⟨f,h,?_⟩
  intro e' p a
  obtain ⟨v,c,d,j,k⟩ := a
  obtain ⟨x',hx',ux'⟩ := p.2
  have v0 : c ≤ r := le_of_not_gt (fun gt => wide ⟨_,_,_,_,_,h.trans p,k,gt⟩)
  have w := k.win.weak.ratio (den.retain (h.trans p).1)
  have dv : d*C ≤ c*(D+J) := by
    have a0 := congrArg (· * d) b.grid
    have a1 := congrArg (· * (D+J)) k.grid
    nlinarith only [a0,a1,w]
  have sm : j ≤ N := k.small.trans ((Nat.le_mul_of_pos_right _ b.pc).trans
    (dv.trans (Nat.mul_le_mul_right _ v0)))
  have t : key r j ∈ table r N := List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  obtain ⟨w',g,_,hg,q,l⟩ := k.gain hx' ux'
  obtain ⟨z',good,light⟩ := p.1.keep (stable r N) _ t (m (p.trans q) _ t ⟨w',hg,l⟩)
  exact k.unit hx' ux' good light

def Deep (e : Seq) (r U d : ℕ) : Prop :=
  ∀ {x B a z}, Marks x e → HasUnboundedOrbit (x 0) → U ≤ B*d →
    2*B < a → a < r → HLScopeTwoRoot.Unit a z → ¬ Light (2*z) e

def Target (e : Seq) : Prop := ∃ r U c d j, Row e r U c d j ∧ Deep e r U d

theorem compact (pd : 0 < d) (w : r*d ≤ 2*U) : Deep e r U d := by
  intro x B a z hx u h b t v l
  have p : 2*B < r := b.trans t
  nlinarith only [Nat.mul_lt_mul_of_pos_right p pd,w,h]

def stages (N : ℕ) := (List.range (N+1)).map (fun r => barrier (Fixed r))

theorem stages_stable (N : ℕ) : Stable (stages N) := by
  intro t ht
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  exact barrier_stable _

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (v : Above e f) : ¬ Target f := by
  rintro ⟨r,U,C,D,J,b,entry⟩
  obtain ⟨y,hy,uy⟩ := v.2
  let B := U+r*J
  have den := b.win.strong.lower hy (Nat.add_pos_left b.pu _) b.win.bounded
  have cap : ∃ g N, Above f g ∧
      ∀ {w R u c d j}, Above g w → Row w R u c d j → Deep w R u d → R≤N := by
    by_cases p : ∃ g a u c d j, Above f g ∧ Row g a u c d j ∧ 2*B<a
    · obtain ⟨g,a,u,c,d,j,t,k,q⟩ := p
      obtain ⟨x',hx',ux'⟩ := t.2
      obtain ⟨w,g',_,good,z,l⟩ := k.gain hx' ux'
      refine ⟨g',a,t.trans z,?_⟩
      intro h R U' c' d' j' p' k' deep
      by_contra! gt
      obtain ⟨y',hy',uy'⟩ := p'.2
      have le := k'.win.weak.ratio (den.retain ((t.trans z).trans p').1)
      have ub : U' ≤ B*d' := (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ b.pj)).trans le
      exact deep hy' uy' ub q gt good.1
        (p'.1 (fieldTest (2*w)) (field_prefix (mul_ne_zero two_ne_zero good.1.nz)) l)
    exact ⟨f,2*B,Above.refl hy uy,fun v w _ => le_of_not_gt
      (fun g => p ⟨_,_,_,_,_,_,v,w,g⟩)⟩
  obtain ⟨g,N,t,k⟩ := cap
  apply close h st mem v t (stages_stable N) _ ⟨r,U,C,D,J,b,entry⟩
  intro w p a
  obtain ⟨a,u,c,d,j,row,deep⟩ := a
  obtain ⟨x',hx',ux'⟩ := p.2
  have F0 : Fixed a w := ⟨u,c,d,j,row⟩
  have m : barrier (Fixed a) ∈ stages N :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le (k p row deep)),rfl⟩
  obtain ⟨g',a',b'⟩ := escape_fixed hx' ux' F0
  exact ⟨_,m,fun no => no (Above.refl hx' ux') F0,g',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier Target ∈ L)
    (i : ℕ) : ¬ Target (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

#print axioms Window.visit
#print axioms Row.gain
#print axioms escape_fixed
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeMirror
