import Collatz.Ledger.HLScopeClock

/-! # Reading short pulse spacings from a finite forward block -/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLScopeFactors
open HLScopeMirror (Model cover)
open HLScopeWide (extra Pulse)

variable {e P X Q : Seq} {m r U C d j n i k a b g : ℕ}

def Short (e : Seq) (r i g : ℕ) := 0 < g ∧ g < r ∧ e i=2 ∧ e (i+g)=2 ∧
  ∀ t, 0 < t → t < g → e (i+t)=1

theorem Short.move (v : Short e r (i+a) g) (h : read e n i=read e n k)
    (l : a+r ≤ n) : Short e r (k+a) g := by
  obtain ⟨p,q,y,z,w⟩ := v
  refine ⟨p,q,(get h a (by omega)).symm.trans y,?_,?_⟩
  · rwa [Nat.add_assoc,← get h _ (by omega),← Nat.add_assoc]
  intro t p b
  rw [Nat.add_assoc,← get h _ (by omega),← Nat.add_assoc]
  exact w t p b

theorem at_event (c : Model e P X Q m r U C d j) (a : ℕ) :
    ∃ g, Short e r (P (Q a)) g ∧ g+extra X Q a=r := by
  obtain ⟨g,h,q⟩ := c.short a
  have := c.pos a
  have : P (Q a)<P (Q a+1) := c.src.inc (Nat.lt_succ_self _)
  exact ⟨_,⟨by omega,by omega,c.src.two _,q ▸ c.src.two (Q a+1),
    fun t p u => c.src.one (Q a) _ (by omega) (by omega)⟩,h⟩

theorem of_short (c : Model e P X Q m r U C d j) (v : Short e r i g) :
    ∃ a, P (Q a)=i ∧ g+extra X Q a=r := by
  obtain ⟨p,y,h,t,l⟩ := v
  obtain ⟨k,u,w⟩ := c.src.cover i
  have eq : P k=i := u.eq_or_lt.resolve_right (fun a => by
    have := c.src.one k _ a w
    omega)
  have z : P (k+1)=i+g := by
    rcases lt_trichotomy (P (k+1)) (i+g) with a|a|a
    · have m := l (P (k+1)-i) (by omega) (by omega)
      rw [Nat.add_sub_of_le w.le,c.src.two] at m
      omega
    · exact a
    have := c.src.one k (i+g) (by omega) a
    omega
  obtain ⟨b,s,u⟩ := cover c.inc c.start k
  have b0 : Q b=k := s.eq_or_lt.resolve_right (fun a => by
    have := c.long a u
    omega)
  obtain ⟨a,h,q⟩ := c.short b
  rw [b0] at q
  exact ⟨b,by rw [b0,eq],by omega⟩

theorem event_inc (c : Model e P X Q m r U C d j) :
    StrictMono (fun i => P (Q i)) := c.src.inc.comp c.inc

theorem event_step (c : Model e P X Q m r U C d j) (i : ℕ) :
    P (Q (i+1)) ≤ P (Q i)+r*(d+j) := by
  have h := c.spans i
  have t := c.inc.monotone (show i+1 ≤ i+m by have := c.pm; omega)
  exact (c.src.inc.monotone (show Q (i+1) ≤ Q i+(d+j) by omega)).trans
    (pulse_rise c (Q i) (d+j))

theorem waiting (c : Model e P X Q m r U C d j)
    (v : Next (fun i => P (Q i)) n a) : P (Q a) ≤ n+r*(d+j) := by
  cases a with
  | zero => simp [c.start,c.src.zero]
  | succ a =>
    have h : P (Q a) < n := v.2 a (by omega)
    exact (event_step c a).trans (Nat.add_le_add_right h.le _)

theorem locate (c : Model e P X Q m r U C d j)
    (h : read e n i=read e n k) (w : P (Q a)=i+b) (u : b+r ≤ n) :
    ∃ t, P (Q t)=k+b ∧ extra X Q a=extra X Q t := by
  obtain ⟨g,q,s⟩ := at_event c a
  rw [w] at q
  obtain ⟨t,z,r⟩ := of_short c (q.move h u)
  exact ⟨t,z,by omega⟩

theorem locate_next (c : Model e P X Q m r U C d j)
    (h : read e n i=read e n k) (v : Next (fun i => P (Q i)) i a)
    (u : P (Q a)+r ≤ i+n) :
    ∃ t b, P (Q a)=i+b ∧ P (Q t)=k+b ∧ Next (fun i => P (Q i)) k t ∧
      extra X Q a=extra X Q t := by
  obtain ⟨b,w⟩ := Nat.exists_eq_add_of_le v.1
  change P (Q a)=i+b at w
  obtain ⟨t,z,l⟩ := locate c h w (by omega)
  refine ⟨t,b,w,z,⟨by simpa only using (show k ≤ P (Q t) by omega),?_⟩,l⟩
  intro g p
  change P (Q g) < k
  by_contra! bad
  have g0 : P (Q g)<P (Q t) := event_inc c p
  obtain ⟨a',h'⟩ := Nat.exists_eq_add_of_le bad
  obtain ⟨j,e,_⟩ := locate c h.symm h' (by omega)
  have t' : j < a := (event_inc c).lt_iff_lt.mp (show P (Q j)<P (Q a) by omega)
  have : P (Q j) < i := v.2 j t'
  omega

theorem track (c : Model e P X Q m r U C d j)
    (h : read e n i=read e n k)
    (v : Next (fun i => P (Q i)) i a) (w : Next (fun i => P (Q i)) k b)
    (l : r*(d+j)*(m+1)+r ≤ n) :
    P (Q a)+k=P (Q b)+i ∧ ∀ t, t < m → extra X Q (a+t)=extra X Q (b+t) := by
  have e : Next (fun i => P (Q i)) i a := v
  have y (t) (p : t ≤ m) : P (Q (a+t))+k=P (Q (b+t))+i ∧
      P (Q (a+t)) ≤ i+r*(d+j)*(t+1) ∧ extra X Q (a+t)=extra X Q (b+t) := by
    induction t with
    | zero =>
      have g := waiting c v
      have z : r*(d+j) ≤ r*(d+j)*(m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      obtain ⟨t,u,s,w',N,y⟩ := locate_next c h e (by omega)
      have t0 : t=b := by
        have : k ≤ P (Q b) := w.1
        have : k ≤ P (Q t) := N.1
        rcases lt_trichotomy t b with ht|ht|ht
        · have v : P (Q t) < k := w.2 t ht
          omega
        · exact ht
        have v : P (Q b) < k := N.2 b ht
        omega
      subst t
      simp only [Nat.add_zero,Nat.zero_add,mul_one]
      exact ⟨by omega,g,y⟩
    | succ t ih =>
      obtain ⟨e,d0,q⟩ := ih (by omega)
      have l0 := event_step c (a+t)
      have z : r*(d+j)*(t+1+1) ≤ r*(d+j)*(m+1) :=
        Nat.mul_le_mul_left (r*(d+j)) (Nat.succ_le_succ p)
      change P (Q (a+(t+1)))+k=P (Q (b+(t+1)))+i ∧
        P (Q (a+(t+1))) ≤ i+r*(d+j)*(t+1+1) ∧ extra X Q (a+(t+1))=extra X Q (b+(t+1))
      rw [← Nat.add_assoc a t 1,← Nat.add_assoc b t 1,Nat.mul_succ _ (t+1)]
      have v0 : P (Q (a+t+1)) ≤ i+r*(d+j)*(t+1)+r*(d+j) := by omega
      have h0 : P (Q (a+t+1))+r ≤ i+n := by
        rw [Nat.mul_succ _ (t+1)] at z
        omega
      have va : i ≤ P (Q a) := v.1
      have wb : k ≤ P (Q b) := w.1
      have la := c.src.inc.monotone (c.inc.monotone (Nat.le_add_right a t))
      have lb := c.src.inc.monotone (c.inc.monotone (Nat.le_add_right b t))
      have pa : P (Q (a+t)) < P (Q (a+t+1)) := event_inc c (Nat.lt_succ_self _)
      have pb : P (Q (b+t)) < P (Q (b+t+1)) := event_inc c (Nat.lt_succ_self _)
      obtain ⟨u,xa⟩ := Nat.exists_eq_add_of_le (show i≤P (Q (a+t+1)) by omega)
      obtain ⟨x,xb,a0⟩ := locate c h xa (by omega)
      have vx : b+t < x := (event_inc c).lt_iff_lt.mp (show P (Q (b+t))<P (Q x) by omega)
      have x0 : x=b+t+1 := by
        by_contra! g
        have p : P (Q (b+t+1)) < P (Q x) := event_inc c (by omega)
        obtain ⟨u',xb'⟩ := Nat.exists_eq_add_of_le (show k ≤ P (Q (b+t+1)) by omega)
        obtain ⟨l',p',_⟩ := locate c h.symm xb' (by omega)
        have l1 : a+t < l' := (event_inc c).lt_iff_lt.mp (show P (Q (a+t))<P (Q l') by omega)
        have l2 : l' < a+t+1 := (event_inc c).lt_iff_lt.mp
          (show P (Q l')<P (Q (a+t+1)) by omega)
        omega
      subst x
      exact ⟨by omega,by omega,a0⟩
  exact ⟨(y 0 (Nat.zero_le _)).1,fun t h => (y t h.le).2.2⟩

#print axioms Short.move
#print axioms of_short
#print axioms track

end CollatzConjecture.HLScopeClock
