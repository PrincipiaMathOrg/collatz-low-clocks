import Collatz.Ledger.HLRestartBridge

/-!
# Actual equal-score multiplicities through a large gap

A free unit parent in each of r inverse places, with a two-step
clock fill at the start, gives exponentially many odd unit visitors
at every sufficiently long clock, in the same odd phase. This
includes an interval of preceding actual scores and discounts
before each large exponent.
-/

namespace CollatzConjecture.HLRestartCrowd

open Function Erdos1135.Tao HLPhaseBudget

variable {a x y z m r H q j : ℕ} {b : ℤ}

def Legal (y e : ℕ) : Prop := (2^e*y)%9=4 ∨ (2^e*y)%9=7

instance (y e : ℕ) : Decidable (Legal y e) := by unfold Legal; infer_instance

theorem legal_mod (e : ℕ) (h : y%9=z%9) : Legal y e ↔ Legal z e := by
  have t : y ≡ z [MOD 9] := h
  have u : (2^e*y)%9=(2^e*z)%9 := t.mul_left (2^e)
  unfold Legal
  rw [u]

theorem period (y e q : ℕ) : Legal y (e+6*q) ↔ Legal y e := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih,show e+6*(q+1)=e+6*q+6 by omega]
    unfold Legal
    rw [pow_add _ _ 6,mul_right_comm]
    norm_num
    omega

theorem paired : ∀ y : Fin 9, y.val%3≠0 → ∃ i j : Fin 7,
    0 < i.val ∧ i.val < j.val ∧ Legal y.val i.val ∧ Legal y.val j.val := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem fill_table : ∀ y : Fin 27, ∀ t : Fin 6, y.val%3≠0 → ∃ e : Fin 13,
    0<e.val ∧ Legal y.val e.val ∧
      Legal ((2^e.val*y.val-1)/3) (13+t.val-e.val) := by
  decide

theorem fill (o : Odd y) (u : ¬ 3 ∣ y) (h : 13 ≤ H) :
    ∃ x, Odd x ∧ ¬ 3 ∣ x ∧ syracuse (syracuse x)=y ∧
      syracuseExponent x+syracuseExponent (syracuse x)=H := by
  obtain ⟨e,l,w,v⟩ := fill_table ⟨y%27,by omega⟩ ⟨(H-13)%6,by omega⟩ (by dsimp; omega)
  dsimp at w v
  have t : Legal y e.val :=
    (legal_mod _ (show y%9=y%27%9 by omega)).mpr w
  obtain ⟨z,p,s,c,d⟩ := (exists_syracuse_odd_unit_parent_at_exponent_iff o l).mpr t
  have eq := two_pow_syracuseExponent_mul_syracuse z
  rw [d,c] at eq
  have b : y ≡ y%27 [MOD 27] := by change y%27=y%27%27; simp
  have a₁ : (2^e.val*y)%27=(2^e.val*(y%27))%27 := b.mul_left (2^e.val)
  have a₂ : z%9=((2^e.val*(y%27)-1)/3)%9 := by omega
  have pt : Legal z (H-e.val) := by
    have hi : e.val<13 := e.isLt
    rw [show H-e.val=13+(H-13)%6-e.val+6*((H-13)/6) by omega,period,
      legal_mod _ a₂]
    exact v
  obtain ⟨x,m,n,q,g⟩ := (exists_syracuse_odd_unit_parent_at_exponent_iff p
    (show 0 < H-e.val by have := e.isLt; omega)).mpr pt
  exact ⟨x,m,n,by rwa [q],by rw [g,q,d]; have := e.isLt; omega⟩

#print axioms period
#print axioms paired
#print axioms fill_table
#print axioms fill

abbrev Pick (m : ℕ) := Fin m × Bool
abbrev Family (m r : ℕ) := Fin r → Pick m

theorem branch (o : Odd y) (u : ¬ 3 ∣ y) (m : ℕ) :
    ∃ w : Pick m → ℕ, Injective w ∧ ∀ s, Odd (w s) ∧ ¬ 3 ∣ w s ∧
      syracuse (w s)=y ∧ syracuseExponent (w s) ≤ 6*m := by
  obtain ⟨i,j,l,t,v,g⟩ := paired ⟨y%9,by omega⟩ (by dsimp; omega)
  dsimp at v g
  let e : Pick m → ℕ := fun s => (if s.2 then i.val else j.val)+6*s.1.val
  have p (s : Pick m) : 0<e s := by unfold e; split <;> omega
  have q (s : Pick m) : e s ≤ 6*m := by
    have := j.isLt
    have h := s.1.isLt
    unfold e
    split <;> omega
  have le (s : Pick m) : Legal y (e s) := by
    unfold e
    rw [period,legal_mod _ (show y%9=y%9%9 by simp)]
    split
    · exact v
    exact g
  choose w odd unit returns clock using fun s =>
    (exists_syracuse_odd_unit_parent_at_exponent_iff o (p s)).mpr (le s)
  refine ⟨w,?_,fun s => ⟨odd s,unit s,returns s,by rw [clock]; exact q s⟩⟩
  intro s r h
  have he : e s=e r := by rw [← clock,← clock,h]
  have := j.isLt
  rcases s with ⟨a,_|_⟩ <;> rcases r with ⟨b,_|_⟩ <;>
    simp only [e,Bool.false_eq_true,ite_false,ite_true] at he <;>
    simp <;> omega

#print axioms branch

def clock (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => clock x r+syracuseExponent (syracuse^[r] x)

structure Path (x y r H : ℕ) : Prop where
  odd : Odd x
  unit : ¬ 3 ∣ x
  hit : syracuse^[r] x=y
  time : clock x r=H

theorem family (o : Odd y) (u : ¬ 3 ∣ y) (m r : ℕ) (h : 6*m*r+13 ≤ H) :
    ∃ w : Family m r → ℕ, Injective w ∧ ∀ s, Path (w s) y (r+2) H := by
  induction r generalizing y H with
  | zero =>
    obtain ⟨x,a,b,c,d⟩ := fill o u (by omega)
    exact ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨a,b,c,by simpa [clock] using d⟩⟩
  | succ r ih =>
    obtain ⟨w,v,z⟩ := branch o u m
    rw [Nat.mul_succ] at h
    choose f inj good using fun s => ih (z s).1 (z s).2.1
      (H:=H-syracuseExponent (w s)) (by have := (z s).2.2.2; omega)
    let g (s : Family m (r+1)) := f (s 0) (fun j => s j.succ)
    have t (s : Family m (r+1)) :
        Path (g s) (w (s 0)) (r+2) (H-syracuseExponent (w (s 0))) := good _ _
    refine ⟨g,?_,fun s => ⟨(t s).odd,(t s).unit,?_,?_⟩⟩
    · intro a b e
      have eq : a 0=b 0 := v ((t a).hit.symm.trans
        ((congrArg (syracuse^[r+2]) e).trans (t b).hit))
      unfold g at e
      rw [eq] at e
      have p := inj _ e
      funext i
      cases i using Fin.cases with
      | zero => exact eq
      | succ i => exact congrFun p i
    · rw [show r.succ+2=r+2+1 by omega,iterate_succ_apply',(t s).hit]
      exact (z _).2.2.1
    rw [show r.succ+2=r+2+1 by omega,clock,(t s).hit,(t s).time]
    have := (z (s 0)).2.2.2
    omega

#print axioms family

theorem ticks (o : Odd x) (r : ℕ) :
    Odd (syracuse^[r] x) ∧
    shortcutStep^[clock x r] x=syracuse^[r] x ∧
    shortcutOddCount (clock x r) x=r ∧ r ≤ clock x r := by
  induction r with
  | zero => exact ⟨o,rfl,rfl,le_rfl⟩
  | succ r ih =>
    obtain ⟨p,h,u,l⟩ := ih
    obtain ⟨v,g⟩ := shortcut_syracuse_return p
    rw [clock,iterate_succ_apply',shortcutOddCount_add,h,u,g]
    refine ⟨syracuse_odd _,?_,rfl,by have := syracuseExponent_pos_of_odd p; omega⟩
    rw [Nat.add_comm,iterate_add_apply,h,v]

theorem Path.priced (v : Path z (syracuse^[r] x) r H) (p : Point a b x)
    (esc : HasUnboundedOrbit a) (e : clock x r=H+q) :
    Point a b z ∧ 2^q*K z=K x := by
  obtain ⟨_,t,c,_⟩ := ticks p.odd r
  obtain ⟨_,w,u,_⟩ := ticks v.odd r
  have v₀ := (shortcutOddOffset_iff_of_iterate (a:=a) (b:=b) (n:=x) (clock x r)).mpr p.phase
  have p₀ : ShortcutOddOffset a z b := by
    apply (shortcutOddOffset_iff_of_iterate (clock z r)).mp
    rw [t,c] at v₀
    rwa [w,u,v.hit]
  have f := shortcutLimitScore_iterate_eq_gain_mul p.odd.pos (p.phase.hasUnboundedOrbit esc)
    (clock x r)
  have g := shortcutLimitScore_iterate_eq_gain_mul v.odd.pos (p₀.hasUnboundedOrbit esc)
    (clock z r)
  rw [t,c,e,pow_add] at f
  rw [w,u,v.time,v.hit] at g
  refine ⟨⟨v.odd,v.unit,p₀⟩,?_⟩
  have j := g.symm.trans f
  field_simp at j
  rw [mul_comm]
  exact j

def Rich (a : ℕ) (b : ℤ) (x m r q : ℕ) : Prop :=
  ∃ w : Family m r → ℕ, Injective w ∧ ∀ s,
    Point a b (w s) ∧ 2^q*K (w s)=K x ∧
    syracuse^[r+2] (w s)=syracuse^[r+2] x

theorem rich (p : Point a b x) (esc : HasUnboundedOrbit a)
    (h : 6*m*r+13+q ≤ clock x (r+2)) : Rich a b x m r q := by
  obtain ⟨w,v,g⟩ := family (ticks p.odd (r+2)).1
    (by rw [iterate_succ_apply']; exact syracuse_phase_unit _) m r
    (H:=clock x (r+2)-q) (by omega)
  refine ⟨w,v,fun s => ?_⟩
  obtain ⟨u,j⟩ := (g s).priced p esc (q:=q) (by omega)
  exact ⟨u,j,(g s).hit⟩

theorem high (p : Point a b x) (esc : HasUnboundedOrbit a)
    (h : 6*m*r+12+q ≤ syracuseExponent (syracuse^[r+1] x)+r) :
    Rich a b x m r q := by
  have := (ticks p.odd (r+1)).2.2.2
  exact rich p esc (by rw [clock]; omega)

theorem interval (p : Point a b x) (esc : HasUnboundedOrbit a) (l : r+1 ≤ j)
    (h : 6*m*r+12+q ≤ syracuseExponent (syracuse^[j] x)+r) :
    Rich a (b+↑(j-(r+1))) (syracuse^[j-(r+1)] x) m r q := by
  have t : Point a (b+↑(j-(r+1))) (syracuse^[j-(r+1)] x) := by
    simpa only [Nat.zero_add, Nat.cast_zero, add_zero] using
      Point.iter (b:=b) (i:=0) (x:=x) (a:=a) (by simpa using p) (j-(r+1))
  apply high t esc
  rw [← iterate_add_apply, Nat.add_sub_of_le l]
  exact h

theorem size (m r : ℕ) : Fintype.card (Family m r)=(2*m)^r := by
  simp [Family, Pick, Nat.mul_comm]

#print axioms ticks
#print axioms Path.priced
#print axioms rich
#print axioms high
#print axioms interval
#print axioms size

end CollatzConjecture.HLRestartCrowd
