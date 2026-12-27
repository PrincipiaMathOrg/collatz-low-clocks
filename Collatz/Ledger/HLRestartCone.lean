import Collatz.Ledger.HLRestartRaise

/-!
# Propagation of two different future answers in both phase directions

For any fixed odd horizon and threshold the visitor test is
preserved by a price increase. It propagates forward at factor
3/2, backward at 8/3, with the same test horizon in absolute
odd time.
-/

namespace CollatzConjecture.HLRestartCone

open Function Erdos1135.Tao HLPhaseBudget
open HLRestartRaise (Good View Same)

variable {a x y k t e B : ℕ} {b : ℤ} {v : ℝ} {P : Prop}

def Seen (a : ℕ) (b : ℤ) (v : ℝ) (k B : ℕ) (P : Prop) : Prop :=
  ∃ x, Odd x ∧ Visit a b x v ∧ (View B (syracuse^[k] x) ↔ P)

def Both (a : ℕ) (b : ℤ) (v : ℝ) (k B : ℕ) :=
  Seen a b v k B True ∧ Seen a b v k B False

theorem Seen.higher (g : Seen a b v k B P) (h : HasUnboundedOrbit a) (l : 2 ≤ B) (t : ℕ) :
    Seen a b (2^t*v) k B P := by
  obtain ⟨x,o,q,w⟩ := g
  obtain ⟨y,p,s,u⟩ := HLRestartRaise.raise h o q t
  exact ⟨y,p,s,(u B l k).symm.trans w⟩

theorem Seen.next (g : Seen a b v (k+1) B P) (h : HasUnboundedOrbit a) (l : 2 ≤ B) :
    Seen a (b+1) (3*v/2) k B P := by
  obtain ⟨x,o,q,w⟩ := g
  obtain ⟨s,m⟩ := Nat.exists_eq_succ_of_ne_zero (syracuseExponent_pos_of_odd o).ne'
  have u := (Visit.affine h o (syracuseExponent_pos_of_odd o)
    (two_pow_syracuseExponent_mul_syracuse x).symm (v:=v) (b:=b)
    (w:=3*v/2^syracuseExponent x) (by field_simp)).mpr q
  rw [iterate_succ_apply] at w
  have z : Seen a (b+1) (3*v/2^syracuseExponent x) k B P :=
    ⟨_,syracuse_odd _,u,w⟩
  rw [show 3*v/2=2^s*(3*v/2^syracuseExponent x) by rw [m,pow_succ]; field_simp]
  exact z.higher h l s

theorem parent (o : Odd x) (z : Visit a (b+1) x v)
    (w : View B (syracuse^[k] x) ↔ P) (h : HasUnboundedOrbit a) (l : 2 ≤ B)
    (u : (e=1 ∧ x%3=2) ∨ (e=2 ∧ x%3=1)) (t : ℕ) (lo : e ≤ t) :
    Seen a b (2^t*v/3) (k+1) B P := by
  let y := (2^e*x-1)/3
  have eq : 3*y+1=2^e*x := by
    unfold y
    rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num <;> omega
  have odd : Odd y := by
    rw [Nat.odd_iff]
    rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at eq <;> omega
  have v₀ := (Visit.affine h odd (by omega : 0 < e) eq
    (v:=2^e*v/3) (w:=v) (by ring)).mp z
  have hit := (two_pow_mul_odd_cancel (syracuse_odd _) o
    ((two_pow_syracuseExponent_mul_syracuse y).trans eq)).2
  have p : Seen a b (2^e*v/3) (k+1) B P :=
    ⟨_,odd,v₀,by rwa [iterate_succ_apply,hit]⟩
  rw [show (2:ℝ)^t*v/3=2^(t-e)*(2^e*v/3) by
    rw [←mul_div_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel lo]]
  exact p.higher h l _

theorem Seen.prev (g : Seen a (b+1) v k B P) (h : HasUnboundedOrbit a) (l : 2 ≤ B) :
    Seen a b (8*v/3) (k+1) B P := by
  obtain ⟨x,o,q,w⟩ := g
  rcases (show x%3=2 ∨ x%3=1 ∨ x%3=0 by omega) with p|p|p
  · have z := parent o q w h l (e:=1) (.inl ⟨rfl,p⟩) 3 (by decide)
    norm_num at z
    exact z
  · have z := parent o q w h l (e:=2) (.inr ⟨rfl,p⟩) 3 (by decide)
    norm_num at z
    exact z
  by_cases good : Good x
  · have z := (good.visit o h).mpr q
    have t := (good.same o B l k).symm.trans w
    have u := parent (by rw [Nat.odd_iff]; omega : Odd (2*x+1)) z t h l
      (e:=2) (.inr ⟨rfl,by omega⟩) 2 le_rfl
    rwa [show (2:ℝ)^2*(2*v)/3=8*v/3 by ring] at u
  rcases HLRestartRaise.split o good with ⟨y,s,rfl⟩|⟨y,s,d,rfl⟩
  · have z : Visit a (b+1) y (v/4) := (Visit.quad h s).mp (by
      rw [show 4*(v/4)=v by ring]; exact q)
    have t := (HLRestartRaise.sameQuad _ B l k).trans w
    have u := parent s z t h l (e:=1) (.inl ⟨rfl,by omega⟩) 5 (by decide)
    rwa [show (2:ℝ)^5*(v/4)/3=8*v/3 by ring] at u
  have z : Visit a (b+1) y (v/2) := (d.visit s h).mp (by
    rw [show 2*(v/2)=v by ring]; exact q)
  have t := (d.same s B l k).trans w
  have u := parent s z t h l (e:=2) (.inr ⟨rfl,by omega⟩) 4 (by decide)
  rwa [show (2:ℝ)^4*(v/2)/3=8*v/3 by ring] at u

theorem Both.higher (g : Both a b v k B) (h : HasUnboundedOrbit a) (l : 2 ≤ B) (t : ℕ) :
    Both a b (2^t*v) k B := ⟨g.1.higher h l t,g.2.higher h l t⟩

theorem Both.forward (g : Both a b v k B) (h : HasUnboundedOrbit a) (l : 2 ≤ B)
    (t : ℕ) (u : t ≤ k) : Both a (b+t) ((3/2)^t*v) (k-t) B := by
  induction t with
  | zero => simpa using g
  | succ t ih =>
    have p := ih (by omega)
    rw [show k-t=k-(t+1)+1 by omega] at p
    rw [Nat.cast_succ,←add_assoc,show (3/2:ℝ)^(t+1)*v=3*((3/2)^t*v)/2 by rw [pow_succ]; ring]
    exact ⟨p.1.next h l,p.2.next h l⟩

theorem Both.backward (g : Both a b v k B) (h : HasUnboundedOrbit a) (l : 2 ≤ B)
    (t : ℕ) : Both a (b-t) ((8/3)^t*v) (k+t) B := by
  induction t with
  | zero => simpa using g
  | succ t ih =>
    rw [Nat.cast_succ,←sub_sub,show (8/3:ℝ)^(t+1)*v=8*((8/3)^t*v)/3 by rw [pow_succ]; ring]
    rw [show b-(t:ℤ)=b-t-1+1 by ring] at ih
    exact ⟨ih.1.prev h l,ih.2.prev h l⟩

#print axioms Seen.higher
#print axioms Seen.next
#print axioms parent
#print axioms Seen.prev
#print axioms Both.higher
#print axioms Both.forward
#print axioms Both.backward

variable {i j : ℕ} {n d : Seq}

theorem step (r : Row a b n d) (p : At a b n (i+1) y 0)
    (l : 2 ≤ B) (g : View B (syracuse^[k] y))
    (u : ¬ Both a (b+i) (K (n i)) (k+1) B)
    (z : ¬ Both a (b+↑(i+1)) (K (n (i+1))) k B) :
    View B (syracuse^[k+1] (n i)) := by
  have lo := r.pos i
  have t : Visit a (b+i+1) y (K (n (i+1))) := by
    rw [add_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add]
    exact ⟨p.1.phase,by simpa using p.2⟩
  have seen : Seen a (b+↑(i+1)) (K (n (i+1))) k B True :=
    ⟨y,p.1.odd,⟨p.1.phase,by simpa using p.2⟩,iff_true_intro g⟩
  by_cases c : d i=1
  · obtain ⟨m,_,_⟩ := (r.arrival i).unit_step r c
    rw [iterate_succ_apply]
    by_contra bad
    exact z ⟨seen,_,m.1.odd,⟨m.1.phase,by simpa using m.2⟩,iff_false_intro bad⟩
  have q : Seen a (b+i) (2^d i*K (n (i+1))/3) (k+1) B True := by
    have := p.1.unit
    by_cases a : y%3=2
    · exact parent p.1.odd t (iff_true_intro g) r.escape l (e:=1) (.inl ⟨rfl,a⟩) _ lo
    exact parent p.1.odd t (iff_true_intro g) r.escape l (e:=2) (.inr ⟨rfl,by omega⟩) _
      (by omega)
  rw [show (2:ℝ)^d i*K (n (i+1))/3=K (n i) by rw [r.step]; field_simp] at q
  by_contra bad
  exact u ⟨q,_,(r.point i).odd,⟨(r.point i).phase,rfl⟩,iff_false_intro bad⟩

theorem lift (r : Row a b n d) (k t : ℕ) (l : 2 ≤ B)
    (w : View B (syracuse^[t] (n (i+k))))
    (u : ∀ j, i ≤ j → j ≤ i+k →
      ¬ Both a (b+j) (K (n j)) (i+k+t-j) B) :
    View B (syracuse^[k+t] (n i)) := by
  induction k generalizing i with
  | zero => rwa [Nat.zero_add]
  | succ k ih =>
    have eq : i+1+k=i+k.succ := by omega
    have m := ih (i:=i+1) (by rwa [eq]) (fun j l v => by rw [eq]; exact u j (by omega) (by omega))
    have s := u i le_rfl (by omega)
    have h := u (i+1) (by omega) (by omega)
    rw [show i+k.succ+t-i=k+t+1 by omega] at s
    rw [show i+k.succ+t-(i+1)=k+t by omega] at h
    rw [show k.succ+t=k+t+1 by omega]
    exact step r (r.arrival _) l m s h

theorem terminal (r : Row a b n d) (i t : ℕ) :
    View (2*t+4) (syracuse^[t] (n i)) := by
  obtain ⟨s,v,w⟩ := HLRestartBridge.height r (r.arrival i) t
  have a₁ := HLRestartBridge.surplus_le r i t
  have l := v.allow r
  have u := syracuseExponent_pos_of_odd v.1.odd
  have q := v.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _)
    (t:=s+d (i+t)-syracuseExponent (syracuse^[t] (n i))) (by omega)
  have p := q.allow r
  have a₂ := r.three (i+t)
  have a₃ := r.three (i+t+1)
  unfold View
  rw [Nat.odd_iff]
  omega

theorem conflict (r : Row a b n d) (i k t : ℕ)
    (big : 2*t+6 < syracuseExponent (syracuse^[k+t+1] (n i))) :
    ∃ j, i ≤ j ∧ j ≤ i+k ∧ Both a (b+j) (K (n j)) (i+k+t-j) (2*t+4) := by
  by_contra! no
  have v := lift r k t (by omega : 2 ≤ 2*t+4) (terminal r (i+k) t) no
  rw [iterate_succ_apply'] at big
  unfold View at v
  omega

#print axioms step
#print axioms lift
#print axioms terminal
#print axioms conflict

theorem rotated (h : HasUnboundedOrbit a) (o : Odd x)
    (p : Visit a b x v) (t : ℕ) :
    ∃ y, Odd y ∧ Visit a b y (4^t*v) ∧ Same x y ∧ y%3=(x+t)%3 := by
  induction t with
  | zero => exact ⟨x,o,by simpa using p,fun _ _ _ => Iff.rfl,rfl⟩
  | succ t ih =>
    obtain ⟨y,u,q,s,e⟩ := ih
    rw [pow_succ',mul_assoc]
    exact ⟨4*y+1,by rw [Nat.odd_iff]; omega,(Visit.quad h u).mpr q,
      s.trans (HLRestartRaise.sameQuad y),by omega⟩

theorem Both.units (g : Both a b v k B) (h : HasUnboundedOrbit a) (l : 2 ≤ B) :
    ∃ r : ℕ, r ≤ 2 ∧ ∃ x y, Point a b x ∧ Point a b y ∧ K x=4^r*v ∧
      K y=4^r*v ∧ View B (syracuse^[k] x) ∧ ¬ View B (syracuse^[k] y) := by
  obtain ⟨⟨x,o,p,s⟩,⟨y,w,q,u⟩⟩ := g
  have choices : ∃ r : ℕ, r ≤ 2 ∧ (x+r)%3≠0 ∧ (y+r)%3≠0 := by
    by_cases t : x%3≠0 ∧ y%3≠0
    · exact ⟨0,by decide,t⟩
    by_cases v : (x+1)%3≠0 ∧ (y+1)%3≠0
    · exact ⟨1,by decide,v⟩
    exact ⟨2,le_rfl,by omega,by omega⟩
  obtain ⟨r,e,m,n⟩ := choices
  obtain ⟨z,a₁,a₂,a₃,a₄⟩ := rotated h o p r
  obtain ⟨z',b₁,b₂,b₃,b₄⟩ := rotated h w q r
  exact ⟨r,e,z,z',⟨a₁,by omega,a₂.1⟩,⟨b₁,by omega,b₂.1⟩,a₂.2,b₂.2,
    (a₃ B l k).mp (s.mpr trivial),fun f => u.mp ((b₃ B l k).mpr f)⟩

theorem actual (r : Row a b n d) (p : Point a (b+i) y) :
    ∃ m : ℕ, ∀ k t : ℕ, m ≤ k+t →
      2*t+6 < syracuseExponent (syracuse^[k+t+1] y) →
      ∃ j, i ≤ j ∧ j ≤ i+k ∧ Both a (b+j) (K (n j)) (i+k+t-j) (2*t+4) := by
  obtain ⟨m,w⟩ := HLRestartTies.common r p
  refine ⟨m,fun k t u g => conflict r i k t ?_⟩
  rwa [←w _ (r.arrival i) (k+t+1) (by omega)]

#print axioms rotated
#print axioms Both.units
#print axioms actual

end CollatzConjecture.HLRestartCone
