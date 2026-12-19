import Collatz.Community.Ledger.RayGapDirect

/-! Arbitrarily long all-bad prefixes ending at an exact forward merger.
The two endpoints need no price assumptions. -/
namespace CollatzConjecture.RayGapRepeat
open Function RayGapDirect
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem target (k a u c : ℕ) (odd : u%2=1) :
    ∃ r s : ℕ, a+u*r=c+2^k*s := by
  induction k with
  | zero =>
    have h : c≤u*c := Nat.le_mul_of_pos_left c (by omega)
    exact ⟨c,a+u*c-c,by simp only [pow_zero,one_mul];omega⟩
  | succ k ih =>
    obtain ⟨r,s,e⟩:=ih
    rw [pow_succ]
    by_cases even : s%2=0
    · refine ⟨r,s/2,?_⟩
      rw [e,Nat.mul_assoc _ 2 (s/2),show 2*(s/2)=s by omega]
    · refine ⟨r+2^k,(s+u)/2,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,e,Nat.mul_assoc _ 2 ((s+u)/2),
        show 2*((s+u)/2)=s+u by omega]
      ring

theorem cycle10 (s : ℕ) :
    allBad 5 (601+1024*s) (595+1024*s)=true ∧
    shortcutStep^[10] (601+1024*s)=431+729*s ∧
    shortcutStep^[10] (595+1024*s)=425+729*s := by
  refine ⟨extend 5 601 595 (by decide +kernel) s s,?_,?_⟩
  · simpa only [Nat.one_mul,show (2:ℕ)^10=1024 by decide] using
      (affine (n:=10) (A:=601) (U:=1) (C:=431) (W:=729)
        (by decide +kernel) (by decide +kernel) s)
  · simpa only [Nat.one_mul,show (2:ℕ)^10=1024 by decide] using
      (affine (n:=10) (A:=595) (U:=1) (C:=425) (W:=729)
        (by decide +kernel) (by decide +kernel) s)

theorem exit7 (s : ℕ) :
    shortcutStep^[7] (26+128*s)=shortcutStep^[7] (20+128*s) := by
  have e1:=affine (n:=7) (A:=26) (U:=1) (C:=2) (W:=9)
    (by decide +kernel) (by decide +kernel) s
  have e2:=affine (n:=7) (A:=20) (U:=1) (C:=2) (W:=9)
    (by decide +kernel) (by decide +kernel) s
  simpa only [Nat.one_mul,show (2:ℕ)^7=128 by decide] using e1.trans e2.symm

theorem join {m n x y : ℕ} (h : allBad m x y=true)
    (f : allBad n (shortcutStep^[2*m] x) (shortcutStep^[2*m] y)=true) :
    allBad (m+n) x y=true := by
  induction m generalizing x y with
  | zero => simpa using f
  | succ m ih =>
    rw [allBad,Bool.and_eq_true] at h
    rw [Nat.succ_add,allBad,Bool.and_eq_true]
    rw [show 2*(m+1)=2*m+2 by omega,iterate_add_apply,iterate_add_apply] at f
    exact ⟨h.1,ih h.2 f⟩

theorem repeat_exit (L a u : ℕ) (odd : u%2=1) :
    ∃ r D : ℕ, 0<D ∧ ∀ i : ℕ,
      let x := a+u*(r+D*i)
      allBad (5*L) (x+6) x=true ∧
        shortcutStep^[7+10*L] (x+6)=shortcutStep^[7+10*L] x := by
  induction L generalizing a u with
  | zero =>
    obtain ⟨r,s,e⟩:=target 7 a u 20 odd
    refine ⟨r,128,by decide,?_⟩
    intro i
    refine ⟨rfl,?_⟩
    rw [show a+u*(r+128*i)=20+128*(s+u*i) by rw [Nat.mul_add,←Nat.add_assoc,e];ring,
      show 20+128*(s+u*i)+6=26+128*(s+u*i) by omega]
    exact exit7 _
  | succ L ih =>
    obtain ⟨r,s,e⟩:=target 10 a u 595 odd
    obtain ⟨p,D,dp,next⟩:=ih (425+729*s) (729*u) (by omega)
    refine ⟨r+1024*p,1024*D,by positivity,?_⟩
    intro i
    let z:=s+u*(p+D*i)
    have eq : a+u*(r+1024*p+1024*D*i)=595+1024*z := by
      calc
        _ = a+u*r+1024*(u*(p+D*i)) := by ring
        _ = _ := by rw [e];unfold z;ring
    dsimp only
    rw [eq,show 595+1024*z+6=601+1024*z by omega]
    obtain ⟨bad,x,y⟩:=cycle10 z
    have f:=next i
    dsimp only at f
    rw [show 425+729*s+729*u*(p+D*i)=425+729*z by unfold z;ring,
      show 425+729*z+6=431+729*z by omega] at f
    constructor
    · rw [show 5*(L+1)=5+5*L by omega]
      apply join bad
      rw [show 2*5=10 by decide,x,y]
      exact f.1
    · rw [show 7+10*(L+1)=7+10*L+10 by omega,iterate_add_apply _ (7+10*L) 10,iterate_add_apply _ (7+10*L) 10,x,y]
      exact f.2

#print axioms repeat_exit
end CollatzConjecture.RayGapRepeat

/-! Transfer the gap-six construction to the unchanged physical labels of ray 40. -/
namespace CollatzConjecture.RayGapPhysical
open RayGapDirect RayGapRepeat Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
abbrev v (r : ℕ) := 3331871442361+2^42*r
abbrev lo (r : ℕ) := 6714383384015807787008+8862938119652501095929*r
abbrev hi (r : ℕ) := 6714383384015807787014+8862938119652501095929*r

theorem entrance (i : ℕ) :
    shortcutStep^[47] (9*c (v i)-1)=hi i ∧
    shortcutStep^[47] (c (v i))=lo i ∧
    shortcutStep^[75] (9*b (v i)-1)=hi i ∧
    shortcutStep^[75] (b (v i))=lo i ∧
    allBad 11 (shortcutStep^[25] (9*c (v i)-1)) (shortcutStep^[25] (c (v i)))=true := by
  have cm : c (v i)=c (v 0)+2^47*(3486784401*i) := by unfold c v;omega
  have cp : 9*c (v i)-1=9*c (v 0)-1+2^47*(31381059609*i) := by unfold c v;omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [cp]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [cm]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [show 9*b (v i)-1=9*b (v 0)-1+2^75*(177147*i) by unfold b v;omega]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [show b (v i)=b (v 0)+2^75*(19683*i) by unfold b v;omega]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [cp,cm]
    exact prefix_extend (n:=11) (k:=25) (by decide +kernel) _ _

theorem physical (L : ℕ) :
    ∃ r D : ℕ, 0<D ∧ ∀ i : ℕ,
      let j := v (r+D*i)
      allBad (11+5*L) (shortcutStep^[25] (9*c j-1)) (shortcutStep^[25] (c j))=true ∧
      shortcutStep^[54+10*L] (9*c j-1)=shortcutStep^[54+10*L] (c j) ∧
      shortcutStep^[82+10*L] (9*b j-1)=shortcutStep^[82+10*L] (b j) := by
  obtain ⟨r,D,dp,f⟩:=repeat_exit L 6714383384015807787008 8862938119652501095929 (by decide)
  refine ⟨r,D,dp,?_⟩
  intro i
  obtain ⟨p,q,s,t,bad⟩:=entrance (r+D*i)
  have h:=f i
  change allBad (5*L) (lo (r+D*i)+6) (lo (r+D*i))=true ∧
    shortcutStep^[7+10*L] (lo (r+D*i)+6)=shortcutStep^[7+10*L] (lo (r+D*i)) at h
  rw [show lo (r+D*i)+6=hi (r+D*i) by unfold lo hi;omega] at h
  dsimp only
  refine ⟨join bad ?_,?_,?_⟩
  · rw [←iterate_add_apply,←iterate_add_apply,show 2*11+25=47 by decide,p,q]
    exact h.1
  · rw [show 54+10*L=7+10*L+47 by omega,iterate_add_apply _ (7+10*L) 47,
      iterate_add_apply _ (7+10*L) 47,p,q]
    exact h.2
  · rw [show 82+10*L=7+10*L+75 by omega,iterate_add_apply _ (7+10*L) 75,
      iterate_add_apply _ (7+10*L) 75,s,t]
    exact h.2

#print axioms entrance
#print axioms physical
end CollatzConjecture.RayGapPhysical
namespace CollatzConjecture.RayGapInvariant
open Function RayGapDirect RayGapPhysical

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n k : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

theorem of_merge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n k : ℕ}
    (meet : shortcutStep^[k] (9*n-1)=shortcutStep^[k] n) : P n ↔ P (9*n-1) := by
  exact (along inv n k).trans ((show P (shortcutStep^[k] n) ↔ P (shortcutStep^[k] (9*n-1))
      by rw [meet]).trans (along inv (9*n-1) k).symm)

noncomputable def start (L : ℕ) := (physical L).choose
noncomputable def step (L : ℕ) := (physical L).choose_spec.choose
noncomputable def index8 (L i : ℕ) := v (start L+step L*i)

theorem step_pos (L : ℕ) : 0<step L := (physical L).choose_spec.choose_spec.1

theorem pay11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    P (b (addr i)) ↔ P (9*b (addr i)-1) := by
  obtain ⟨_,_,a,d⟩:=merge11 i
  exact of_merge inv (d.trans a.symm)

theorem pay8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L i : ℕ) :
    P (b (index8 L i)) ↔ P (9*b (index8 L i)-1) := by
  have f:=(physical L).choose_spec.choose_spec.2 i
  exact of_merge inv f.2.2

#print axioms step_pos
#print axioms pay11
#print axioms pay8
end CollatzConjecture.RayGapInvariant
