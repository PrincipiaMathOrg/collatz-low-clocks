import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.PadicValNat

/-! # A bare three-law baseline for the negative-one grades

At every positive cofactor the labels from grade 48 onward agree with
the label of its ternary-unit part. The scaling premises apply only to
positive odd ternary units. The exponent selection below is proved by
lifting modulo successive powers of three.
-/

namespace CollatzConjecture.TriplingBareNegativeOne48

def Scale (P : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ x : ℕ, 0<x → Odd x → ¬ 3 ∣ x → (P x ↔ P (3^j*x))

private def N (P : ℕ → Prop) (G w : ℕ) := P (3^G*w-1)

section Ordinary

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private theorem halves (a t : ℕ) : P (2^a*t) ↔ P t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : shortcutStep (2*(2^a*t))=2^a*t := by
      rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    rw [show 2^(a+1)*t=2*(2^a*t) by rw [pow_succ]; ring]
    exact ((hp _).trans (by rw [h])).trans ih

private theorem minus_run (a t : ℕ) (ht : 0<t) : P (2^a*t-1) ↔ P (3^a*t-1) := by
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    have pos : 0<2^a*t := Nat.mul_pos (pow_pos (by decide) _) ht
    have oddstep : shortcutStep (2*(2^a*t)-1)=3*(2^a*t)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have run := hp (2*(2^a*t)-1)
    rw [oddstep,show 3*(2^a*t)=2^a*(3*t) by ring] at run
    rw [show 2^(a+1)*t=2*(2^a*t) by rw [pow_succ]; ring,
        show 3^(a+1)*t=3^a*(3*t) by rw [pow_succ]; ring]
    exact run.trans (ih _ (by omega))

private theorem grade (H E w : ℕ) (hw : 0<w) :
    P (2^H*3^E*w-1) ↔ N P (H+E) w := by
  simpa only [N,pow_add,Nat.mul_assoc] using
    minus_run hp H (3^E*w) (Nat.mul_pos (pow_pos (by decide) _) hw)

private abbrev Clock (m o b d : ℕ) : Prop :=
  shortcutStep^[m] b=d ∧ shortcutSlope m b=3^o

private theorem signed (m o c d b t : ℕ) (ht : b≤t)
    (hc : c≤2^m*b) (hd : d≤3^o*b)
    (clock : Clock m o (2^m*b-c) (3^o*b-d)) :
    P (2^m*t-c) ↔ P (3^o*t-d) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  have run := iterate_label hp m ((2^m*b-c)+2^m*v)
  rw [shortcutIterate_add_pow,clock.1,clock.2] at run
  have lhs : 2^m*(b+v)-c=(2^m*b-c)+2^m*v := by rw [Nat.mul_add]; omega
  have rhs : 3^o*(b+v)-d=(3^o*b-d)+3^o*v := by rw [Nat.mul_add]; omega
  rwa [lhs,rhs]

omit hp in
private theorem scale_ray {j : ℕ} (law : Scale P j) (a t : ℕ) (ht : 0<t)
    (ha : 6 ∣ a) (ha' : 1<a) :
    P (a*t-1) ↔ P ((3^j*a)*t-3^j) := by
  have le : a ≤ a*t := by simpa using Nat.mul_le_mul_left a (show 1≤t from ht)
  obtain ⟨k,hk⟩ := ha
  have mult : a*t=6*(k*t) := by rw [hk]; ring
  have pos : 0<a*t-1 := by omega
  have odd : Odd (a*t-1) := by rw [Nat.odd_iff]; omega
  have unit : ¬3 ∣ a*t-1 := by omega
  simpa only [Nat.mul_sub,Nat.mul_one,← Nat.mul_assoc] using law _ pos odd unit

/- The five-step and 89-step arms meet at the signed intercept -49822. -/
set_option maxRecDepth 8000 in
private theorem base31 (s10 : Scale P 10) (s19 : Scale P 19) (w : ℕ) (hw : 0<w) :
    N P 59 w ↔ N P 90 w := by
  have a := grade hp 5 54 w hw
  have b := grade hp 89 1 w hw
  have sa := scale_ray s10 (2^5*3^54) w hw (by decide) (by decide)
  have sb := scale_ray s19 (2^89*3) w hw (by decide) (by decide)
  have left := signed hp 5 3 (3^10) 49822 2000 (3^64*w) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  have right := signed hp 89 47 (3^19) 49822 1 (3^20*w) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  simp only [N] at a b ⊢
  norm_num1 at a b sa sb left right ⊢
  simp only [← Nat.mul_assoc] at left right
  exact (a.symm.trans (sa.trans left)).trans (b.symm.trans (sb.trans right)).symm

/- The 40-step and 51-step arms meet at the signed intercept -61. -/
set_option maxRecDepth 8000 in
private theorem base4 (s10 : Scale P 10) (w : ℕ) (hw : 0<w) :
    N P 48 w ↔ N P 52 w := by
  have a := grade hp 40 8 w hw
  have b := grade hp 51 1 w hw
  have sa := scale_ray s10 (2^40*3^8) w hw (by decide) (by decide)
  have sb := scale_ray s10 (2^51*3) w hw (by decide) (by decide)
  have left := signed hp 40 19 (3^10) 61 1 (3^18*w) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  have right := signed hp 51 26 (3^10) 61 1 (3^11*w) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  simp only [N] at a b ⊢
  norm_num1 at a b sa sb left right ⊢
  simp only [← Nat.mul_assoc] at left right
  exact (a.symm.trans (sa.trans left)).trans (b.symm.trans (sb.trans right)).symm

end Ordinary

private theorem lift_edge {P : ℕ → Prop} {B d : ℕ}
    (base : ∀ w, 0<w → (N P B w ↔ N P (B+d) w)) (G w : ℕ) (hG : B≤G) (hw : 0<w) :
    N P G w ↔ N P (G+d) w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hG
  have h := base (3^k*w) (Nat.mul_pos (pow_pos (by decide) _) hw)
  rw [show B+k+d=B+d+k by omega]
  simpa only [N,pow_add,Nat.mul_assoc] using h

private theorem repeat_edge {A : ℕ → Prop} {B d : ℕ}
    (step : ∀ g, B≤g → (A g ↔ A (g+d))) (g r : ℕ) (hg : B≤g) :
    A g ↔ A (g+d*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (step _ (by omega))

/-! Powers of 2^31 on ternary units. Its square is 4 modulo 9.
The trit-lift argument is adapted from the ordinary arithmetic of CofactorBoundary. -/

private abbrev B : ℕ := 2^62

private theorem base_mod (i : ℕ) : B^i%3=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,Nat.mul_mod,ih,show B%3=1 by decide]

private theorem lift_period (e : ℕ) : ∃ u : ℕ, B^(3^e)=1+3^(1+e)*(1+3*u) := by
  induction e with
  | zero => exact ⟨(B-4)/9,by decide +kernel⟩
  | succ e ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+3^e*(1+3*u)^2+3^(2*e)*(1+3*u)^3,?_⟩
    rw [show 3^(e+1)=3^e*3 by ring,pow_mul,hu]
    simp only [pow_add,pow_one]
    ring

private theorem base_large (i : ℕ) : i≤B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have pos : 1≤B^i := pow_pos (by decide : 0<B) i
    calc
      i+1≤B^i+1 := Nat.add_le_add_right ih 1
      _≤B^i*2 := by omega
      _≤B^i*B := Nat.mul_le_mul_left _ (by decide)
      _=B^(i+1) := (pow_succ B i).symm

private theorem advance (e i j f d : ℕ) (hf : f%3=d) : ∃ k : ℕ,
    B^(i+j*3^e)*f=B^i*f+d*j*3^(1+e)+3*3^(1+e)*k := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨u,hu⟩ := lift_period e
    let X := B^(i+j*3^e)*f
    have hx : X=B^i*f+d*j*3^(1+e)+3*3^(1+e)*k := hk
    have xm : X%3=d := by
      dsimp [X]
      rw [Nat.mul_mod,base_mod,hf]
      simp only [Nat.one_mul]
      apply Nat.mod_eq_of_lt
      omega
    let v := X/3
    have xv : X=d+3*v := by have h := Nat.mod_add_div X 3; rw [xm] at h; exact h.symm
    refine ⟨k+v+X*u,?_⟩
    calc
      B^(i+(j+1)*3^e)*f=X*B^(3^e) := by
        dsimp [X]
        rw [show i+(j+1)*3^e=(i+j*3^e)+3^e by ring,pow_add]
        ring
      _=X+d*3^(1+e)+3*3^(1+e)*(v+X*u) := by rw [hu,xv]; ring
      _=_ := by rw [hx]; ring

private theorem same_trit (m f target : ℕ) (hf : f%3≠0) (ht : target%3=f%3) :
    ∃ i b : ℕ, B^i*f=target+3^(1+m)*b := by
  induction m with
  | zero =>
    have fp : 1≤f := by omega
    have bound : target≤B^target*f := (base_large target).trans
      (by simpa using Nat.mul_le_mul_left (B^target) fp)
    have xm : (B^target*f)%3=target%3 := by rw [Nat.mul_mod,base_mod]; simpa using ht.symm
    have xb := Nat.mod_add_div (B^target*f) 3
    have tb := Nat.mod_add_div target 3
    rw [xm] at xb
    let b := (B^target*f)/3-target/3
    have qb : target/3+b=(B^target*f)/3 := by
      dsimp [b]
      rw [Nat.add_comm,Nat.sub_add_cancel (Nat.div_le_div_right bound)]
    refine ⟨target,b,?_⟩
    calc
      B^target*f=target%3+3*((B^target*f)/3) := xb.symm
      _=target%3+3*(target/3+b) := by rw [qb]
      _=(target%3+3*(target/3))+3*b := by ring
      _=target+3^(1+0)*b := by rw [tb]; norm_num
  | succ m ih =>
    obtain ⟨i,b,hb⟩ := ih
    have hd : f%3=1 ∨ f%3=2 := by omega
    rcases hd with hd | hd
    · obtain ⟨k,hk⟩ := advance m i (2*b) f 1 hd
      refine ⟨i+2*b*3^m,b+k,?_⟩
      rw [hk,hb,show 1+(m+1)=(1+m)+1 by omega,pow_succ]
      ring
    · obtain ⟨k,hk⟩ := advance m i b f 2 hd
      refine ⟨i+b*3^m,b+k,?_⟩
      rw [hk,hb,show 1+(m+1)=(1+m)+1 by omega,pow_succ]
      ring

private theorem two_unit (G u : ℕ) (hu : u%3≠0) : (2^G*u)%3≠0 := by
  induction G with
  | zero => simpa using hu
  | succ G ih =>
    rw [show 2^(G+1)*u=2*(2^G*u) by rw [pow_succ]; ring]
    omega

/-- Selecting the ternary residue in the required progression of exponents. -/
private theorem exact_phase (G u : ℕ) (hu : ¬3 ∣ u) :
    ∃ r k : ℕ, 2^(G+31*r)*u=1+3^11+3^12*k := by
  let f := 2^G*u
  have fu : f%3≠0 := two_unit G u (by omega)
  have target : (1+3^11)%3=1 := by decide
  by_cases trit : f%3=1
  · obtain ⟨i,k,h⟩ := same_trit 11 f (1+3^11) fu (by rw [trit,target])
    refine ⟨2*i,k,?_⟩
    rw [show G+31*(2*i)=G+62*i by omega,pow_add,pow_mul]
    dsimp only [B,f] at h
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
  · have f2 : f%3=2 := by omega
    have fm : (2^31*f)%3=1 := by rw [Nat.mul_mod,show 2^31%3=2 by decide,f2]
    obtain ⟨i,k,h⟩ := same_trit 11 (2^31*f) (1+3^11) (by rw [fm]; decide)
      (by rw [fm,target])
    refine ⟨2*i+1,k,?_⟩
    rw [show G+31*(2*i+1)=G+62*i+31 by omega,pow_add,pow_add,pow_mul]
    dsimp only [B,f] at h
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h

private theorem anchor_step (v z : ℕ) (shape : 2*z=1+3^11*v) :
    Odd v ∧ shortcutStep (3^10*v)=z := by
  have odd_part {b y : ℕ} (h : 2*b=1+y) : Odd y := by rw [Nat.odd_iff]; omega
  have oddprod := Nat.odd_iff.mp (odd_part shape)
  have residue : (3^11*v)%2=v%2 := by
    rw [Nat.mul_mod,show (3:ℕ)^11%2=1 by decide,one_mul,Nat.mod_mod]
  have vo : Odd v := Nat.odd_iff.mpr (residue.symm.trans oddprod)
  have odd10 : Odd (3^10*v) := ((by decide : Odd (3:ℕ)).pow).mul vo
  have triple : 3*(3^10*v)+1=2*z := (show 3*(3^10*v)+1=1+3^11*v by ring).trans shape.symm
  refine ⟨vo,?_⟩
  rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr odd10),triple,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem phase_unit (k : ℕ) : ¬3 ∣ 1+3*k := by omega

section Baseline

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem high_unit (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (G u : ℕ) (hG : 59≤G) (up : 0<u) (unit : ¬3 ∣ u) : N P G u ↔ P u := by
  obtain ⟨r,k,h⟩ := exact_phase G u unit
  let L := G+31*r
  let v := 1+3*k
  have shape : 2^L*u=1+3^11*v := calc
    2^L*u=1+3^11+3^12*k := h
    _=1+3^11*v := by dsimp only [v]; ring
  have hL : 1≤L := (show 1≤59 by decide).trans (hG.trans (Nat.le_add_right G _))
  let a := L-1
  have ha : L=a+1 := (Nat.sub_add_cancel hL).symm
  have even_source : 2^L*u=2*(2^a*u) := by rw [ha,pow_succ]; ring
  have ⟨vo,step⟩ := anchor_step v (2^a*u) (even_source.symm.trans shape)
  have vp : 0<v := lt_of_lt_of_le (by decide : 0<1) (Nat.le_add_right 1 _)
  have vu := phase_unit k
  have scale_eq := (s11 v vp vo vu).symm.trans (s10 v vp vo vu)
  have walk := hp (3^10*v)
  rw [step] at walk
  have z : 2^L*u-1=3^11*v := by rw [shape,Nat.add_sub_cancel_left]
  have lifted : N P L u ↔ P (3^11*v) := by
    have lhs := (minus_run hp L u up).symm
    rw [z] at lhs
    exact lhs
  have tail : N P L u ↔ P u := lifted.trans (scale_eq.trans (walk.trans (halves hp a u)))
  have edge (g : ℕ) (hg : 59≤g) : N P g u ↔ N P (g+31) u :=
    lift_edge (B:=59) (d:=31) (fun w hw => base31 hp s10 s19 w hw) g u hg up
  exact (repeat_edge (A:=fun g => N P g u) edge G r hG).trans tail

private theorem unit48 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (G u : ℕ) (hG : 48≤G) (up : 0<u) (unit : ¬3 ∣ u) : N P G u ↔ P u := by
  have edge (g : ℕ) (hg : 48≤g) : N P g u ↔ N P (g+4) u :=
    lift_edge (B:=48) (d:=4) (fun w hw => base4 hp s10 w hw) g u hg up
  have shift := repeat_edge (A:=fun g => N P g u) edge G 3 hG
  exact shift.trans (high_unit hp s10 s11 s19 (G+4*3) u (by omega) up unit)

/-- A grade of at least 48 identifies the label with that of the ternary-unit part. -/
theorem grade48 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (w H E : ℕ) (hw : 0<w) (hG : 48≤H+E) :
    P (2^H*3^E*w-1) ↔ P (w / 3^(padicValNat 3 w)) := by
  let b := padicValNat 3 w
  let u := w.divMaxPow 3
  have fact : u*3^b=w := Nat.divMaxPow_mul_pow_padicValNat 3 w
  have q : w/3^b=u := calc
    w/3^b=(u*3^b)/3^b := congrArg (fun z => z/3^b) fact.symm
    _=u := Nat.mul_div_cancel _ (pow_pos (by decide : 0<(3:ℕ)) b)
  have up : 0<u := by
    by_contra! hn
    have hz : u=0 := by omega
    rw [hz,Nat.zero_mul] at fact
    omega
  have unit : ¬3 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1<3) (Nat.ne_of_gt hw)
  have eq : 3^(H+E)*w=3^((H+E)+b)*u := calc
    3^(H+E)*w=3^(H+E)*(u*3^b) := congrArg (fun z => 3^(H+E)*z) fact.symm
    _=_ := by rw [pow_add (3:ℕ) (H+E) b]; ring
  calc
    P (2^H*3^E*w-1) ↔ N P (H+E) w := grade hp H E w hw
    _ ↔ N P ((H+E)+b) u := by unfold N; rw [eq]
    _ ↔ P u := unit48 hp s10 s11 s19 _ u (by omega) up unit
    _ ↔ P (w / 3^(padicValNat 3 w)) := by change P u ↔ P (w/3^b); rw [q]

end Baseline

#print axioms grade48

end CollatzConjecture.TriplingBareNegativeOne48
