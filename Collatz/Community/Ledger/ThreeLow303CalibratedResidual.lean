import Collatz.Community.Ledger.ThreeHeightSixPositiveResidual
import Collatz.Community.Ledger.TriplingBareNegativeOne48

/-! # The retained 303 comparison calibrates both signed grades

The positive plateau is first used only as a relative comparison of two
high powers. The four fixed clocks and a ternary phase then anchor the
negative grades. Two retained parents at height five lower their floor to
13. The final residual keeps its physical clauses and its actual cofactors.
The fixed paths and phase argument are recorded in n-49e34a490f.
-/

namespace CollatzConjecture.ThreeLow303CalibratedResidual

open ThreeHeightSixPositiveResidual ThreeShallowMergeResidual
open private odd_factor halves from Collatz.Community.Ledger.ThreeHeightSixPositiveResidual
open private minus_run from Collatz.Community.Ledger.ThreeShallowMergeResidual

abbrev R (P : ℕ → Prop) (r : ℕ) := P (r / 3^(padicValNat 3 r))
private abbrev N (P : ℕ → Prop) (g r : ℕ) := P (3^g*r-1)
private abbrev X (P : ℕ → Prop) (g r : ℕ) := P (1+2^g*r)

def BoundedResidual (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2^28 ∣ 56+72*k → ¬ Shallow k → k%16≠9 → Q P (244+288*k)) ∧
  Low303 P ∧
  (∀ z, ¬ 2^26 ∣ 46+162*z → Q P (82+288*z)) ∧
  (∀ t e u h w, Coordinates t e u h w → ¬ Shallow (9+16*t) → e ≤ 11 → h ≤ 31 → A P h w)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem negative_normal (H E r : ℕ) (hr : 0<r) : P (2^H*3^E*r-1) ↔ N P (H+E) r := by
  simpa only [N,pow_add,Nat.mul_assoc] using minus_run hp H (3^E*r) (by positivity)

private theorem positive_plateau (low : Low303 P) (g r : ℕ) (hg : 32 ≤ g) : X P g r ↔ X P 32 r := by
  have relation := cap hp low g r
  rw [Nat.min_eq_right hg] at relation
  change (P r ↔ X P g r) ↔ (P r ↔ X P 32 r) at relation
  classical
  by_cases P r <;> tauto

private theorem odd_meet (n v : ℕ) (eq : 3*n+1=2*v) : P n ↔ P v := by
  have st : shortcutStep n=v := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega),eq]
    omega
  simpa only [st] using hp n

private theorem odd_power (j v : ℕ) (odd : Odd v) : P (3^j*v) ↔ X P (2*j+2) v := by
  have ov : Odd (3^j*v) := ((by decide : Odd (3:ℕ)).pow).mul odd
  obtain ⟨s,hs⟩ := ov
  have equation : 3*(3^j*v)+1=2*(3*s+2) := by omega
  have e := odd_meet hp (3^j*v) (3*s+2) equation
  have half := halves hp 1 (3*s+2)
  have norm := ThreeGradeLadder.grade_transport hp (j+1) 0 v
  simp only [pow_zero,Nat.one_mul,Nat.zero_add] at norm
  rw [show 1+3^(j+1)*v=2^1*(3*s+2) by rw [pow_succ]; nlinarith only [equation],
      show 2*(j+1)=2*j+2 by ring] at norm
  exact e.trans (half.symm.trans norm)

private theorem relative (low : Low303 P) (j k y : ℕ) (hj : 15 ≤ j) (hk : 15 ≤ k) (hy : 0<y) :
    P (3^j*y) ↔ P (3^k*y) := by
  obtain ⟨a,v,_,vo,fact⟩ := odd_factor y hy
  have same (s : ℕ) (hs : 15 ≤ s) : P (3^s*y) ↔ X P 32 v := by
    rw [←fact,show 3^s*(2^a*v)=2^a*(3^s*v) by ring]
    exact (halves hp a (3^s*v)).trans ((odd_power hp s v (Nat.odd_iff.mpr vo)).trans
      (positive_plateau hp low (2*s+2) v (by omega)))
  exact (same j hj).trans (same k hk).symm

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private abbrev Clock (m A B c d : ℕ) : Prop := c ≤ A ∧ d ≤ B ∧ 2^m ∣ A ∧
  shortcutStep^[m] (A-c)=B-d ∧ shortcutSlope m (A-c)*(A/2^m)=B

private theorem affine (m A B c d : ℕ) (clock : Clock m A B c d) (r : ℕ) (hr : 0<r) :
    P (A*r-c) ↔ P (B*r-d) := by
  obtain ⟨hc,hd,divides,meet,slope⟩ := clock
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  have run := iterate_label hp m ((A-c)+2^m*((A/2^m)*v))
  rw [shortcutIterate_add_pow,meet] at run
  have left : A*(1+v)-c=A-c+2^m*((A/2^m)*v) := by
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' divides,Nat.mul_add,Nat.mul_one]; omega
  have right : B*(1+v)-d=B-d+shortcutSlope m (A-c)*((A/2^m)*v) := by
    rw [←Nat.mul_assoc,slope,Nat.mul_add,Nat.mul_one]; omega
  rwa [left,right]

private theorem power_exit (j K c m h e r : ℕ) (hr : 0<r)
    (clock : Clock m (3^j*2^K) (2^h*3^e) (3^j*c) 1) :
    P (3^j*(2^K*r-c)) ↔ N P (h+e) r := by
  rw [Nat.mul_sub,←Nat.mul_assoc]
  exact (affine hp m _ _ _ _ clock r hr).trans (negative_normal hp h e r hr)

set_option maxRecDepth 16000 in
private theorem ten_base (low : Low303 P) (r : ℕ) (hr : 0<r) : N P 73 r ↔ N P 83 r := by
  have pos : 0<2^118*r-5 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 5<(2^118:ℕ))
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^118) hr))
  have left := power_exit hp 23 118 5 118 0 73 r hr (by decide +kernel)
  have right := power_exit hp 16 118 5 91 27 56 r hr (by decide +kernel)
  exact left.symm.trans ((relative hp low 23 16 _ (by decide) (by decide) pos).trans right)

set_option maxRecDepth 16000 in
private theorem seven_base (low : Low303 P) (r : ℕ) (hr : 0<r) : N P 82 r ↔ N P 89 r := by
  have pos : 0<2^134*r-17 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 17<(2^134:ℕ))
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^134) hr))
  have left := power_exit hp 18 134 17 134 0 82 r hr (by decide +kernel)
  have right := power_exit hp 15 134 17 115 19 70 r hr (by decide +kernel)
  exact left.symm.trans ((relative hp low 18 15 _ (by decide) (by decide) pos).trans right)

omit hp in
private theorem extend_period (G d : ℕ) (base : ∀ r, 0<r → (N P G r ↔ N P (G+d) r))
    (g r : ℕ) (hg : G ≤ g) (hr : 0<r) : N P g r ↔ N P (g+d) r := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hg
  unfold N
  rw [show 3^g*r=3^G*(3^s*r) by rw [hs,pow_add,Nat.mul_assoc],
      show 3^(g+d)*r=3^(G+d)*(3^s*r) by rw [show g+d=G+d+s by omega,pow_add,Nat.mul_assoc]]
  exact base (3^s*r) (by positivity)

omit hp in
private theorem repeat_period (Z : ℕ → Prop) (G p : ℕ) (edge : ∀ g, G ≤ g → (Z g ↔ Z (g+p)))
    (g d : ℕ) (hg : G ≤ g) : Z g ↔ Z (g+p*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show g+p*(d+1)=g+p*d+p by ring]
    exact ih.trans (edge (g+p*d) (by omega))

private theorem plateau73 (low : Low303 P) (g r : ℕ) (hg : 73 ≤ g) (hr : 0<r) : N P 73 r ↔ N P g r := by
  have e10 (k : ℕ) (h : 73 ≤ k) := extend_period 73 10 (ten_base hp low) k r h hr
  have e7 (k : ℕ) (h : 82 ≤ k) := extend_period 82 7 (seven_base hp low) k r h hr
  have adjacent (k : ℕ) (hk : 73 ≤ k) : N P k r ↔ N P (k+1) r := by
    calc N P k r ↔ N P (k+10) r := e10 k hk
         _ ↔ N P (k+17) r := by simpa only [Nat.add_assoc] using e7 (k+10) (by omega)
         _ ↔ N P (k+24) r := by simpa only [Nat.add_assoc] using e7 (k+17) (by omega)
         _ ↔ N P (k+31) r := by simpa only [Nat.add_assoc] using e7 (k+24) (by omega)
         _ ↔ N P (k+21) r := by simpa only [Nat.add_assoc] using (e10 (k+21) (by omega)).symm
         _ ↔ N P (k+11) r := by simpa only [Nat.add_assoc] using (e10 (k+11) (by omega)).symm
         _ ↔ N P (k+1) r := by simpa only [Nat.add_assoc] using (e10 (k+1) (by omega)).symm
  have run := repeat_period (fun k => N P k r) 73 1 adjacent 73 (g-73) (by decide)
  simpa only [Nat.one_mul,show 73+(g-73)=g by omega] using run

section Arithmetic
omit hp
open TriplingBareNegativeOne48
open private B same_trit from Collatz.Community.Ledger.TriplingBareNegativeOne48

/-- Choose the parity of the initial exponent before applying the label-free ternary lift. -/
private theorem phase (m target u : ℕ) (unit : u%3≠0) (target_unit : target%3≠0) :
    ∃ L b : ℕ, 73 ≤ L ∧ 2^L*u=target+3^(1+m)*b := by
  have select : ∃ a : ℕ, 73 ≤ a ∧ (2^a*u)%3=target%3 := by
    by_cases equal : u%3=target%3
    · refine ⟨74,by decide,?_⟩
      rw [Nat.mul_mod,show (2^74:ℕ)%3=1 by decide,Nat.one_mul,Nat.mod_mod,equal]
    · refine ⟨75,by decide,?_⟩
      rw [Nat.mul_mod,show (2^75:ℕ)%3=2 by decide]
      have cases : u%3=1 ∨ u%3=2 := by omega
      rcases cases with one | two
      · rw [one,show target%3=2 by omega]
      · rw [two,show target%3=1 by omega]
  obtain ⟨a,ha,selected⟩ := select
  obtain ⟨i,b,eq⟩ := same_trit m (2^a*u) target (by rwa [selected]) selected.symm
  refine ⟨62*i+a,b,by omega,?_⟩
  calc 2^(62*i+a)*u = (2^62)^i*(2^a*u) := by rw [pow_add,pow_mul,Nat.mul_assoc]
       _ = _ := eq

private theorem strip_three (r : ℕ) (hr : 0<r) :
    ∃ b u : ℕ, 0<u ∧ u%3≠0 ∧ 3^b*u=r ∧ (R P r ↔ P u) := by
  let b := padicValNat 3 r
  let u := r.divMaxPow 3
  have factor : u*3^b=r := Nat.divMaxPow_mul_pow_padicValNat 3 r
  have up : 0<u := by
    by_contra! bad
    have z : u=0 := by omega
    rw [z,Nat.zero_mul] at factor
    omega
  have unit : ¬3 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1<3) (Nat.ne_of_gt hr)
  have quotient : r/3^b=u := calc
    r/3^b=(u*3^b)/3^b := congrArg (fun n : ℕ => n/3^b) factor.symm
    _=u := Nat.mul_div_cancel _ (pow_pos (by decide : 0<(3:ℕ)) _)
  refine ⟨b,u,up,fun z => unit (Nat.dvd_of_mod_eq_zero z),(Nat.mul_comm _ _).trans factor,?_⟩
  change P (r/3^b) ↔ P u
  rw [quotient]

private theorem strip_unit (r : ℕ) (unit : r%3≠0) : R P r ↔ P r := by
  have factor := Nat.divMaxPow_mul_pow_padicValNat 3 r
  cases exp : padicValNat 3 r with
  | zero => simp [R,exp]
  | succ b =>
    rw [exp,pow_succ] at factor
    have bad : 3 ∣ r := ⟨r.divMaxPow 3*3^b,factor.symm.trans (by ring)⟩
    exact (unit (Nat.mod_eq_zero_of_dvd bad)).elim

private theorem one_ne_double (v : ℕ) : 1≠2*v := by omega

end Arithmetic

private theorem anchor73 (low : Low303 P) (u : ℕ) (hu : 0<u) (unit : u%3≠0) : N P 73 u ↔ P u := by
  obtain ⟨L,b,hL,eq⟩ := phase 15 1 u unit (by decide)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
  have two : 2^L*u=2*(2^k*u) := by rw [show L=k+1 by omega,pow_succ]; ring
  have relation : 3*(3^15*b)+1=2*(2^k*u) := calc
    _=1+3^16*b := by ring
    _=2^L*u := eq.symm
    _=_ := two
  have bp : 0<b := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at relation
    exact one_ne_double _ relation
  have lower := (odd_meet hp (3^15*b) (2^k*u) relation).trans (halves hp k u)
  have high := negative_normal hp L 0 u hu
  simp only [pow_zero,Nat.mul_one,Nat.add_zero] at high
  rw [show 2^L*u-1=3^16*b by rw [eq,Nat.add_comm,Nat.add_sub_cancel]] at high
  exact (plateau73 hp low L u hL hu).trans (high.symm.trans
    ((relative hp low 16 15 b (by decide) (by decide) bp).trans lower))

private theorem absolute73 (low : Low303 P) (g r : ℕ) (hg : 73 ≤ g) (hr : 0<r) : N P g r ↔ R P r := by
  obtain ⟨b,u,up,unit,factor,label⟩ := strip_three (P:=P) r hr
  have shape : N P g r ↔ N P (g+b) u := by unfold N; rw [←factor,pow_add,Nat.mul_assoc]
  exact shape.trans ((plateau73 hp low (g+b) u (by omega) up).symm.trans
    ((anchor73 hp low u up unit).trans label.symm))

omit hp in
private theorem carrier (low : Low303 P) (d : ℕ) (hd : 0<d) : Q P (2304*d-53) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
  have keep : ¬ 2^27 ∣ 272+432*(15+16*s) := by
    intro bad
    have contra : 64 ∣ 272+432*(15+16*s) := dvd_trans (by decide) bad
    omega
  rw [show 2304*(1+s)-53=91+144*(15+16*s) by omega]
  exact low (15+16*s) keep

set_option maxRecDepth 12000 in
private theorem four_base (low : Low303 P) (r : ℕ) (hr : 0<r) : N P 13 r ↔ N P 17 r := by
  have c1 := carrier low (34992*r) (by positivity)
  have c2 := carrier low (32768*r) (by positivity)
  rw [←Nat.mul_assoc,show 2304*34992=2^12*3^9 by decide] at c1
  rw [←Nat.mul_assoc,show 2304*32768=2^23*3^2 by decide] at c2
  have upper (A : ℕ) (q : Q P (A*r-53)) : P (A*r-53) ↔ P ((9*A)*r-478) := by
    simpa only [Q,Nat.mul_sub,Nat.sub_sub,←Nat.mul_assoc] using q
  have l1 := affine hp 12 (2^12*3^9) (3^13) 53 1 (by decide +kernel) r hr
  have l2 := affine hp 23 (2^23*3^2) (3^17) 53 1 (by decide +kernel) r hr
  have u1 := affine hp 9 (9*(2^12*3^9)) (2^3*3^14) 478 25 (by decide +kernel) r hr
  have u2 := affine hp 20 (9*(2^23*3^2)) (2^3*3^14) 478 25 (by decide +kernel) r hr
  exact l1.symm.trans ((upper _ c1).trans (u1.trans (u2.symm.trans ((upper _ c2).symm.trans l2))))

/-- Every positive cofactor on the negative-one grid from total grade thirteen. -/
theorem negative_grid (low : Low303 P) (H E r : ℕ) (hr : 0<r) (grade : 13 ≤ H+E) :
    P (2^H*3^E*r-1) ↔ R P r := by
  have edge (g : ℕ) (hg : 13 ≤ g) := extend_period 13 4 (four_base hp low) g r hg hr
  have rise := repeat_period (fun g => N P g r) 13 4 edge (H+E) 15 grade
  exact (negative_normal hp H E r hr).trans (rise.trans (absolute73 hp low _ r (by omega) hr))

/-- The lower argument halves to v. The upper argument 2q-1 takes one odd step. -/
private theorem adjacent_defect (h v q : ℕ) (eq : q=1+2^h*v) :
    (P v ↔ X P (h+1) v) ↔ (P (q-1) ↔ P (3*q-1)) := by
  have lower : P (q-1) ↔ P v := by
    rw [eq,show 1+2^h*v-1=2^h*v by omega]
    exact halves hp h v
  have upper : X P (h+1) v ↔ P (3*q-1) := by
    apply odd_meet hp
    rw [eq,pow_succ,show 3*(1+2^h*v)-1=2+3*(2^h*v) by omega]
    ring
  rw [lower,upper]

private theorem unit_positive (low : Low303 P) (u : ℕ) (unit : u%3≠0) : X P 32 u ↔ P u := by
  obtain ⟨k,b,hk,eq⟩ := phase 12 (3^13-1) u unit (by decide)
  have shape : 3^13*(b+1)=1+2^k*u := by rw [eq]; norm_num1; ring
  have l := negative_grid hp low 0 13 (b+1) (by omega) (by decide)
  have t := negative_grid hp low 0 14 (b+1) (by omega) (by decide)
  simp only [pow_zero,Nat.one_mul] at l t
  have joined := (adjacent_defect hp k u (3^13*(b+1)) shape).mpr
    (by rw [show 3*(3^13*(b+1))=3^14*(b+1) by ring]; exact l.trans t.symm)
  exact (positive_plateau hp low (k+1) u (by omega)).symm.trans joined.symm

/-- The positive grid is calibrated from grade 32, at every positive cofactor. -/
theorem positive_grid (low : Low303 P) (H E r : ℕ) (hr : 0<r) (grade : 32 ≤ H+2*E) :
    P (1+2^H*3^E*r) ↔ R P r := by
  obtain ⟨b,u,_,unit,factor,label⟩ := strip_three (P:=P) r hr
  have norm := ThreeGradeLadder.grade_transport hp (E+b) H u
  have shape : 1+2^H*3^E*r=1+2^H*3^(E+b)*u := by rw [←factor,pow_add]; ring
  rw [shape]
  exact norm.trans ((positive_plateau hp low (H+2*(E+b)) u (by omega)).trans
    ((unit_positive hp low u unit).trans label.symm))

/-- The two negative-grid instances have literally the same natural input. -/
private theorem binary_core (low : Low303 P) (a v : ℕ) (hv : 0<v) : R P (2^a*v) ↔ R P v := by
  have first := negative_grid hp low 13 0 (2^a*v) (by positivity) (by decide)
  have second := negative_grid hp low (13+a) 0 v hv (by omega)
  simp only [pow_zero,Nat.mul_one,pow_add,Nat.mul_assoc] at first second
  exact first.symm.trans second

/-- Actual ternary high powers have the cofactor's stripped label. -/
theorem high_scaling (low : Low303 P) (j r : ℕ) (hr : 0<r) (hj : 15 ≤ j) : P (3^j*r) ↔ R P r := by
  obtain ⟨a,v,vp,vo,eq⟩ := odd_factor r hr
  have base := positive_grid hp low (2*j+2) 0 v vp (by omega)
  simp only [pow_zero,Nat.mul_one] at base
  rw [←eq,show 3^j*(2^a*v)=2^a*(3^j*v) by ring]
  exact (halves hp a (3^j*v)).trans ((odd_power hp j v (Nat.odd_iff.mpr vo)).trans
    (base.trans (binary_core hp low a v vp).symm))

private theorem coordinates_high_e (low : Low303 P) (t e u h w : ℕ)
    (co : Coordinates t e u h w) (he : 12 ≤ e) : A P h w := by
  obtain ⟨up,_,_,_,_,_,hh,_,pos⟩ := co
  have bridge := adjacent_defect hp (h-1) w (3^(e+1)*u) pos.symm
  rw [show h-1+1=h by omega,show 3*(3^(e+1)*u)=3^(e+2)*u by rw [show e+2=e+1+1 by omega,pow_succ]; ring] at bridge
  have left := negative_grid hp low 0 (e+1) u up (by omega)
  have right := negative_grid hp low 0 (e+2) u up (by omega)
  simp only [pow_zero,Nat.one_mul] at left right
  exact bridge.mpr (left.trans right.symm)

private theorem coordinates_high_h (low : Low303 P) (t e u h w : ℕ)
    (co : Coordinates t e u h w) (hh : 32 ≤ h) : A P h w := by
  obtain ⟨_,_,_,wp,_,unit,_,_,_⟩ := co
  have grid := positive_grid hp low h 0 w wp (by omega)
  simp only [pow_zero,Nat.mul_one] at grid
  exact (grid.trans (strip_unit w unit)).symm

private theorem residual_iff : PositiveDefectResidual P ↔ BoundedResidual P := by
  constructor
  · intro old
    refine ⟨old.1,old.2.1,old.2.2.1,?_⟩
    intro t e u h w co shallow _ small
    have paid := old.2.2.2 t e u h w co shallow
    rwa [Nat.min_eq_left (by omega)] at paid
  · intro bounded
    refine ⟨bounded.1,bounded.2.1,bounded.2.2.1,?_⟩
    intro t e u h w co shallow
    apply (cap hp bounded.2.1 h w).mp
    by_cases e_high : 12 ≤ e
    · exact coordinates_high_e hp bounded.2.1 t e u h w co e_high
    by_cases h_high : 32 ≤ h
    · exact coordinates_high_h hp bounded.2.1 t e u h w co h_high
    exact bounded.2.2.2 t e u h w co shallow (by omega) (by omega)

/- The accepted four-clause criterion supplies the global composition. -/

/-- The remaining height-six coordinate indices lie in e ≤ 11 and h ≤ 31. -/
theorem allBottom_iff_bounded_residual : ThreeGlobalResidual.AllBottomQ P ↔ BoundedResidual P :=
  (ThreeHeightSixPositiveResidual.allBottom_iff_positive hp).trans (residual_iff hp)

omit hp in
/-- The bounded comparisons retain all their original cofactors and the other physical clauses. -/
theorem collatz_iff_bounded_residual : (∀ n, 0<n → ReachesOne n) ↔ BoundedResidual ReachesOne := by
  have invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact ThreeHeightSixPositiveResidual.collatz_iff_positive.trans (residual_iff invariant)

#print axioms negative_grid
#print axioms positive_grid
#print axioms high_scaling
#print axioms allBottom_iff_bounded_residual
#print axioms collatz_iff_bounded_residual

end CollatzConjecture.ThreeLow303CalibratedResidual
