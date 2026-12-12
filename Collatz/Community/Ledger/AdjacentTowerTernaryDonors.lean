import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS

/-!
# Two paid inverse ladders on a ternary progression of binary indices

A donor rises through a prescribed string of odd shortcut steps and then
halves to its target. The lower ladder hits 4u−1 and the upper ladder hits
the first iterate of 8u−1. Their ternary conditions are compatible on a
single fixed residue class with u ≡ 5 modulo 9. Independent dyadic CRT
imposes any grade and any exact upper odd-part height.
-/

namespace CollatzConjecture.AdjacentTowerTernaryDonors

open Function

set_option maxHeartbeats 2000000

private theorem halves (e n : Nat) : shortcutStep^[e] (2^e*n)=n := by
  induction e with
  | zero => simp
  | succ e ih =>
    have repr : 2^(e+1)*n=2*(2^e*n) := by rw [pow_succ]; ring
    have one : shortcutStep (2*(2^e*n))=2^e*n := by
      rw [shortcutStep,ite_eq_left (show Even (2*(2^e*n)) from ⟨2^e*n,by ring⟩)]; omega
    rw [iterate_succ_apply,repr,one,ih]

/-- The reverse construction takes e doublings from x followed by a odd
predecessors. This is a forward orbit of length a+e from the donor. -/
theorem donor_route {x e a t : Nat} (tp : 0<t) (mass : 3^a*t=2^e*x+1) :
    shortcutStep^[e+a] (2^a*t-1)=x := by
  rw [iterate_add_apply,TriplingProfile214ThickOriginalS.odd_run_endpoint a t tp,mass,
    Nat.add_sub_cancel,halves]

/-- A scale-free test paying the donor on the original binary index u.
The inequality compares its positive shifted coordinate with u. -/
theorem donor_cost {u K e a t C : Nat} (up : 0<u) (kp : 0<K)
    (mass : 3^a*t=2^e*(K*u-1)+1) (cost : C*2^a*(K*2^e)<3^a) :
    C*(2^a*t)<u := by
  have ku : 0<K*u := Nat.mul_pos kp up
  have ep : 0<2^e := by positivity
  have delta : 2^e*((K*u-1)+1)=2^e*(K*u) := by rw [Nat.sub_add_cancel (by omega)]
  have bound : 3^a*t≤(K*2^e)*u := by rw [Nat.mul_add,Nat.mul_one] at delta; nlinarith only [mass,delta,ep]
  have pay := Nat.mul_le_mul_left (C*2^a) bound
  have strict := Nat.mul_lt_mul_of_pos_right cost up
  apply Nat.lt_of_mul_lt_mul_left (a:=3^a)
  calc
    _ = (C*2^a)*(3^a*t) := by ring
    _ ≤ _ := pay
    _ < _ := by convert strict using 1; ring

/-- The upper raw arm already has a strictly earlier positive representative
on the single congruence 16u ≡ 1 (mod 2187). -/
theorem seven_odd {u t : Nat} (up : 0<u) (mass : 16*u=1+2187*t) :
    0<128*t-1 ∧ 128*t<u ∧ shortcutStep^[8] (128*t-1)=8*u-1 := by
  have tp : 0<t := by omega
  have shape : 3^7*t=2^1*(8*u-1)+1 := by norm_num;omega
  exact ⟨by omega,by omega,donor_route (e:=1) (a:=7) tp shape⟩

/-- Fixed ternary clocks, including the exact relation that makes the two
raw arms compatible. L is one less than the upper odd clock. -/
structure Clocks where
  A : Nat
  e : Nat
  L : Nat
  v : Nat
  two : 2≤A
  wide : A≤L
  phase : 2^e=3*v+1
  align : 3^A ∣ 13*v+7
  lowerPrice : 393218*2^A*(4*2^3)<3^A
  upperPrice : 393218*2^(L+1)*(12*2^e)<3^(L+1)

/-- The common ternary class on the binary index. -/
def On (c : Clocks) (u : Nat) : Prop := 4*2^c.e*u ≡ c.v [MOD 3^c.L]

private theorem upper_budget (e : Nat) : 393218*2^(2*e+61)*(12*2^e)<3^(2*e+61) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have both : 393218*2^(2*(e+1)+61)*(12*2^(e+1)) =
        8*(393218*2^(2*e+61)*(12*2^e)) := by
      rw [show 2*(e+1)+61=(2*e+61)+2 by omega,pow_add,pow_succ (2:Nat) e];ring
    have more : (3:Nat)^(2*(e+1)+61)=9*3^(2*e+61) := by
      rw [show 2*(e+1)+61=(2*e+61)+2 by omega,pow_add];ring
    rw [both,more];omega

private theorem lower_budget {A : Nat} (le : 41≤A) : 393218*2^A*(4*2^3)<3^A := by
  induction A, le using Nat.le_induction with
  | base => decide
  | succ A _ ih =>
    rw [pow_succ,pow_succ (a:=3)]
    have twice := Nat.mul_lt_mul_of_pos_left ih (by decide : 0<2)
    have base : 0<3^A := by positivity
    nlinarith only [twice,base]

/-- The starting ternary precision can be increased arbitrarily. The
two clocks are chosen once for all grades and all upper odd-part heights. -/
theorem clocks_at {A : Nat} (large : 41≤A) : ∃ c : Clocks, c.A=A := by
  let M := 3^(A+1)
  have big : 8<M := by
    have h := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤A+1)
    change 8<3^(A+1);omega
  have div : 3 ∣ M := dvd_pow_self 3 (by omega)
  obtain ⟨e,bound,pre⟩ := Monks.two_power_unit_multiple (A+1) 13 (M-8) A (by decide) (by omega)
  have plus : M ∣ 13*2^e+8 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      13*2^e+8 ≡ M-8+8 [MOD M] := by simpa only [Nat.mul_comm 13] using pre.add_right 8
      _ = M := by omega
      _ ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  let v := (2^e-1)/3
  have phase : 2^e=3*v+1 := by
    have d3 := div.trans plus
    have p : 0<2^e := by positivity
    dsimp [v];omega
  have align : 3^A ∣ 13*v+7 := by
    obtain ⟨n,nn⟩ := plus
    refine ⟨n,?_⟩
    have eqn : 3*(13*v+7)=3*(3^A*n) := calc
      _ = 13*2^e+8 := by rw [phase];ring
      _ = M*n := nn
      _ = _ := by dsimp [M];rw [pow_succ];ring
    omega
  exact ⟨⟨A,e,2*e+60,v,by omega,by omega,phase,align,lower_budget large,upper_budget e⟩,rfl⟩

/-- One fixed choice of clocks already pays both original tariffs. -/
theorem clocks_exist : Nonempty Clocks := by
  obtain ⟨c,_⟩ := clocks_at (by decide : 41≤41);exact ⟨c⟩

private theorem from_on {c u} (hit : On c u) : 32*u ≡ 7 [MOD 3^c.A] := by
  have uv := hit.of_dvd (Nat.pow_dvd_pow 3 c.wide)
  have plus : 8*c.v ≡ 7*2^c.e [MOD 3^c.A] := by
    have tr := (Nat.modEq_zero_iff_dvd.mpr c.align).add_right (8*c.v)
    have eqn : 13*c.v+7+8*c.v=7*2^c.e := by rw [c.phase];ring
    rw [eqn,zero_add] at tr
    exact tr.symm
  have link : 2^c.e*(32*u) ≡ 2^c.e*7 [MOD 3^c.A] := by
    convert (uv.mul_left 8).trans plus using 1 <;> ring
  exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 3 2).pow_left c.A).pow_right c.e) link

/-- The class agrees with the ternary part of a genuine sparse half-parent. -/
theorem residue {c u} (hit : On c u) : u%9=5 := by
  have mod := (from_on hit).of_dvd (Nat.pow_dvd_pow 3 c.two)
  change 32*u%9=7%9 at mod;omega

/-- The two donors use the genuine raw lower arm and the first ordinary iterate
of the raw upper. Their prices are both strictly below u/393218. -/
theorem both_donors {c u} (up : 0<u) (hit : On c u) :
    ∃ x y : Nat, 0<x ∧ 0<y ∧ 393218*(x+1)<u ∧ 393218*(y+1)<u ∧
      shortcutStep^[3+c.A] x=4*u-1 ∧ shortcutStep^[c.e+(c.L+1)] y=shortcutStep (8*u-1) := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 7≤32*u)).mp (from_on hit).symm
  have tpos : 0<t := by
    by_contra! zero
    have ez : t=0 := by omega
    rw [ez,Nat.mul_zero,Nat.add_zero] at ht
    omega
  have shape : 3^c.A*t=2^3*(4*u-1)+1 := by norm_num; nlinarith only [ht,up,Nat.sub_add_cancel (by omega : 1≤4*u)]
  have upper : 2^c.e*(12*u-1)+1 = 3*(4*2^c.e*u-c.v) := by
    have lower : c.v ≤ 4*2^c.e*u := by have := c.phase; have := Nat.mul_le_mul_left (4*2^c.e) up;omega
    have subtr := Nat.mul_sub (2^c.e) (12*u) 1
    rw [Nat.mul_one] at subtr
    have enough := Nat.mul_le_mul_left (2^c.e) (by omega : 1≤12*u)
    have dif := Nat.sub_add_cancel lower
    nlinarith only [subtr,Nat.sub_add_cancel (show 2^c.e≤2^c.e*(12*u) by simpa using enough),dif,c.phase]
  have vle : c.v≤4*2^c.e*u := by
    have t := Nat.mul_le_mul_left (4*2^c.e) up; have := c.phase;omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add vle).mp hit.symm
  have sz : 3^(c.L+1)*z=2^c.e*(12*u-1)+1 := by rw [upper,hz,Nat.add_sub_cancel_left,pow_succ]; ring
  have zp : 0<z := by
    by_contra! z0
    have ez : z=0 := by omega
    rw [ez,Nat.mul_zero] at sz
    omega
  have yt : 1<2^c.A*t := by
    have base:=Nat.pow_le_pow_right (by decide : 0<2) c.two
    have b:=Nat.le_mul_of_pos_right (2^c.A) tpos;omega
  have yz : 1<2^(c.L+1)*z := by
    have base := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤c.L+1)
    have b := Nat.le_mul_of_pos_right (2^(c.L+1)) zp;omega
  refine ⟨2^c.A*t-1,2^(c.L+1)*z-1,by omega,by omega,?_,?_,donor_route tpos shape,?_⟩
  · rw [Nat.sub_add_cancel (by omega)];exact donor_cost up (by decide) shape c.lowerPrice
  · rw [Nat.sub_add_cancel (by omega)];exact donor_cost up (by decide) sz c.upperPrice
  · have odd : ¬Even (8*u-1) := by rw [Nat.even_iff];omega
    rw [shortcutStep,ite_eq_right odd,show (3*(8*u-1)+1)/2=12*u-1 by omega]
    exact donor_route zp sz

private theorem linear_seed {m K : Nat} (cop : K.Coprime m) (big : 1 < m) (z : Nat) :
    ∃ x, K*x ≡ z [MOD m] := by
  obtain ⟨i,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop big
  have h : K*i ≡ 1 [MOD m] := by change K*i%m=1%m;rw [inv,Nat.mod_eq_of_lt big]
  exact ⟨i*z,by simpa [←Nat.mul_assoc] using h.mul_right z⟩

/-- The clock condition is exactly one residue, and this residue has the
ternary part required by u ≡ 5 (mod 72). -/
theorem residue_class (c : Clocks) : ∃ b : Nat, b<3^c.L ∧ b%9=5 ∧
    ∀ u, On c u ↔ u ≡ b [MOD 3^c.L] := by
  let K := 4*2^c.e
  have cop : K.Coprime (3^c.L) := by
    rw [show K=2^(c.e+2) by dsimp [K];rw [pow_add];ring]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have big := Nat.one_lt_pow (by have := c.wide; have := c.two; omega : c.L≠0) (by decide : 1<3)
  obtain ⟨x,hx⟩ := linear_seed cop big c.v
  let b := x%3^c.L
  have red : b ≡ x [MOD 3^c.L] := Nat.mod_modEq _ _
  have atb : On c b := ((red.mul_left K).trans hx)
  refine ⟨b,Nat.mod_lt _ (by positivity),residue atb,fun u => ⟨fun hit => ?_,fun eqn => ?_⟩⟩
  · exact Nat.ModEq.cancel_left_of_coprime cop.symm (hit.trans atb.symm)
  · exact (eqn.mul_left K).trans atb

/-- Every canonical grade and every exact upper odd-part height admit
arbitrarily large cofactors on this same fixed ternary class of indices. -/
theorem cofinal (c : Clocks) (s h M : Nat) (height : 2≤h) :
    ∃ w r : Nat, M<w ∧ Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ Odd r ∧
      3^(s+4)*w=1+2^h*r ∧ On c (2^s*w) := by
  let d := 2^(h+1)
  let g := 3^c.L
  let A := 3^(s+4)
  let E := 2^(c.e+s+2)
  have dp : 1<d := Nat.one_lt_pow (by omega) (by decide)
  have gp : 1<g := Nat.one_lt_pow (by have:=c.two;have:=c.wide;omega) (by decide)
  have ap : 0<A := by dsimp [A]; positivity
  have dgc : d.Coprime g := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have adc : A.Coprime d := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have egc : E.Coprime g := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨i,hi⟩ := linear_seed adc dp (1+2^h)
  obtain ⟨j,hj⟩ := linear_seed egc gp c.v
  let seed := Nat.chineseRemainder dgc i j
  let w := seed.val+(d*g)*(M+2)
  have wd : w ≡ seed.val [MOD d] := by
    dsimp only [w]; rw [show d*g*(M+2)=(g*(M+2))*d by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have wg : w ≡ seed.val [MOD g] := by
    dsimp only [w]; rw [show d*g*(M+2)=(d*(M+2))*g by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have mass := ((wd.trans seed.prop.1).mul_left A).trans hi
  have exp : E=4*2^c.e*2^s := by dsimp [E];rw [pow_add,pow_add];ring
  have member : On c (2^s*w) := by
    change 4*2^c.e*(2^s*w) ≡ c.v [MOD g]
    rw [←Nat.mul_assoc,←exp]
    exact ((wg.trans seed.prop.2).mul_left E).trans hj
  have wp : d≤w ∧ M<w := by
    have dg := Nat.le_mul_of_pos_right d (by omega : 0<g)
    have p : 0<d*g := Nat.mul_pos (by omega) (by omega)
    have di := Nat.le_mul_of_pos_right (d*g) (by omega : 0<M+2)
    have mi := Nat.le_mul_of_pos_left (M+2) p
    dsimp [w]; omega
  have cost : 1+2^h≤A*w := by
    have dw := wp.1
    change 2^(h+1)≤w at dw; rw [pow_succ] at dw
    have p : 0<2^h := by positivity
    have ww := Nat.le_mul_of_pos_left w ap
    omega
  obtain ⟨t,mt⟩ := (Nat.modEq_iff_exists_eq_add cost).mp mass.symm
  let r := 2*t+1
  have form : 3^(s+4)*w=1+2^h*r := by
    change A*w=1+2^h*(2*t+1)
    rw [mt];dsimp [d];rw [pow_succ];ring
  have pow : 2^h=4*2^(h-2) := by
    conv_lhs => rw [show h=(h-2)+2 by omega,pow_add]
    ring
  have near : (3^s*w)%4=1 := by
    rw [show 3^(s+4)*w=81*(3^s*w) by ring,pow,
      show 4*2^(h-2)*r=4*(2^(h-2)*r) by ring] at form
    omega
  have odd : Odd w := by
    by_contra no
    have zero : w%2=0 := by have := Nat.odd_iff.not.mp no;omega
    have ev : (3^s*w)%2=0 := by rw [Nat.mul_mod,zero];simp
    omega
  have unit : w%3≠0 := by
    intro bad
    have ev : (2^s*w)%3=0 := by rw [Nat.mul_mod,bad];simp
    have tern:=residue member;omega
  exact ⟨w,r,wp.2,odd,unit,near,⟨t,rfl⟩,form,member⟩

/-- At grade zero, exact height two puts these cofinal indices on the
physical sparse half-parent progression. -/
theorem cofinal_half_parents (c : Clocks) (M : Nat) :
    ∃ u : Nat, M<u ∧ u%72=5 ∧ On c u := by
  obtain ⟨w,r,large,_,_,_,⟨z,zr⟩,mass,hit⟩ := cofinal c 0 2 M (by decide)
  simp only [pow_zero,one_mul] at hit
  norm_num at mass
  have t := residue hit
  exact ⟨w,large,by omega,hit⟩

private theorem labels {P : Nat → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (j n : Nat) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply];exact (hp n).trans (ih _)

/-- A downward-closed original wallet which funds the displayed interval
proves the two-way binary comparison directly on this class. -/
theorem edge_of_paid {P : Nat → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {c u} (up : 0<u) (hit : On c u)
    (pay : ∀ z, 0<z → 393218*(z+1)<u → (P z ↔ P 1)) : P (4*u-1) ↔ P (8*u-1) := by
  obtain ⟨x,y,xp,yp,cx,cy,rx,ry⟩ := both_donors up hit
  have low := labels hp (3+c.A) x
  have high := labels hp (c.e+(c.L+1)) y
  rw [rx] at low; rw [ry] at high
  exact (low.symm.trans (pay x xp cx)).trans (((hp _).trans high.symm).trans (pay y yp cy)).symm

/-- Both original rank intervals can be used with this single sufficient
price test, including the wider physical Three window u ≤ 2B. -/
theorem edge_of_interval {P : Nat → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {c u B} (up : 0<u) (hit : On c u) (cap : u≤2*B)
    (pay : ∀ z, 0<z → 196609*z<B → (P z ↔ P 1)) : P (4*u-1) ↔ P (8*u-1) :=
  edge_of_paid hp up hit (fun z zp cost => pay z zp (by omega))

#print axioms clocks_exist
#print axioms both_donors
#print axioms residue_class
#print axioms cofinal
#print axioms edge_of_paid

end CollatzConjecture.AdjacentTowerTernaryDonors
