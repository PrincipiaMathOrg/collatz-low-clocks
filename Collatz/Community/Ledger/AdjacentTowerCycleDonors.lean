import Collatz.Ledger.MixedResiduesMore

/-!
# Original-price donors from the signed cycles of −7 and −17

The fixed ternary address 3^1728 ∣ 8u+5 has residue 5 modulo 9. Writing
8u+5 = 3^1728 t, the lower donor has offset −7 and the upper donor is
2^2717 t−17. Their cycle runs reach 2(4u−1) and 2T(8u−1), respectively.
Both complete shifted donor masses cost strictly less than u/393218.
-/

namespace CollatzConjecture.AdjacentTowerCycleDonors

open Function
set_option exponentiation.threshold 3000
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- The joint ternary address at the rational center u = −5/8. -/
def Address (u : Nat) : Prop := 3^1728 ∣ 8*u+5

/-- The least nonnegative representative of the address. -/
def residue : Nat := 5*((3^1728-1)/8)

theorem residue_spec : residue<3^1728 ∧ residue%9=5 ∧ 8*residue+5=5*3^1728 := by
  decide +kernel

theorem address_iff (u : Nat) : Address u ↔ u ≡ residue [MOD 3^1728] := by
  have target : 8*residue+5 ≡ 0 [MOD 3^1728] := by
    rw [residue_spec.2.2]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have cp : (3^1728).Coprime 8 := (by decide : Nat.Coprime 3 8).pow_left _
  constructor
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime cp
    exact Nat.ModEq.add_right_cancel' 5 ((Nat.modEq_zero_iff_dvd.mpr h).trans target.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 8).add_right 5).trans target)

theorem address_mod_nine {u} (h : Address u) : u%9=5 := by
  have p : 9 ∣ 3^1728 := Nat.pow_dvd_pow 3 (by decide : 2≤1728)
  have low := ((address_iff u).mp h).of_dvd p
  exact Eq.trans low residue_spec.2.1

private theorem tile {k a p : Nat} (bp : p≤2^k) (tp : p≤3^a)
    (base : shortcutStep^[k] (2^k-p)=3^a-p) (slope : shortcutSlope k (2^k-p)=3^a)
    (m : Nat) (mp : 0 < m) : shortcutStep^[k] (2^k*m-p)=3^a*m-p := by
  obtain ⟨z,rfl⟩ : ∃ z,m=z+1 := ⟨m-1,by omega⟩
  have initial : 2^k*(z+1)-p=(2^k-p)+2^k*z := by rw [Nat.mul_add,Nat.mul_one];omega
  rw [initial,shortcutIterate_add_pow,base,slope,Nat.mul_add,Nat.mul_one]
  omega

private theorem tiles {k a p : Nat} (repeatable : ∀ m,0 < m →
    shortcutStep^[k] (2^k*m-p)=3^a*m-p) (n m : Nat) (mp : 0 < m) :
    shortcutStep^[k*n] (2^(k*n)*m-p)=3^(a*n)*m-p := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [show k*(n+1)=k*n+k by ring,iterate_add_apply,pow_add,
      show 2^(k*n)*2^k*m=2^k*(2^(k*n)*m) by ring,repeatable _ (by positivity),
      show 3^a*(2^(k*n)*m)=2^(k*n)*(3^a*m) by ring,ih _ (by positivity),
      show a*(n+1)=a*n+a by ring,pow_add]
    exact congrArg (·-p) (Nat.mul_assoc _ _ _).symm

/-- A whole number of traversals of the signed −7 cycle. -/
theorem seven (q m : Nat) (mp : 0 < m) :
    shortcutStep^[3*q] (2^(3*q)*m-7)=3^(2*q)*m-7 :=
  tiles (tile (by decide) (by decide) (by decide +kernel) (by decide +kernel)) q m mp

/-- A whole number of traversals of the signed −17 cycle. -/
theorem seventeen (q m : Nat) (mp : 0 < m) :
    shortcutStep^[11*q] (2^(11*q)*m-17)=3^(7*q)*m-17 :=
  tiles (tile (by decide) (by decide) (by decide +kernel) (by decide +kernel)) q m mp

/-- The multipliers and offsets are given explicitly, so both the inverse
ternary conditions and the resulting dyadic divisibilities are available. -/
def lower (t : Nat) := 2^387*(3^1470*t)-7
def upper (t : Nat) := 2^2717*t-17

private theorem even_step (m : Nat) : shortcutStep (2*m)=m := by
  rw [shortcutStep,ite_eq_left (show Even (2*m) from ⟨m,by ring⟩)]; omega

private theorem raw_upper_step {u : Nat} (up : 0<u) : shortcutStep (8*u-1)=12*u-1 := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega

private theorem positive_factor {u a t : Nat} (h : 8*u+5=a*t) : 0<t := by
  cases t with
  | zero => simp at h
  | succ t => exact Nat.succ_pos t

private theorem small_cap {u : Nat} (res : u%9=5) : 8*u+5≤9*u := by omega

private theorem scale_cost {u t K M f : Nat} (up : 0<u)
    (charge : 393218*f*K<M) (bound : M*t≤K*u) : 393218*(f*t)<u := by
  have mul := Nat.mul_lt_mul_of_pos_right charge up
  have lim := Nat.mul_le_mul_left (393218*f) bound
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  calc
    _ = (393218*f)*(M*t) := by ac_rfl
    _ ≤ _ := lim
    _ < _ := by simpa only [Nat.mul_assoc] using mul

private theorem target_lower {u : Nat} (up : 0<u) : 8*u+5-7=2*(4*u-1) := by omega
private theorem target_upper {u : Nat} (up : 0<u) : 3*(8*u+5)-17=2*shortcutStep (8*u-1) := by
  rw [raw_upper_step up];omega

/-- The two signed runs at every allowable pair of repetition counts over the
same ternary address. The excess ternary powers stay in the positive cofactors. -/
theorem repeated_address {D u t : Nat} (up : 0<u) (eqn : 8*u+5=3^D*t)
    (j q : Nat) (lo : 2*j≤D) (hi : 7*q≤D+1) :
    shortcutStep^[3*j] (2^(3*j)*(3^(D-2*j)*t)-7)=2*(4*u-1) ∧
    shortcutStep^[11*q] (2^(11*q)*(3^(D+1-7*q)*t)-17)=2*shortcutStep (8*u-1) := by
  have tp := positive_factor eqn
  have lm : 3^(2*j)*(3^(D-2*j)*t)=8*u+5 := by
    rw [←Nat.mul_assoc,←pow_add,show 2*j+(D-2*j)=D by omega,←eqn]
  have um : 3^(7*q)*(3^(D+1-7*q)*t)=3*(8*u+5) := by
    rw [←Nat.mul_assoc,←pow_add,show 7*q+(D+1-7*q)=D+1 by omega,pow_succ,eqn]
    ac_rfl
  exact ⟨(seven j _ (by positivity)).trans ((congrArg (·-7) lm).trans (target_lower up)),
    (seventeen q _ (by positivity)).trans ((congrArg (·-17) um).trans (target_upper up))⟩

/-- Every cofactor of the address yields both forward orbits, the exact
dyadic shifts, and a price strictly below either original tariff. -/
theorem receipt {u t : Nat} (up : 0<u) (eqn : 8*u+5=3^1728*t) :
    0<lower t ∧ 0<upper t ∧ lower t+7=2^387*(3^1470*t) ∧ upper t+17=2^2717*t ∧
    393218*(lower t+7)<u ∧ 393218*(upper t+17)<u ∧
    shortcutStep^[387] (lower t)=2*(4*u-1) ∧
    shortcutStep^[2717] (upper t)=2*shortcutStep (8*u-1) := by
  have tp := positive_factor eqn
  have addr : Address u := ⟨t,eqn⟩
  have raw := address_mod_nine addr
  have cap := small_cap raw
  have lowMass : 3^258*(3^1470*t)=8*u+5 := by
    rw [←Nat.mul_assoc,←pow_add];exact eqn.symm
  have highMass : 3^1729*t=3*(8*u+5) := by
    rw [eqn,show 3^1729=3*3^1728 by decide +kernel,Nat.mul_assoc]
  have basePos : 0<3^1470*t := by positivity
  have lp : 7<2^387*(3^1470*t) := by
    have b:=Nat.le_mul_of_pos_right (2^387) basePos
    exact lt_of_lt_of_le (by decide +kernel) b
  have yp : 17<2^2717*t := by
    have b:=Nat.le_mul_of_pos_right (2^2717) tp
    exact lt_of_lt_of_le (by decide +kernel) b
  have ls : lower t+7=2^387*(3^1470*t) := Nat.sub_add_cancel lp.le
  have ys : upper t+17=2^2717*t := Nat.sub_add_cancel yp.le
  refine ⟨Nat.sub_pos_of_lt lp,Nat.sub_pos_of_lt yp,ls,ys,?_,?_,?_,?_⟩
  · rw [ls]
    exact scale_cost (M:=3^258) (K:=9) up (by decide +kernel) (lowMass.trans_le cap)
  · rw [ys]
    have cap' := Nat.mul_le_mul_left 3 cap
    rw [show 3*(9*u)=27*u by ring] at cap'
    exact scale_cost (M:=3^1729) (K:=27) up (by decide +kernel) (highMass.trans_le cap')
  · have tr := seven 129 (3^1470*t) basePos
    change shortcutStep^[387] (lower t)=3^258*(3^1470*t)-7 at tr
    exact tr.trans ((congrArg (·-7) lowMass).trans (target_lower up))
  · have tr := seventeen 247 t tp
    change shortcutStep^[2717] (upper t)=3^1729*t-17 at tr
    exact tr.trans ((congrArg (·-17) highMass).trans (target_upper up))

private theorem raw_two_steps {u : Nat} (up : 0<u) :
    shortcutStep (shortcutStep (8*u-1))=9*(2*u)-1 := by
  rw [raw_upper_step up,shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
  omega

private theorem one_more {k x y : Nat} (h : shortcutStep^[k] x=y) :
    shortcutStep^[k+1] x=shortcutStep y :=
  (iterate_succ_apply' shortcutStep k x).trans (congrArg shortcutStep h)

/-- The lower donor reaches the raw lower arm at 388. The upper donor reaches
the one-step upper at 2718 and the historical upper at parent B=2u at 2719. -/
theorem endpoints {u t : Nat} (up : 0<u) (eqn : 8*u+5=3^1728*t) :
    shortcutStep^[388] (lower t)=4*u-1 ∧
    shortcutStep^[2718] (upper t)=shortcutStep (8*u-1) ∧
    shortcutStep^[2719] (upper t)=9*(2*u)-1 := by
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := receipt up eqn
  have a := (one_more lo).trans (even_step (4*u-1))
  have b := (one_more hi).trans (even_step (shortcutStep (8*u-1)))
  exact ⟨a,b,(one_more b).trans (raw_two_steps up)⟩

/-- At every admissible positive repetition count, the route to the historical
initial upper costs two extra steps. Its signed offset gives the matching
bit-horizon bound as soon as the complete shifted donor mass is at most u. -/
theorem upper_cycle_horizon {u q m : Nat} (up : 0<u) (qp : 0<q) (mp : 0 < m)
    (mass : 3^(7*q)*m=3*(8*u+5)) (paid : 2^(11*q)*m≤u) :
    let y := 2^(11*q)*m-17
    y+17=2^(11*q)*m ∧ 2^(11*q) ∣ y+17 ∧ 11*q+2≤(2*u).log2+1 ∧
      shortcutStep^[11*q+2] y=9*(2*u)-1 := by
  dsimp only
  have low : 17≤2^(11*q)*m := calc
    17 ≤ 2^5 := by decide
    _ ≤ 2^(11*q) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(11*q)*m := Nat.le_mul_of_pos_right _ mp
  have shift := Nat.sub_add_cancel low
  have run := (seventeen q m mp).trans ((congrArg (·-17) mass).trans (target_upper up))
  have next := (one_more run).trans (even_step _)
  have final := (one_more next).trans (raw_two_steps up)
  have bound : 2^(11*q+1)≤2*u := by
    rw [pow_succ,Nat.mul_comm (2^(11*q)) 2]
    exact Nat.mul_le_mul_left 2 ((Nat.le_mul_of_pos_right _ mp).trans paid)
  have bits := (Nat.le_log2 (Nat.mul_ne_zero (by decide) up.ne')).mpr bound
  exact ⟨shift,⟨m,shift⟩,Nat.succ_le_succ bits,final⟩

private theorem unscale {x u : Nat} (eq : 393218*x<u) : x≤u := by omega

/-- The actual upper initial-iterate donor carries the full 2717-bit
signed shadow, and its 2719-step arrival is inside the bit horizon of 2u. -/
theorem upper_shadow {u t : Nat} (up : 0<u) (eqn : 8*u+5=3^1728*t) :
    2^2717 ∣ upper t+17 ∧ 2^2717≤upper t+17 ∧ 2719≤(2*u).log2+1 ∧
      shortcutStep^[2719] (upper t)=9*(2*u)-1 := by
  obtain ⟨_,_,_,ys,_,small,_,_⟩ := receipt up eqn
  have tp := positive_factor eqn
  have pow : 2^2717≤upper t+17 := (Nat.le_mul_of_pos_right (2^2717) tp).trans_eq ys.symm
  have cash := pow.trans (unscale small)
  have cap : 2^2718≤2*u := by
    rw [show 2718=2717+1 by decide,pow_succ,Nat.mul_comm (2^2717) 2]
    exact Nat.mul_le_mul_left 2 cash
  have bits := (Nat.le_log2 (Nat.mul_ne_zero (by decide) up.ne')).mpr cap
  have stop := (endpoints up eqn).2.2
  exact ⟨⟨t,ys⟩,pow,Nat.succ_le_succ bits,stop⟩

private theorem pay_from_shift {b u n d : Nat} (cap : u≤2*b) (shift : 393218*(n+d)<u) :
    196609*n<b := by omega

private theorem orbit {P : Nat→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (j n : Nat) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply]; exact (hp _).trans (ih _)

/-- All positive indices in this single class are paid by the original
rank interval throughout the window u ≤ 2B. -/
theorem edge_of_interval {P : Nat→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u B : Nat} (up : 0<u) (hit : Address u) (cap : u≤2*B)
    (pay : ∀ n,0<n → 196609*n<B → (P n ↔ P 1)) : P (4*u-1) ↔ P (8*u-1) := by
  obtain ⟨t,eqn⟩ := hit
  obtain ⟨xp,yp,_,_,xfee,yfee,_,_⟩ := receipt up eqn
  obtain ⟨lo,hi,_⟩ := endpoints up eqn
  have xl := orbit hp 388 (lower t)
  have yl := orbit hp 2718 (upper t)
  have lowerPaid := (xl.trans (Iff.of_eq (congrArg P lo))).symm.trans (pay _ xp (pay_from_shift cap xfee))
  have upperPaid := (yl.trans (Iff.of_eq (congrArg P hi))).symm.trans (pay _ yp (pay_from_shift cap yfee))
  exact lowerPaid.trans ((hp _).trans upperPaid).symm

#print axioms address_iff
#print axioms repeated_address
#print axioms receipt
#print axioms endpoints
#print axioms upper_cycle_horizon
#print axioms upper_shadow
#print axioms edge_of_interval
end CollatzConjecture.AdjacentTowerCycleDonors
