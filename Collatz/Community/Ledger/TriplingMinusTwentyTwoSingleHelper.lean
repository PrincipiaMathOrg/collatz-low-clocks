import Collatz.Community.Ledger.TriplingJoint224225Six

/-! A one-purchase comparison at the literal signed centre B = 16r - 22. -/
namespace CollatzConjecture.TriplingMinusTwentyTwoSingleHelper
open Function TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 4096

abbrev parent (k : ℕ) := 10+144*k
abbrev coord (k : ℕ) := 2+9*k
abbrev helper (k : ℕ) := 3*coord k/2-2

def clock : ℕ → ℕ | 0 => 4 | 1 => 8 | _ => 11
def Phase : ℕ → ℕ → Prop
  | 0, y => y%16=15
  | 1, y => y%256=106
  | _, y => y%2048=396

private theorem signed_clock (i m a b : ℕ) (left : a ≤ 2^i) (right : b ≤ m)
    (hit : shortcutStep^[i] (2^i-a)=m-b) (slope : shortcutSlope i (2^i-a)=m)
    (u : ℕ) (positive : 0<u) : shortcutStep^[i] (2^i*u-a)=m*u-b := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have lo : 2^i*(v+1)-a=(2^i-a)+2^i*v := by rw [Nat.mul_succ]; clear * - left; omega
  have hi : m*(v+1)-b=(m-b)+m*v := by rw [Nat.mul_succ]; clear * - right; omega
  rw [lo,hi,shortcutIterate_add_pow,hit,slope]

private theorem laps (c : ℕ) (tag : c=5 ∨ c=7) (j u : ℕ) (positive : 0<u) :
    shortcutStep^[3*j] (8^j*u-c)=9^j*u-c := by
  have lap (x : ℕ) (pos : 0<x) : shortcutStep^[3] (8*x-c)=9*x-c := by
    rcases tag with rfl|rfl <;>
      exact signed_clock 3 9 _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) x pos
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,iterate_add_apply,show 8^(j+1)*u=8*(8^j*u) by ring,
      lap _ (by positivity),show 9*(8^j*u)=8^j*(9*u) by ring,
      ih _ (by positivity),show 9^(j+1)*u=9^j*(9*u) by ring]

private theorem phase_clock {i q y : ℕ} (qy : y%(2^i)=q) (q7 : 7≤q)
    (hit : shortcutStep^[i] (q-5)=shortcutStep^[i] (q-7))
    (slope : shortcutSlope i (q-5)=shortcutSlope i (q-7)) :
    shortcutStep^[i] (y-5)=shortcutStep^[i] (y-7) := by
  let v := y/2^i
  have eqn : y=q+2^i*v := by rw [←qy]; exact (Nat.mod_add_div y _).symm
  have one : y-5=(q-5)+2^i*v := by clear * - eqn q7; omega
  have two : y-7=(q-7)+2^i*v := by clear * - eqn q7; omega
  rw [one,two,shortcutIterate_add_pow,shortcutIterate_add_pow,hit,slope]

/-- The last forward coincidences lift to the entire indicated phase. -/
theorem last_meeting (e y : ℕ) (he : e<3) (phase : Phase e y) :
    shortcutStep^[clock e] (y-5)=shortcutStep^[clock e] (y-7) := by
  interval_cases e
  · exact phase_clock (i:=4) (q:=15) phase (by decide) (by decide +kernel) (by decide +kernel)
  · exact phase_clock (i:=8) (q:=106) phase (by decide) (by decide +kernel) (by decide +kernel)
  · exact phase_clock (i:=11) (q:=396) phase (by decide) (by decide +kernel) (by decide +kernel)

/-- The 11-step offset and both signed laps give one forward meeting of the residual labels. -/
theorem residual_meeting (j e w : ℕ) (he : e<3) (wp : 0<w)
    (phase : Phase e (2^e*(3^(11+2*j)*w))) :
    let S := 8^j*(2^e*w)
    shortcutStep^[11+3*j+clock e] (2^11*(81*S)-7)=
      shortcutStep^[3*j+clock e] (3^11*S-7) := by
  let S := 8^j*(2^e*w)
  let u := 3^11*(2^e*w)
  have up : 0<u := by dsimp only [u]; positivity
  have first := signed_clock 11 2187 7 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (81*S) (by dsimp only [S]; positivity)
  have lo : 2187*(81*S)=8^j*u := by dsimp only [S,u]; ring
  have hi : 3^11*S=8^j*u := by dsimp only [S,u]; ring
  have scaled : 9^j*u=2^e*(3^(11+2*j)*w) := by
    dsimp only [u]; rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide]; ring
  change shortcutStep^[11+3*j+clock e] (2^11*(81*S)-7)=shortcutStep^[3*j+clock e] (3^11*S-7)
  calc
    _ = shortcutStep^[clock e] (shortcutStep^[3*j] (shortcutStep^[11] (2^11*(81*S)-7))) := by
        rw [show 11+3*j+clock e=clock e+(3*j+11) by ac_rfl,iterate_add_apply,iterate_add_apply]
    _ = shortcutStep^[clock e] (9^j*u-5) := by rw [first,lo,laps 5 (Or.inl rfl) j u up]
    _ = shortcutStep^[clock e] (9^j*u-7) := by rw [scaled]; exact last_meeting e _ he phase
    _ = _ := by rw [hi,show 3*j+clock e=clock e+3*j by ac_rfl,iterate_add_apply,laps 7 (Or.inr rfl) j u up]

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (x y : Form) (word : String)
    (cert : follow (fun _ => false) x (digits word)=some y) : P (value x t) ↔ P (value y t) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits word) x y cert

private theorem index_chart {k z : ℕ} (div : coord k=131072*z) : ∃ t, k=58254+131072*t := by
  dsimp only [coord] at div
  have rem : z%9=4 := by omega
  exact ⟨z/9,by omega⟩

private theorem chart_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (gate : P (786430+1769472*t) ↔ P (9*(786430+1769472*t)-1)) :
    (P (8388586+18874368*t) ↔ P (2654201+5971968*t)) ∧
    (P (9*(8388586+18874368*t)-1) ↔ P (2834345+6377292*t)) := by
  have a := plain hp t (8388586,18874368) (786430,1769472) "HOHHHHD" (by decide +kernel)
  have b := plain hp t (7077869,15925248) (2654201,5971968) "OHH" (by decide +kernel)
  have c := plain hp t (75497273,169869312) (2834345,6377292) "OHOOHOHOOHHHOHHOOHH" (by decide +kernel)
  change P (8388586+18874368*t) ↔ P (786430+1769472*t) at a
  change P (7077869+15925248*t) ↔ P (2654201+5971968*t) at b
  change P (75497273+169869312*t) ↔ P (2834345+6377292*t) at c
  rw [show 9*(786430+1769472*t)-1=7077869+15925248*t by omega] at gate
  rw [show 9*(8388586+18874368*t)-1=75497273+169869312*t by omega]
  exact ⟨a.trans (gate.trans b),c⟩

private theorem scaled {k h j e w : ℕ} (decomp : h=15+3*j+e) (shape : coord k=2^h*w) :
    coord k=32768*(8^j*(2^e*w)) := by
  rw [shape,decomp,pow_add,pow_add,pow_mul,show (2:ℕ)^3=8 by decide,show (2:ℕ)^15=32768 by decide]; ring

private theorem chart {k h w : ℕ} (hh : 17≤h) (shape : coord k=2^h*w) :
    ∃ t, k=58254+131072*t := by
  apply index_chart (z:=2^(h-17)*w)
  rw [shape,show (131072:ℕ)=2^17 by decide,←Nat.mul_assoc,←pow_add,show 17+(h-17)=h by omega]

/-- One physical comparison at c is the sole nonordinary input. -/
theorem from_one_helper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k h j e w : ℕ} (hh : 17≤h) (decomp : h=15+3*j+e) (he : e<3)
    (shape : coord k=2^h*w) (phase : Phase e (2^e*(3^(11+2*j)*w)))
    (gate : P (helper k) ↔ P (9*helper k-1)) : P (parent k) ↔ P (9*parent k-1) := by
  have wp : 0<w := Nat.pos_of_ne_zero (by rintro rfl; simp [coord] at shape)
  obtain ⟨t,idx⟩:=chart hh shape
  have a : parent k=8388586+18874368*t := by rw [idx]; dsimp only [parent]; ring
  have c : helper k=786430+1769472*t := by rw [idx]; dsimp only [helper,coord]; omega
  rw [c] at gate
  have labels:=chart_labels hp t gate
  have s:=scaled decomp shape
  rw [idx] at s; dsimp only [coord] at s
  have coordS : 8^j*(2^e*w)=16+36*t := by clear * - s; omega
  have meet := residual_meeting j e w he wp phase
  dsimp only at meet
  rw [coordS,show 2^11*(81*(16+36*t))-7=2654201+5971968*t by clear * - t; norm_num; omega,
    show 3^11*(16+36*t)-7=2834345+6377292*t by clear * - t; norm_num; omega] at meet
  rw [a]
  exact labels.1.trans ((iter_label hp (rfl : shortcutStep^[11+3*j+clock e] (2654201+5971968*t)=_)).trans
    ((iter_label hp meet.symm).symm.trans labels.2.symm))

/-- This helper is admitted and strictly cheaper at the literal Six rank. -/
theorem helper_price {k h w : ℕ} (hh : 17≤h) (shape : coord k=2^h*w) :
    0<helper k ∧ helper k%9=1 ∧ helper k%144=46 ∧
    TriplingJoint224225Six.rank (helper k)<TriplingJoint224225Six.rank (parent k) := by
  obtain ⟨t,rfl⟩:=chart hh shape
  have c : helper (58254+131072*t)=786430+1769472*t := by dsimp only [helper,coord]; omega
  have B : parent (58254+131072*t)=8388586+18874368*t := by dsimp only [parent]; ring
  have free := permit_free (bl:=TriplingJoint224225Six.marks) (x:=(786430,1769472)) (by decide +kernel) t
  change TriplingJoint224225Six.Free (786430+1769472*t) at free
  rw [c,B]
  unfold TriplingJoint224225Six.rank
  rw [rank_free free]
  refine ⟨by omega,by omega,by omega,?_⟩
  unfold rank
  split <;> omega

/-- Each stated phase closes the physical parent with one call to its own original Below. -/
theorem at_six {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k h j e w : ℕ} (hh : 17≤h) (decomp : h=15+3*j+e) (he : e<3)
    (shape : coord k=2^h*w) (phase : Phase e (2^e*(3^(11+2*j)*w)))
    (below : TriplingAgreementBelowWith TriplingJoint224225Six.rank P (parent k)) :
    P (parent k) ↔ P (9*parent k-1) := by
  have fee:=helper_price hh shape
  exact from_one_helper hp hh decomp he shape phase (below _ fee.1 fee.2.1 fee.2.2.2)

abbrev rounds (h : ℕ) := (h-15)/3
abbrev rest (h : ℕ) := (h-15)%3
def width : ℕ → ℕ | 0 => 4 | 1 => 7 | _ => 9
def marker : ℕ → ℕ | 0 => 15 | 1 => 53 | _ => 99
abbrev binaryPeriod (h : ℕ) := 2^(width (rest h))
abbrev wStep (h m : ℕ) := binaryPeriod h*(9*3^m)
abbrev kStep (h m : ℕ) := 2^h*binaryPeriod h*3^m

private theorem scale_phase (e n : ℕ) (he : e<3) (bin : n ≡ marker e [MOD 2^(width e)]) :
    Phase e (2^e*n) ∧ n%2=1 := by
  interval_cases e <;> norm_num [Phase,width,marker,Nat.ModEq] at bin ⊢ <;> omega

private theorem right_odd {g w : ℕ} (p : (g*w)%2=1) : w%2=1 := by
  by_contra ne
  rw [Nat.mul_mod,show w%2=0 by omega,Nat.mul_zero] at p
  contradiction

private theorem unit_residue (a m n : ℕ) (cop : a.Coprime m) : ∃ x, a*x ≡ n [MOD m] := by
  obtain ⟨v,zero,hit⟩:=Nat.chineseRemainder cop 0 n
  obtain ⟨x,eqn⟩:=Nat.modEq_zero_iff_dvd.mp zero
  exact ⟨x,eqn ▸ hit⟩

/-- At each exact height the closed w progression can be prescribed in every ternary k class.
Both strides and the original parent are given explicitly. -/
theorem whole_ray (h m a : ℕ) (hh : 17≤h) :
    ∃ k₀ w₀ : ℕ, ∀ t : ℕ,
      let k:=k₀+kStep h m*t
      let w:=w₀+wStep h m*t
      w%2=1 ∧ k ≡ a [MOD 3^m] ∧ coord k=2^h*w ∧
      Phase (rest h) (2^(rest h)*(3^(11+2*rounds h)*w)) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith TriplingJoint224225Six.rank P (parent k) →
        (P (parent k) ↔ P (9*parent k-1)) := by
  let M:=binaryPeriod h
  let D:=9*3^m
  let g:=3^(11+2*rounds h)
  have dp : 0<D := by dsimp only [D]; positivity
  have mp : 0<M := by dsimp only [M,binaryPeriod]; positivity
  have copM : g.Coprime M := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have Dthree : D=3^(m+2) := by dsimp only [D]; rw [pow_add]; ring
  have copD : (2^h).Coprime D := Dthree ▸ ((by decide : Nat.Coprime 2 3).pow_left h).pow_right _
  have cop : M.Coprime D := Dthree ▸ ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨x,bx⟩:=unit_residue g M (marker (rest h)) copM
  obtain ⟨z,bz⟩:=unit_residue (2^h) D (2+9*a) copD
  let pair:=Nat.chineseRemainder cop x z
  let w₀:=pair.val+M*D*(2+9*a)
  have base : w₀ ≡ pair.val [MOD M*D] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have baseD := ((Nat.modEq_and_modEq_iff_modEq_mul cop).mpr base).2.trans pair.property.2
  have eqD := (baseD.mul_left (2^h)).trans bz
  have room : 2+9*a≤2^h*w₀ := by
    have first := Nat.le_mul_of_pos_left (2+9*a) (Nat.mul_pos mp dp)
    exact (first.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨s,scale⟩ := (Nat.modEq_iff_exists_eq_add room).mp eqD.symm
  let k₀:=a+3^m*s
  refine ⟨k₀,w₀,?_⟩
  intro t
  let k:=k₀+kStep h m*t
  let w:=w₀+wStep h m*t
  have shape : coord k=2^h*w := by
    dsimp only [k,w,coord,k₀,kStep,wStep]
    rw [Nat.mul_add (2^h) w₀,scale]; dsimp only [D,M]; ring
  have tr : k ≡ a [MOD 3^m] := by
    have eqn : k=a+3^m*(s+2^h*M*t) := by dsimp only [k,k₀,kStep,M]; ring
    rw [eqn]; exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have same : w ≡ w₀ [MOD M*D] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have bin := (((Nat.modEq_and_modEq_iff_modEq_mul cop).mpr (same.trans base)).1.trans pair.property.1).mul_left g
  have he : rest h<3 := Nat.mod_lt _ (by decide)
  have ok:=scale_phase (rest h) (g*w) he (bin.trans bx)
  have dec : h=15+3*rounds h+rest h := by dsimp only [rounds,rest]; omega
  exact ⟨right_odd ok.2,tr,shape,ok.1,fun _ hp below => at_six hp hh dec he shape ok.1 below⟩

#print axioms last_meeting
#print axioms residual_meeting
#print axioms from_one_helper
#print axioms helper_price
#print axioms at_six
#print axioms whole_ray
end CollatzConjecture.TriplingMinusTwentyTwoSingleHelper
