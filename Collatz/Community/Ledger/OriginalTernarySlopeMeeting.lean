import Collatz.Community.Ledger.OriginalParallelRayMeeting
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! # Dyadic meeting cylinders for affine rays of ternary slope

At a rational parameter making the steeper ray equal to -1/3, it goes to
zero in one odd step. The other ray has a ternary denominator. Its numerator
can be halved until odd between successive cancellations of that denominator.
The resulting finite words have the same length and equalize the two slopes.
All physical contacts below are on natural-number shortcut trajectories.
-/
namespace CollatzConjecture.OriginalTernarySlopeMeeting

open Function TriplingPhysicalBitHorizonWords OriginalParallelRayMeeting
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 320000

private theorem factor_two (N : ℤ) (nonzero : N≠0) :
    ∃ e : ℕ, ∃ k : ℤ, Odd k ∧ N=(2:ℤ)^e*k := by
  have nz : N.natAbs≠0 := by simpa using nonzero
  obtain ⟨e,k,odd,eqn⟩:=Nat.exists_eq_two_pow_mul_odd nz
  have lifted : (N.natAbs:ℤ)=(2:ℤ)^e*(k:ℤ) := by exact_mod_cast eqn
  have ok : Odd (k:ℤ) := by exact_mod_cast odd
  rcases Int.natAbs_eq N with pos|neg
  · exact ⟨e,k,ok,pos.trans lifted⟩
  · refine ⟨e,-(k:ℤ),ok.neg,?_⟩
    rw [neg,lifted];ring

private theorem zeros (e : ℕ) (v : List Bool) :
    odds (List.replicate e false++v)=odds v ∧
    offset (List.replicate e false++v)=2^e*offset v := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [List.replicate_succ,List.cons_append,odds,offset,ih.1,ih.2,pow_succ']
    exact ⟨trivial,by ring⟩

/-- The signed numerator is used only to specify a finite parity word.
The division condition is an ordinary integer identity. -/
private theorem clear_word (p : ℕ) (N : ℤ) (unit : 0<p → ¬(3:ℤ)∣N) :
    ∃ v : List Bool, odds v=p ∧ ((2:ℤ)^v.length ∣ N+(offset v:ℤ)) := by
  induction p generalizing N with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ p ih =>
    have no3 := unit (Nat.succ_pos _)
    have nonzero : N≠0 := by rintro rfl;exact no3 (dvd_zero _)
    obtain ⟨e,k,ok,form⟩:=factor_two N nonzero
    have notk : ¬(3:ℤ)∣k := fun h=>no3 (form ▸ dvd_mul_of_dvd_right h _)
    have op : Odd ((3:ℤ)^p) := (by decide : Odd (3:ℤ)).pow
    obtain ⟨b,halves⟩ : ∃ b : ℤ, k+(3:ℤ)^p=2*b := by
      obtain ⟨c,hc⟩:=ok
      obtain ⟨d,hd⟩:=op
      exact ⟨c+d+1,by omega⟩
    have next : 0<p → ¬(3:ℤ)∣b := by
      rintro pp ⟨t,ht⟩
      apply notk
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne'
      refine ⟨2*t-3^j,?_⟩
      rw [pow_succ'] at halves
      omega
    obtain ⟨w,oddw,c,dvd⟩:=ih b next
    let v := List.replicate e false++true::w
    have oddv : odds v=p+1 := by rw [zeros e (true::w)|>.1,odds,oddw]
    have off : offset v=2^e*(3^p+2*offset w) := by
      rw [zeros e (true::w)|>.2,offset,oddw]
    refine ⟨v,oddv,c,?_⟩
    have lenv : v.length=e+(w.length+1) := by simp [v]
    rw [lenv]
    rw [off,form]
    push_cast
    calc
      _ = (2:ℤ)^e*(k+3^p+2*offset w) := by ring
      _ = (2:ℤ)^e*(2*(b+offset w)) := by rw [halves];ring
      _ = _ := by rw [dvd,pow_add,pow_succ];ring

private theorem low_dvd {a b v d t L off :ℕ}
    (high : 2^L ∣3*(a+3^(v+d)*t)+1)
    (signed : (2:ℤ)^L ∣ (3:ℤ)^(d+1)*(b:ℤ)-3*a-1+off) :
    2^L ∣3^(d+1)*(b+3^v*t)+off := by
  have casted : (2:ℤ)^L ∣ 3*((a:ℤ)+3^(v+d)*(t:ℤ))+1 := by exact_mod_cast high
  have add := dvd_add casted signed
  have eqn : 3*((a:ℤ)+3^(v+d)*(t:ℤ))+1+
      (3^(d+1)*(b:ℤ)-3*a-1+off)=3^(d+1)*(b+3^v*t)+off := by
    rw [pow_add,pow_succ];ring
  rw [eqn] at add
  exact_mod_cast add

private theorem affine {r a u t0 x o : ℕ}
    (at0 : T^[r] (a+3^u*t0)=x) (odd : shortcutOddCount r (a+3^u*t0)=o) (k : ℕ) :
    T^[r] (a+3^u*(t0+2^r*k))=x+3^(u+o)*k := by
  rw [show a+3^u*(t0+2^r*k)=a+3^u*t0+2^r*(3^u*k) by ring,
    shortcutIterate_add_pow,at0,shortcutSlope_eq_three_pow,odd,pow_add];ring

private theorem ordered (a b v d : ℕ) : Sync a (3^(v+d)) b (3^v) := by
  let N : ℤ := (3:ℤ)^(d+1)*(b:ℤ)-3*a-1
  have unit : ¬(3:ℤ)∣N := by
    rintro ⟨j,eqn⟩
    dsimp [N] at eqn
    rw [pow_succ'] at eqn
    have eqn' : 3*((3:ℤ)^d*b-a-j)=1 := by linear_combination eqn
    omega
  obtain ⟨w,oddw,word⟩:=clear_word (d+1) N (fun _=>unit)
  have room : 0<w.length := by have le:=odds_le w;omega
  obtain ⟨base,_,select⟩:=linear_class (p:=2^w.length) (a:=3^(v+d+1)) (b:=3*a+1) (t:=0)
    (by positivity) ((by decide : Nat.Coprime 2 3).pow ..)
  have hi : 2^w.length∣3*(a+3^(v+d)*base)+1 := by
    simpa only [pow_succ',Nat.mul_assoc,show ∀ x : ℕ, 3*a+1+x=3*a+x+1 by intro;omega,
      Nat.mul_add] using Nat.modEq_zero_iff_dvd.mp ((select base).mpr Nat.ModEq.rfl)
  have lo := low_dvd hi word
  let upper := true :: List.replicate (w.length-1) false
  have rest : odds (List.replicate (w.length-1) false)=0 ∧
      offset (List.replicate (w.length-1) false)=0 := by
    simpa [odds,offset] using zeros (w.length-1) []
  have upp : odds upper=1 ∧ offset upper=1 := by simp [upper,odds,offset,rest.1,rest.2]
  have len : upper.length=w.length := by simp [upper];omega
  obtain ⟨x,ex⟩:=hi
  obtain ⟨y,ey⟩:=lo
  have upperRoute : Route upper (a+3^(v+d)*base) x := by
    apply (route_iff ..).mpr
    rw [upp.1,upp.2,len,pow_one];exact ex.symm
  have lowerRoute : Route w (b+3^v*base) y := by
    apply (route_iff ..).mpr
    rw [oddw];exact ey.symm
  obtain ⟨hx,ox⟩:=itinerary upperRoute
  rw [len] at hx ox
  obtain ⟨hy,oy⟩:=itinerary lowerRoute
  apply prepend (k:=w.length) (c:=base) _ _ (parallel x y (v+d+1))
  · exact affine hx (ox.trans upp.1)
  · simpa only [Nat.add_assoc] using affine hy (oy.trans oddw)

/-- Two arbitrary natural affine rays whose slopes are powers of three have
a common shortcut clock on an entire dyadic cylinder. -/
theorem all_rays (a b u v : ℕ) : Sync a (3^u) b (3^v) := by
  rcases Nat.le_total v u with le|le
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
    exact ordered a b v d
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
    exact (ordered b a u d).symm

/-- A meeting cylinder can be found inside every prescribed binary cylinder. -/
theorem refine_address (a b u v c l : ℕ) :
    ∃ r z : ℕ, ∀ t : ℕ,
      T^[l+r] (a+3^u*(c+2^l*(z+2^r*t))) =
      T^[l+r] (b+3^v*(c+2^l*(z+2^r*t))) := by
  let x:=a+3^u*c
  let y:=b+3^v*c
  obtain ⟨r,z,hit⟩ := all_rays (T^[l] x) (T^[l] y)
    (u+shortcutOddCount l x) (v+shortcutOddCount l y)
  refine ⟨r,z,fun t=>?_⟩
  rw [Nat.add_comm l r,iterate_add_apply,iterate_add_apply,
    affine (r:=l) (a:=a) (u:=u) (t0:=c) rfl rfl,
    affine (r:=l) (a:=b) (u:=v) (t0:=c) rfl rfl]
  exact hit t

/-- Every positive gap in the crest exponent can close, with any prescribed
initial binary residue for the smaller cofactor. -/
theorem crest_gap (s l c : ℕ) :
    ∃ j r : ℕ, l≤j ∧ 0<r ∧ r≡c [MOD 2^l] ∧ ∀ t : ℕ,
      T^[j] (3^s*(r+2^j*t)-1)=T^[j] ((r+2^j*t)-1) := by
  let a:=c+2^l
  have ap : 0<a := by dsimp [a];positivity
  obtain ⟨j,z,hit⟩:=refine_address (3^s-1) 0 s 0 (a-1) l
  refine ⟨l+j,a+2^l*z,Nat.le_add_right ..,Nat.add_pos_left ap _,?_,?_⟩
  · change c+2^l+2^l*z≡c [MOD 2^l]
    rw [show c+2^l+2^l*z=c+2^l*(1+z) by ring]
    exact Nat.add_mul_mod_self_left ..
  · intro t
    have base : a+2^l*z+2^(l+j)*t=1+((a-1)+2^l*(z+2^j*t)) := by
      have sub : 1+(a-1)=a := by omega
      rw [pow_add,Nat.mul_add,←Nat.add_assoc,sub];ring
    have shift (m : ℕ) : 3^s*(1+m)-1=(3^s-1)+3^s*m := by
      rw [Nat.mul_add,Nat.mul_one];have pos : 0<3^s := by positivity
      omega
    rw [base,shift]
    simpa only [Nat.zero_add,pow_zero,Nat.one_mul,Nat.add_sub_cancel_left] using hit t

/-- All crest gaps close inside the phase of the larger terminal cofactor
that is seven modulo sixteen. -/
theorem high_seven (s : ℕ) :
    ∃ j r : ℕ, 4≤j ∧ 0<r ∧
      ∀ t : ℕ, let n:=r+2^j*t
        (3^s*n)%16=7 ∧ Odd n ∧ T^[j] (3^s*n-1)=T^[j] (n-1) := by
  obtain ⟨c,_,inv⟩:=linear_class (p:=2^4) (a:=3^s) (b:=0) (t:=7)
    (by decide) ((by decide : Nat.Coprime 2 3).pow ..)
  have phase : 3^s*c≡7 [MOD 16] := by
    simpa only [Nat.zero_add] using (inv c).mpr Nat.ModEq.rfl
  obtain ⟨j,r,jp,rp,rc,hit⟩:=crest_gap s 4 c
  refine ⟨j,r,jp,rp,fun t=>?_⟩
  dsimp only
  have binary : r+2^j*t≡r [MOD 2^j] := Nat.add_mul_mod_self_left ..
  have same : r+2^j*t≡r [MOD 16] := binary.of_dvd (by exact pow_dvd_pow 2 jp)
  have high := ((same.trans rc).mul_left (3^s)).trans phase
  have rem : (3^s*(r+2^j*t))%16=7 := high
  have odd : Odd (3^s*(r+2^j*t)) := Nat.odd_iff.mpr (by omega)
  exact ⟨rem,(Nat.odd_mul.mp odd).2,hit t⟩

/-- Scaling both ternary slopes by the same odd number preserves the contact
class, since that number is invertible at every power of two. -/
theorem odd_common (a b u v k : ℕ) (odd : Odd k) :
    Sync a (k*3^u) b (k*3^v) := by
  obtain ⟨r,c,hit⟩:=all_rays a b u v
  obtain ⟨z,_,inv⟩:=linear_class (p:=2^r) (a:=k) (b:=0) (t:=c) (by positivity)
    (odd.coprime_two_left.pow_left r)
  let start:=z+2^r*c
  have phase : k*start≡c [MOD 2^r] := by
    simpa only [Nat.zero_add] using (inv start).mpr (Nat.add_mul_mod_self_left ..)
  have kp : 0<k := by obtain ⟨d,dk⟩:=odd;omega
  have left : c≤k*start := calc
    c ≤ 2^r*c := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ start := Nat.le_add_left ..
    _ ≤ _ := Nat.le_mul_of_pos_left _ kp
  obtain ⟨q,cq⟩:=(Nat.modEq_iff_dvd' left).mp phase.symm
  have eqn : k*start=c+2^r*q := by omega
  refine ⟨r,start,fun t=>?_⟩
  have arg (x A : ℕ) : x+k*A*(start+2^r*t)=x+A*(c+2^r*(q+k*t)) := by
    rw [show k*A*(start+2^r*t)=A*(k*start+2^r*(k*t)) by ring,eqn];ring
  rw [arg,arg,hit]

#print axioms all_rays
#print axioms refine_address
#print axioms crest_gap
#print axioms high_seven
#print axioms odd_common
end CollatzConjecture.OriginalTernarySlopeMeeting
