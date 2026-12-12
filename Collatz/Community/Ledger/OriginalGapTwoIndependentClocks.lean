import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent

/-! # The independent-clock square of the literal gap pair -/
namespace CollatzConjecture.OriginalGapTwoMeetingDescent

open Function
open TriplingProfile214ThickOriginalS (T odd_step_minus_one odd_run_endpoint)
open private head factor from Collatz.Community.Ledger.OriginalGapTwoMeetingDescent

/-- If neither orbit reaches the common last point sooner, an unequal-clock
meeting would shift forward to an earlier visit of one arm to that point. -/
theorem square_of_avoids {x y J z i j : ℕ} (first : TowerClockChart.FirstPair x y J z)
    (avoid : ∀ k<J, T^[k] x≠z ∧ T^[k] y≠z) (il : i≤J) (jl : j≤J) :
    T^[i] x=T^[j] y ↔ i=J ∧ j=J := by
  have cross {a b k l : ℕ} (hit : T^[k] a=T^[l] b) (lt : k<l) (cap : l≤J)
      (last : T^[J] b=z) (early : ∀ r<J, T^[r] a≠z) : False := by
    have shift:=congrArg (T^[J-l]) hit
    rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel cap,last] at shift
    exact early _ (by omega) shift
  constructor
  · intro meet
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (cross meet lt jl first.upper (fun k hk => (avoid k hk).1)).elim
    · subst j
      have same : i=J := by by_contra ne;exact first.earlier i (by omega) meet
      exact ⟨same,same⟩
    · exact (cross meet.symm gt il first.lower (fun k hk => (avoid k hk).2)).elim
  · rintro ⟨rfl,rfl⟩;exact first.lower.trans first.upper.symm

private theorem part {d u j : ℕ} (up : 0<u) (le : j≤d) :
    T^[j] (2^d*u-1)=3^j*(2^(d-j)*u)-1 := by
  have powEq : 2^d*u=2^j*(2^(d-j)*u) := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
  rw [powEq,odd_run_endpoint j _ (by positivity)]

private theorem growth {g : ℕ} (deep : 7≤g) : 3072*2^g<243*3^g := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le deep
  rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (by decide : 3072*2^7<243*3^7) (by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))

/-- The exact size of the target before rounding the tower cofactor. -/
theorem target_scale {a : ℕ} (phase : a%256=147) :
    256*(47+81*(a/256))=81*a+125 := by have := Nat.mod_add_div a 256;omega

private theorem last_bounds {g w : ℕ} (deep : 7≤g) (wp : 0<w) (phase : (3^(g+1)*w)%256=147) :
    let z:=47+81*((3^(g+1)*w)/256)
    12*(2^g*w)<z ∧ 2*3^8<z ∧ (z+1)%9=3 := by
  let a:=3^(g+1)*w
  let z:=47+81*(a/256)
  have scaled : 256*z=81*a+125 := target_scale phase
  have cmp:=Nat.mul_lt_mul_of_pos_right (growth deep) wp
  have first : 256*(12*(2^g*w))<256*z := calc
    _=(3072*2^g)*w := by ring
    _<(243*3^g)*w := cmp
    _=81*a := by dsimp only [a];rw [pow_succ];ring
    _<256*z := by omega
  obtain ⟨b,eb⟩ : (3:ℕ)^6∣a := (pow_dvd_pow 3 (by omega : 6≤g+1)).trans (dvd_mul_right _ _)
  have ph : 729*b ≡ 729*75 [MOD 256] := by
    change (3^6*b)%256=147
    simpa only [eb] using (show a%256=147 from phase)
  have bp : b%256=75 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 256 729) ph
  have lb := Nat.mod_le b 256
  rw [bp] at lb
  have aBound : 54675≤a := by change a=729*b at eb;omega
  exact ⟨Nat.lt_of_mul_lt_mul_left first,by change 13122<z;omega,by change (47+81*(a/256)+1)%9=3;omega⟩

private theorem no_short_repeat {z p : ℕ} (big : 2*3^8<z) (pp : 0<p) (small : p≤8) : T^[p] z≠z := by
  intro eq
  have cap := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) small)).trans_lt big
  have force := (OrdinaryAffineMeetingClocks.short_meeting (k:=1) (d:=0) (x:=z) (i:=p) (j:=0)
    (by decide) (by simpa only [zero_add,max_zero] using cap) (by simpa only [one_mul,Nat.add_zero,iterate_zero_apply] using eq)).1
  omega

/-- Adding one to the final point gives exactly one factor of three. Adding
one to an interior point of either odd tower gives at least two factors. -/
theorem first_visit {g w n : ℕ} (deep : 7≤g) (wp : 0<w) (form : n+3=2^(g+3)*w)
    (phase : (3^(g+1)*w)%256=147) : let z:=47+81*((3^(g+1)*w)/256)
    ∀ i<g+11, T^[i] n≠z ∧ T^[i] (n+2)≠z := by
  let a:=3^(g+1)*w
  let z:=47+81*(a/256)
  let m:=2^g*w
  have mp : 0 < m := Nat.mul_pos (by positivity) wp
  have raw : n+3=8*m := form.trans (factor g w)
  have upper : n+2=2^(g+3)*w-1 := by omega
  obtain ⟨l1,l2,l3⟩:=head mp raw
  have h1 : T (n+2)=12*m-1 := by
    rw [show n+2=2*(4*m)-1 by omega,odd_step_minus_one (4*m) (by positivity)];omega
  obtain ⟨early,large,ternary⟩:=last_bounds deep wp phase
  change 12*m<z at early
  change 2*3^8<z at large
  change (z+1)%9=3 at ternary
  have last:=first wp form phase
  have block {src x p : ℕ} (xp : 0<x) (div : 9∣x) (eq : T^[p] src=x-1) : T^[p] src≠z := by
    intro bad
    have exactx : x=z+1 := by omega
    rw [exactx,Nat.dvd_iff_mod_eq_zero] at div
    omega
  change ∀ i<g+11, T^[i] n≠z ∧ T^[i] (n+2)≠z
  intro i lt
  by_cases pre : i≤g+3
  · constructor
    · by_cases small : i≤3
      · interval_cases i <;> simp only [iterate_zero_apply,iterate_one,l1,l2,l3] <;> omega
      · let k:=i-3
        have ik : i=k+3 := by dsimp only [k];omega
        have le : k≤g := by omega
        have kp : 1≤k := by omega
        have atThree : T^[3] n=2^g*(3*w)-1 := by rw [l3];dsimp only [m];congr 1;ring
        have outcome : T^[i] n=3^(k+1)*(2^(g-k)*w)-1 := by
          rw [ik,iterate_add_apply,atThree,part (Nat.mul_pos (by decide : 0<3) wp) le,pow_succ];congr 1;ring
        apply block (by positivity) _ outcome
        exact (pow_dvd_pow 3 (by omega : 2≤k+1)).trans (dvd_mul_right _ _)
    · by_cases small : i≤1
      · interval_cases i <;> simp only [iterate_zero_apply,iterate_one,h1] <;> omega
      · have outcome := part (d:=g+3) wp pre
        rw [←upper] at outcome
        have div : 9∣3^i*(2^(g+3-i)*w) := (pow_dvd_pow 3 (by omega : 2 ≤ i)).trans (dvd_mul_right _ _)
        exact block (by positivity) div outcome
  · have avoid {x : ℕ} (finish : T^[g+11] x=z) : T^[i] x≠z := by
      intro hit
      let d:=g+11-i
      have p : 0<d := by dsimp only [d];omega
      have short : d≤8 := by dsimp only [d];omega
      apply no_short_repeat large p short
      calc T^[d] z=T^[d] (T^[i] x) := congrArg _ hit.symm
           _=T^[d+i] x := (iterate_add_apply ..).symm
           _=z := by rw [show d+i=g+11 by dsimp only [d];omega,finish]
    exact ⟨avoid last.lower,avoid last.upper⟩

/-- For every cofactor at height at least ten the only meeting in the entire
closed independent-clock square is the simultaneous last point. -/
theorem square {g w n i j : ℕ} (deep : 7≤g) (wp : 0<w) (form : n+3=2^(g+3)*w)
    (phase : (3^(g+1)*w)%256=147) (il : i≤g+11) (jl : j≤g+11) :
    T^[i] n=T^[j] (n+2) ↔ i=g+11 ∧ j=g+11 :=
  square_of_avoids (first wp form phase) (first_visit deep wp form phase) il jl

#print axioms square
end CollatzConjecture.OriginalGapTwoMeetingDescent
