import Collatz.Community.Ledger.ForwardLinkOnEG
import Collatz.Ledger.ShortcutForkFirstContact

/-! # Simultaneous zero centers force the excluded adjacent merger

Every finite inverse word out of rational zero has denominator exactly
three to the number of odd steps. Inverse words of the adjacent tips
therefore have the same denominator. A sufficiently deep ordinary
integer near their common center inherits the offset-one meeting.
-/
namespace CollatzConjecture.OriginalAdjacentZeroCenter

open Function
open ForwardLinkOnEG (EG)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 500000

/-- The word is read from the signed starting point toward zero.
The inverse of an even step doubles its magnitude. The inverse of an
odd step sends a magnitude y to (2y+1)/3. -/
abbrev Word := List Bool

def odds : Word → ℕ
  | [] => 0
  | false::w => odds w
  | true::w => odds w+1

def denom (w : Word) := 3^(odds w)

def num : Word → ℕ
  | [] => 0
  | false::w => 2*num w
  | true::w => 2*num w+denom w

private theorem denom_pos (w : Word) : 0<denom w := by unfold denom;positivity
private theorem denom_odd (w : Word) : denom w%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
private theorem zero_num {w : Word} (zero : odds w=0) : num w=0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [num,ih zero,Nat.mul_zero]
    · simp [odds] at zero

/-- The displayed power of three is the reduced denominator of the
magnitude of every nonintegral predecessor of zero. -/
theorem unit_num {w : Word} (pos : 0<odds w) : ¬3∣num w := by
  induction w with
  | nil => simp [odds] at pos
  | cons b w ih =>
    cases b
    · have h:=ih pos
      change ¬3∣2*num w
      omega
    · change ¬3∣2*num w+denom w
      by_cases h : odds w=0
      · rw [zero_num h];simp [denom,h]
      · obtain ⟨a,eqn⟩:=Nat.exists_eq_succ_of_ne_zero h
        have dv : 3∣denom w := ⟨3^a,by rw [denom,eqn,pow_succ];ring⟩
        have notThree:=ih (by omega)
        omega

/-- Magnitudes of adjacent signed tips satisfy upper = 2 lower - 1. -/
def Adjacent (l r : Word) := denom l*(num r+denom r)=denom r*(2*num l)

private theorem power_step {a b : ℕ} (lt : a<b) : ∃ q, (3:ℕ)^b=3^a*(3*q) := by
  obtain ⟨k,eqn⟩:=Nat.exists_eq_add_of_le (by omega : a+1 ≤ b)
  exact ⟨3^k,by rw [eqn,pow_add,pow_succ];ring⟩

theorem same_odds {l r : Word} (pair : Adjacent l r) : odds l=odds r := by
  change denom l*(num r+denom r)=denom r*(2*num l) at pair
  rcases lt_trichotomy (odds l) (odds r) with lt|same|gt
  · obtain ⟨q,scale⟩:=power_step lt
    change denom r=denom l*(3*q) at scale
    have small : num r+denom r=3*(q*(2*num l)) := by
      apply Nat.eq_of_mul_eq_mul_left (denom_pos l)
      exact pair.trans (by rw [scale];ring)
    have high : 3∣denom r := ⟨denom l*q,by rw [scale];ring⟩
    exact ((unit_num (w:=r) (by omega)) (by omega)).elim
  · exact same
  · obtain ⟨q,scale⟩:=power_step gt
    change denom l=denom r*(3*q) at scale
    have small : 3*(q*(num r+denom r))=2*num l := by
      apply Nat.eq_of_mul_eq_mul_left (denom_pos r)
      calc _ = denom l*(num r+denom r) := by rw [scale];ring
           _ = _ := pair
    exact ((unit_num (w:=l) (by omega)) (by omega)).elim

private theorem pair_values {l r : Word} (h : Adjacent l r) :
    denom l=denom r ∧ num r+denom r=2*num l := by
  have d : denom l=denom r := congrArg (fun z : ℕ => 3^z) (same_odds h)
  exact ⟨d,Nat.eq_of_mul_eq_mul_left (denom_pos r) (by simpa only [Adjacent,d] using h)⟩

private theorem parity {D x a m : ℕ} (odd : D%2=1) (shape : D*x+a=2*m) : x%2=a%2 := by
  have den : D ≡ 1 [MOD 2] := odd
  have same : D*x+a ≡ x+a [MOD 2] := by simpa only [Nat.one_mul] using (den.mul_right x).add_right a
  have zero:=same.symm.trans (Nat.modEq_zero_iff_dvd.mpr (show 2∣D*x+a from ⟨m,shape⟩))
  change (x+a)%2=0 at zero
  omega

/-- The actual integer word removes exactly the prescribed binary
displacement and cancels the entire odd denominator. -/
theorem word_exit (w : Word) {x z : ℕ} (mass : denom w*x+num w=2^w.length*z) : T^[w.length] x=z := by
  induction w generalizing x with
  | nil => simpa [denom,odds,num] using mass
  | cons b w ih =>
    have evenMass : denom (b::w)*x+num (b::w)=2*(2^w.length*z) := by
      rw [mass,List.length_cons,pow_succ];ring
    have par:=parity (denom_odd (b::w)) evenMass
    rw [List.length_cons,iterate_succ_apply]
    apply ih
    cases b
    · change x%2=(2*num w)%2 at par
      have ev : Even x := Nat.even_iff.mpr (by omega)
      have twice : 2*T x=x := by simp only [shortcutStep,ite_eq_left ev];omega
      change denom w*x+2*num w=2*(2^w.length*z) at evenMass
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc 2*(denom w*T x+num w)=denom w*(2*T x)+2*num w := by ring
           _ = _ := by rw [twice];exact evenMass
    · change x%2=(2*num w+denom w)%2 at par
      have mod : x%2=1 := by simpa [Nat.add_mod,denom_odd] using par
      have od : ¬Even x := fun he=>by have :=Nat.even_iff.mp he;omega
      have twice : 2*T x=3*x+1 := by simp only [shortcutStep,ite_eq_right od];omega
      change 3^(odds w+1)*x+(2*num w+denom w)=2*(2^w.length*z) at evenMass
      rw [pow_succ] at evenMass
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc 2*(denom w*T x+num w)=denom w*(2*T x)+2*num w := by ring
           _ = (denom w*3)*x+(2*num w+denom w) := by rw [twice];ring
           _ = _ := evenMass

theorem padded_exit {w : Word} {x z t : ℕ} (room : w.length ≤ t)
    (mass : denom w*x+num w=2^t*z) : T^[t] x=z := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le room
  rw [pow_add,Nat.mul_assoc] at mass
  rw [Nat.add_comm,iterate_add_apply,word_exit w mass,shortcutFork_halvings]

def mass (w : Word) (v : ℕ) := denom w*(4*v-1)+num w

/-- Every sufficiently close integer has the offset-one merger excluded by EG. -/
theorem merger {l r : Word} {v t : ℕ} (pair : Adjacent l r) (vp : 0<v)
    (lr : l.length ≤ t) (rr : r.length ≤ t+1) (address : 2^t∣mass l v) :
    T^[t] (4*v-1)=T^[t+1] (8*v-1) := by
  obtain ⟨z,hz⟩:=address
  obtain ⟨d,relation⟩:=pair_values pair
  have up : denom r*(8*v-1)+num r=2*mass l v := by
    have value : 8*v-1=2*(4*v-1)+1 := by omega
    rw [value,Nat.mul_add,Nat.mul_one,show
      denom r*(2*(4*v-1))=2*(denom r*(4*v-1)) by ring]
    unfold mass
    rw [d]
    omega
  rw [padded_exit lr hz]
  apply (padded_exit rr _).symm
  rw [up,hz,pow_succ];ring

/-- Signed rational point represented by an inverse word out of zero. -/
def value (w : Word) : ℚ := -(num w:ℚ)/(denom w:ℚ)

private theorem denom_ne (w : Word) : (denom w:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (denom_pos w))

private theorem value_even (w : Word) : value (false::w)=2*value w := by
  change -((2*num w:ℕ):ℚ)/(denom w:ℚ)=2*(-(num w:ℚ)/(denom w:ℚ))
  push_cast
  ring

private theorem value_odd (w : Word) : value (true::w)=(2*value w-1)/3 := by
  have h : value w*(denom w:ℚ)=-(num w:ℚ) := ((div_eq_iff (denom_ne w)).mp
    (show -(num w:ℚ)/(denom w:ℚ)=value w from rfl)).symm
  change -((2*num w+denom w:ℕ):ℚ)/((3^(odds w+1):ℕ):ℚ)=(2*value w-1)/3
  rw [pow_succ]
  change -((2*num w+denom w:ℕ):ℚ)/((denom w*3:ℕ):ℚ)=_
  push_cast
  apply (div_eq_iff (mul_ne_zero (denom_ne w) (by decide : (3:ℚ)≠0))).mpr
  nlinarith only [h]

/-- On rationals with odd denominator, parity is the parity of the numerator. -/
def rationalStep (x : ℚ) := if Even x.num then x/2 else (3*x+1)/2

private theorem word_of_hit {z : ℚ} {k : ℕ} (hit : rationalStep^[k] z=0) :
    ∃ w : Word, w.length=k ∧ value w=z := by
  induction k generalizing z with
  | zero =>
    change z=0 at hit
    exact ⟨[],rfl,by rw [hit];norm_num [value,num,denom,odds]⟩
  | succ k ih =>
    rw [iterate_succ_apply] at hit
    obtain ⟨w,len,ref⟩:=ih hit
    by_cases even : Even z.num
    · refine ⟨false::w,by rw [List.length_cons,len],?_⟩
      rw [value_even,ref,rationalStep,ite_eq_left even]
      ring
    · refine ⟨true::w,by rw [List.length_cons,len],?_⟩
      rw [value_odd,ref,rationalStep,ite_eq_right even]
      ring

private theorem adjacent_of_center {l r : Word} {c : ℚ}
    (left : value l=4*c-1) (right : value r=8*c-1) : Adjacent l r := by
  have lo : -(num l:ℚ)=(4*c-1)*(denom l:ℚ) := (div_eq_iff (denom_ne l)).mp left
  have hi : -(num r:ℚ)=(8*c-1)*(denom r:ℚ) := (div_eq_iff (denom_ne r)).mp right
  have result : (denom l:ℚ)*((num r:ℚ)+(denom r:ℚ))=(denom r:ℚ)*(2*(num l:ℚ)) := by
    linear_combination -(denom l:ℚ)*hi+2*(denom r:ℚ)*lo
  exact_mod_cast result

private theorem mass_cast {w : Word} {c : ℚ} {v : ℕ} (ref : value w=4*c-1) (vp : 0<v) :
    (mass w v:ℚ)=4*(denom w:ℚ)*((v:ℚ)-c) := by
  have rel : -(num w:ℚ)=(4*c-1)*(denom w:ℚ) := (div_eq_iff (denom_ne w)).mp ref
  unfold mass
  push_cast [Nat.cast_sub (by omega : 1 ≤ 4*v)]
  nlinarith only [rel]

/-- Every affine expanding orbit with two rational zero-hitting tips
eventually has an ordinary offset-one merger at the same fixed clock.
The affine translation may have either sign. -/
theorem affine_obstruction {a b d : ℕ} {c e : ℚ} {v : ℕ→ℕ}
    (low : rationalStep^[a] (4*c-1)=0) (high : rationalStep^[b] (8*c-1)=0)
    (fixed : (2:ℚ)^d*c+e=c) (step : ∀ n, (v (n+1):ℚ)=(2:ℚ)^d*(v n:ℚ)+e)
    (pos : ∀ n, 0<v n) :
    let t:=max a (b-1)
    ∀ n, t ≤ d*n →
      T^[t] (4*v n-1)=T^[t+1] (8*v n-1) ∧ ¬EG (v n) := by
  obtain ⟨l,lt,lc⟩:=word_of_hit low
  obtain ⟨r,rt,rc⟩:=word_of_hit high
  have pair:=adjacent_of_center lc rc
  have shift : e=c-(2:ℚ)^d*c := by linarith only [fixed]
  have scale (n : ℕ) : mass l (v (n+1))=2^d*mass l (v n) := by
    have eqn : (mass l (v (n+1)):ℚ)=(2:ℚ)^d*(mass l (v n):ℚ) := by
      rw [mass_cast lc (pos _),mass_cast lc (pos _),step,shift]
      ring
    exact_mod_cast eqn
  have grow (n : ℕ) : mass l (v n)=2^(d*n)*mass l (v 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [scale,ih,Nat.mul_succ,pow_add];ring
  dsimp only
  intro n deep
  let t:=max a (b-1)
  have div : 2^t∣mass l (v n) := by
    rw [grow]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 deep) _
  have meet:=merger pair (pos n) (by dsimp only [t];omega) (by dsimp only [t];omega) div
  exact ⟨meet,fun eg=>eg.2.2.2 t meet⟩

theorem no_EG_orbit {a b d : ℕ} {c e : ℚ} {v : ℕ→ℕ} (dp : 0<d)
    (low : rationalStep^[a] (4*c-1)=0) (high : rationalStep^[b] (8*c-1)=0)
    (fixed : (2:ℚ)^d*c+e=c) (step : ∀ n, (v (n+1):ℚ)=(2:ℚ)^d*(v n:ℚ)+e)
    (pos : ∀ n, 0<v n) : ¬∀ n, EG (v n) := by
  let t:=max a (b-1)
  exact fun all=>(affine_obstruction low high fixed step pos t (Nat.le_mul_of_pos_left t dp)).2 (all t)

private def exampleLow : Word := [true,true,true,true,false,false,false,true,true,true]
private def exampleHigh : Word := [true,true,true,true,true,false,true,false,false,false,false,false,true]

/-- The bad-phase center -500/2187 has two zero-hitting tips. Its
integer class already merges at clocks 12 and 13. -/
theorem example_rational :
    rationalStep^[10] (4*(-500/2187)-1)=0 ∧ rationalStep^[13] (8*(-500/2187)-1)=0 := by
  decide +kernel

theorem example_integers (k : ℕ) :
    T^[12] (4*(932+1024*k)-1)=1991+2187*k ∧ T^[13] (8*(932+1024*k)-1)=1991+2187*k := by
  constructor
  · apply padded_exit (w:=exampleLow) (by decide)
    rw [show denom exampleLow=2187 by decide,show num exampleLow=4187 by decide];omega
  · apply padded_exit (w:=exampleHigh) (by decide)
    rw [show denom exampleHigh=2187 by decide,show num exampleHigh=6187 by decide];omega

#print axioms same_odds
#print axioms affine_obstruction
#print axioms no_EG_orbit
#print axioms example_integers

end CollatzConjecture.OriginalAdjacentZeroCenter
