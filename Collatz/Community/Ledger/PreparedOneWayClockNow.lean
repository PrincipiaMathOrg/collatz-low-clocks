import Collatz.Community.Ledger.DirectCountSensitiveCarry
import Collatz.Community.Ledger.PurePreparedLowerAnyClock

namespace CollatzConjecture.PreparedOneWayClockNow
open Function
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

def p (t : ℕ) := 808+66*t
def b (t : ℕ) := 517+42*t
def g (t : ℕ) := 291+24*t
def L (t : ℕ) : ℕ := 3^(p t)-1
def U (t : ℕ) : ℕ := 3^(b t)-17

private theorem base_room (t : ℕ) : L t+1=3^(p t) ∧ U t+17=3^(b t) ∧ 0<U t ∧ U t<L t := by
  have hb : 27 ≤ (3:ℕ)^(b t) :=
    (by decide : 27 ≤ (3:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by unfold b;omega))
  have hp : (3:ℕ)^(b t) ≤ 3^(p t) := Nat.pow_le_pow_right (by decide) (by unfold b p;omega)
  unfold L U
  omega

private theorem compression (o : ℕ) :
    (3:ℕ)^(46*o) ≤ 3^(17*o)*2^(46*o) := by
  have h := Nat.pow_le_pow_left (by decide : (3:ℕ)^29 ≤ 2^46) o
  rw [←pow_mul,←pow_mul] at h
  calc
    _ = 3^(17*o)*3^(29*o) := by rw [←pow_add];congr 1;omega
    _  ≤  _ := Nat.mul_le_mul_left _ h

theorem downward_exact (t I : ℕ) (hit : shortcutStep^[I] (L t)=U t) :
    (3:ℕ)^(46*b t+17*g t)<17^46*2^(63*I) := by
  let o := shortcutOddCount I (L t)
  let E := I-o
  let A := (2:ℕ)^I
  let B := (3:ℕ)^(b t)
  let s := (3:ℕ)^o
  let P := (3:ℕ)^(g t+o)
  obtain ⟨hl,hu,upos,ltLU⟩ := base_room t
  change U t+17=B at hu
  have ho := shortcutOddCount_le I (L t)
  have hsem : o+E=I := by dsimp [E,o];omega
  have hA : 0<A := by dsimp [A];positivity
  have hL : 0<L t := by omega
  have hlead : s*L t ≤ A*U t := by
    have h := shortcutSlope_mul_le_shortcutIterate I (L t)
    rw [shortcutSlope_eq_three_pow,hit] at h
    exact h
  have hso : s<A := by
    by_contra! hn
    have h1 := Nat.mul_le_mul_right (L t) hn
    have h2 := Nat.mul_lt_mul_of_pos_left ltLU hA
    omega
  have hp : p t+o=g t+o+b t := by unfold p g b;omega
  have hP : s*L t+s=P*B := by
    calc
      _ = s*(L t+1) := by ring
      _ = (3:ℕ)^(p t+o) := by rw [hl,pow_add];dsimp [s];ring
      _ = _ := by rw [hp,pow_add]
  have hAB : A*B=A*U t+17*A := by rw [←hu];ring
  have strict : P<A := by
    have hlt : P*B<A*B := by omega
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_right B hn)) hlt
  have hgap := Nat.mul_le_mul_right B (show P+1 ≤ A by omega)
  rw [Nat.add_mul,one_mul] at hgap
  have carry := DirectCountSensitiveCarry.carry I (L t)
  rw [hit] at carry
  change A*(U t+1) ≤ s*(L t+2^E) at carry
  simp only [Nat.mul_add,Nat.mul_one] at carry
  have he : A ≤ s*2^E := calc
    _ = 2^o*2^E := by rw [←pow_add,hsem] <;> rfl
    _  ≤  _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) o)
  have hspos : 0 < s := by dsimp [s]; positivity
  have hgap' : B+P*B ≤ A*B := by omega
  have hcarry' : A*B + s ≤ P*B+16*A+s*2^E := by omega
  have hbnd : B ≤ 17*(s*2^E) := by omega
  have hpow : (3:ℕ)^(46*b t) ≤ 17^46*3^(17*o)*2^(46*I) := calc
    _ = B^46 := by dsimp [B];rw [←pow_mul,Nat.mul_comm]
    _  ≤  (17*(s*2^E))^46 := Nat.pow_le_pow_left hbnd 46
    _ = 17^46*(3^(46*o)*2^(46*E)) := by
      dsimp only [s]
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm o 46,Nat.mul_comm E 46]
    _  ≤  17^46*((3^(17*o)*2^(46*o))*2^(46*E)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (compression o))
    _ = _ := by
      rw [show (17:ℕ)^46*(3^(17*o)*2^(46*o)*2^(46*E))=
          17^46*3^(17*o)*(2^(46*o)*2^(46*E)) by ring,←pow_add,
        show 46*o+46*E=46*I by omega]
  have high : (3:ℕ)^(17*(g t+o))<2^(17*I) := by
    have ht := Nat.pow_lt_pow_left strict (by decide : 17≠0)
    dsimp only [P,A] at ht
    rwa [←pow_mul,←pow_mul,Nat.mul_comm (g t+o) 17,Nat.mul_comm I 17] at ht
  calc
    _ = 3^(46*b t)*3^(17*g t) := by rw [pow_add]
    _  ≤  (17^46*3^(17*o)*2^(46*I))*3^(17*g t) :=
      Nat.mul_le_mul_right _ hpow
    _ = (17^46*2^(46*I))*3^(17*(g t+o)) := by
      rw [Nat.mul_add,pow_add];ring
    _ < (17^46*2^(46*I))*2^(17*I) :=
      Nat.mul_lt_mul_of_pos_left high (by positivity)
    _ = _ := by rw [mul_assoc,←pow_add,show 46*I+17*I=63*I by omega]

theorem downward_linear (t I : ℕ) (hit : shortcutStep^[I] (L t)=U t) :
    2403219+196560*t<3339*I := by
  let n := 46*b t+17*g t
  have h := downward_exact t I hit
  change (3:ℕ)^n<17^46*2^(63*I) at h
  have h53 := Nat.pow_lt_pow_left h (by decide : 53≠0)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at h53
  have hb := Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^84 ≤ 3^53) n
  rw [←pow_mul,←pow_mul,Nat.mul_comm 53 n] at hb
  have h17 := Nat.pow_le_pow_left (by decide +kernel : (17:ℕ)^46 ≤ 2^189) 53
  rw [←pow_mul,←pow_mul] at h17
  have hbound : (2:ℕ)^(84*n)<2^(189*53+63*I*53) := calc
    _  ≤  3^(n*53) := hb
    _ < 17^(46*53)*2^(63*I*53) := h53
    _  ≤  2^(189*53)*2^(63*I*53) := Nat.mul_le_mul_right _ h17
    _ = _ := by rw [←pow_add]
  have hlin : 84*n<189*53+63*I*53 := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hn)) hbound
  dsimp [n,b,g] at hlin
  omega

theorem upward_linear (t J : ℕ) (hit : shortcutStep^[J] (U t)=L t) :
    46*g t<17*J := by
  obtain ⟨hl,hu,_,_⟩ := base_room t
  have high := (shortcutIterate_add_one_bounds J (U t)).2
  rw [shortcutSlope_eq_three_pow,hit,hl] at high
  have ho := shortcutOddCount_le J (U t)
  have hscale : (3:ℕ)^shortcutOddCount J (U t)*(U t)+3^J
       ≤ 3^J*(U t+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ho)) _
  have hstrict : (2:ℕ)^J*3^(p t)<3^(J+b t) := calc
    _  ≤  3^shortcutOddCount J (U t)*(U t)+3^J := high
    _  ≤  3^J*(U t+1) := hscale
    _ < 3^J*3^(b t) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by rw [pow_add]
  have hp : p t=g t+b t := by unfold p g b;omega
  rw [hp,pow_add,pow_add,←mul_assoc] at hstrict
  have hcancel : (2:ℕ)^J*3^(g t)<3^J := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_right (3^(b t)) h)) hstrict
  have h46 := Nat.pow_lt_pow_left hcancel (by decide : 46≠0)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm J 46,Nat.mul_comm (g t) 46] at h46
  have h := h46.trans_le (compression J)
  have hh : (3:ℕ)^(46*g t)<3^(17*J) := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left ((2:ℕ)^(46*J)) hn
    rw [show (2:ℕ)^(46*J)*3^(17*J)=3^(17*J)*2^(46*J) by ring] at hm
    exact (not_lt_of_ge hm) h
  by_contra! hn
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hn)) hh

open PureIntegerRelayTail (a B)

/-- Original asynchronous contacts before the common preparation
clock obey a stronger count-sensitive gap floor. -/
theorem original_early_gap (t i j : ℕ) (early : min i j ≤ a t)
    (hit : shortcutStep^[i] (B t)=shortcutStep^[j] (9*B t-1)) :
    2403219+196560*t<3339*(max i j-min i j) := by
  have ha : a t-4=p t := by unfold a p;omega
  have lower_exit : shortcutStep^[a t] (B t)=L t := by rw [PurePreparedLowerAnyClock.lower_exit,ha] <;> rfl
  have upper_exit : shortcutStep^[a t] (9*B t-1)=U t := PureUpperMersenneEntry.upper_exit t
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij] at early ⊢
    rw [max_eq_right hij]
    have h := congrArg (shortcutStep^[a t-i]) hit
    rw [←iterate_add_apply,←iterate_add_apply,
      show a t-i+i=a t by omega,show a t-i+j=j-i+a t by omega,
      iterate_add_apply,lower_exit,upper_exit] at h
    have hh := upward_linear t (j-i) h.symm
    unfold g at hh
    omega
  · rw [min_eq_right hji] at early ⊢
    rw [max_eq_left hji]
    have h := congrArg (shortcutStep^[a t-j]) hit
    rw [←iterate_add_apply,←iterate_add_apply,
      show a t-j+j=a t by omega,show a t-j+i=i-j+a t by omega,
      iterate_add_apply,lower_exit,upper_exit] at h
    exact downward_linear t (i-j) h

#print axioms downward_exact
#print axioms downward_linear
#print axioms upward_linear
#print axioms original_early_gap
end CollatzConjecture.PreparedOneWayClockNow
