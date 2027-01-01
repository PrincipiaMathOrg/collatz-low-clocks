import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Community.Ledger.TriplingSparseFirstContact

namespace CollatzConjecture.Profile214TwoRunSource

open Function
open SparseExponentialFamily (step_even step_odd tower)
open TriplingSparseObstruction (oorWitness)

def parent (k : ℕ) := 10 + 144*k
def source (k : ℕ) := 4*parent k-1

private theorem source_linear (k q w : ℕ) (phase : 17+243*k=2^q*w) :
    27*source k+35=64*(2^q*w) := by
  unfold source parent
  omega

private theorem first_two (k : ℕ) : shortcutStep^[2] (source k)=9*parent k-1 := by
  have e1 : shortcutStep (source k)=6*parent k-1 := by
    rw [show source k=2*(2*parent k)-1 by unfold source; omega, step_odd _ (by unfold parent; omega)]
    omega
  have e2 : shortcutStep (6*parent k-1)=9*parent k-1 := by
    rw [show 6*parent k-1=2*(3*parent k)-1 by omega, step_odd _ (by unfold parent; omega)]
    omega
  change shortcutStep (shortcutStep (source k))=_
  rw [e1,e2]

private theorem source_prefix (k q w : ℕ) (phase : 17+243*k=2^q*w) :
    shortcutStep^[4] (source k)=2^(q+2)*w-1 := by
  have e3 : shortcutStep (9*parent k-1)=2*(4*(17+243*k)-1) := by
    rw [show 9*parent k-1=2*(45+648*k)-1 by unfold parent; omega,
      step_odd _ (by omega)]
    omega
  rw [pow_add]
  change shortcutStep (shortcutStep (shortcutStep^[2] (source k)))=_
  rw [first_two,e3,step_even,phase]
  congr 1
  ring

private theorem even_tail (p X : ℕ) : shortcutStep^[p] (2^p*X)=X := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [iterate_succ_apply, show 2^(p+1)*X=2*(2^p*X) by ring,step_even,ih]

/-- The pure two-run lift has exactly one odd run followed by the chosen even tail. -/
theorem source_to_target {k q w p X : ℕ} (phase : 17+243*k=2^q*w)
    (hw : 0<w) (bridge : 3^(q+2)*w=2^p*X+1) :
    shortcutStep^[p+(q+6)] (source k)=X := by
  rw [iterate_add_apply,show q+6=q+2+4 by omega,iterate_add_apply,source_prefix k q w phase,
    tower _ _ hw,bridge,Nat.add_sub_cancel,even_tail]

theorem upper_to_target {k q w p X : ℕ} (phase : 17+243*k=2^q*w)
    (hw : 0<w) (bridge : 3^(q+2)*w=2^p*X+1) :
    shortcutStep^[p+(q+4)] (9*parent k-1)=X := by
  rw [←first_two,←iterate_add_apply,show p+(q+4)+2=p+(q+6) by omega]
  exact source_to_target phase hw bridge

private theorem source_fuel_of_cross {k q w p X : ℕ}
    (phase : 17+243*k=2^q*w) (bridge : 3^(q+2)*w=2^p*X+1)
    (bound : 2^(2*q+7)*3^(q+2) ≤ 2^q*2^p*X) : 2*q+8 ≤ (source k).size := by
  have source_ge : 2^q*w ≤ source k := by
    have eq := source_linear k q w phase
    omega
  apply Nat.succ_le_of_lt
  apply Nat.lt_size.mpr
  exact Nat.le_of_not_gt fun bad => by
    have small : 2^q*w < 2^(2*q+7) := Nat.lt_of_le_of_lt source_ge bad
    have cross := Nat.mul_lt_mul_of_pos_right small (show 0<3^(q+2) by positivity)
    have large : 2^q*2^p*X ≤ (2^q*w)*3^(q+2) := by
      rw [show (2^q*w)*3^(q+2)=2^q*(3^(q+2)*w) by ring,bridge,mul_add,mul_one,←mul_assoc]
      exact Nat.le_add_right _ _
    exact (not_lt_of_ge (bound.trans large)) cross

private theorem no_canonical_source_of_fuel {k q w p X : ℕ}
    (phase : 17+243*k=2^q*w) (bridge : 3^(q+2)*w=2^p*X+1)
    (pq : q+2≤p) (fuel : 2*q+8≤(source k).size) : ¬oorWitness (parent k) := by
  have hw : 0<w := by
    by_cases wzero : w=0
    · simp [wzero] at phase
    · omega
  intro proposed
  obtain ⟨j,hj,_,survives⟩ := proposed
  have source_eq : 615+576*j=source k := by unfold source parent at *; omega
  rw [source_eq] at survives
  let delta := p-(q+2)
  have power : 2^p=2^(q+2)*2^delta := by
    rw [←pow_add]
    congr 1
    dsimp [delta]
    omega
  have even_clock : shortcutStep^[q+2] (2^p*X)=2^delta*X := by
    rw [power,mul_assoc,even_tail]
  have orbit : shortcutStep^[2*q+8] (source k)=2^delta*X := by
    rw [show 2*q+8=q+2+(q+2+4) by omega,iterate_add_apply,
      iterate_add_apply (f := shortcutStep) (q+2) 4, source_prefix k q w phase,tower _ _ hw,bridge,Nat.add_sub_cancel,even_clock]
  have retained := survives (2*q+8) fuel
  rw [orbit] at retained
  have cLinear := source_linear k q w phase
  have bridge' : 27*(2^(q+2)*(2^delta*X)+1)=243*3^q*w := by
    rw [←mul_assoc,←power,←bridge,pow_add]
    ring
  have h33 : 3^q ≤ 2^q*2^q := by
    rw [←pow_add,←two_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have margin : 140 < 13*(2^q*w) := by rw [←phase]; omega
  have final_bound := Nat.mul_lt_mul_of_pos_right margin (show 0<(2:ℕ)^q by positivity)
  have growth := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 243 h33)
  rw [show 2^(q+2)=2^q*4 by rw [pow_add]; rfl] at bridge'
  have source_scaled : 27*(2^q*4*source k+1)+140*2^q=256*(2^q*2^q)*w+27 := by
    calc
      _ = (27*source k+35)*(4*2^q)+27 := by ring
      _ = _ := by rw [cLinear]; ring
  have cap : 256*(2^q*2^q)*w+27 ≤ 243*(2^q*2^q)*w+140*2^q := by
    calc
      _ = 27*(2^q*4*source k+1)+140*2^q := source_scaled.symm
      _ ≤ 27*(2^q*4*(2^delta*X)+1)+140*2^q := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 27
          (Nat.add_le_add_right (Nat.mul_le_mul_left (2^q*4) retained) 1)) _
      _ = 243*3^q*w+140*2^q := by rw [bridge']
      _ ≤ _ := Nat.add_le_add_right growth _
  nlinarith only [cap, final_bound]

/-- A long even tail forces the canonical source below its start before the fuel expires. -/
theorem no_long_canonical_source {k q w p X : ℕ} (hX : 0<X)
    (phase : 17+243*k=2^q*w) (bridge : 3^(q+2)*w=2^p*X+1)
    (wide : 3*q+11≤p) : ¬oorWitness (parent k) := by
  apply no_canonical_source_of_fuel phase bridge (by omega)
  apply source_fuel_of_cross phase bridge
  have factor : 3^(q+2) ≤ 2^(2*q+4) := by
    rw [show 2*q+4=2*(q+2) by omega,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have exponent : 2^(2*q+7)*3^(q+2) ≤ 2^q*2^p := by
    calc
      _ ≤ 2^(2*q+7)*2^(2*q+4) := Nat.mul_le_mul_left _ factor
      _ = 2^((2*q+7)+(2*q+4)) := (pow_add ..).symm
      _ ≤ 2^(q+p) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_add ..
  exact exponent.trans (Nat.le_mul_of_pos_right _ hX)


/-- When a terminal contact is close to −1 modulo a power of three, the even-run
 clock is divisible by a power of three as well. -/
theorem three_pow_dvd_clock {n X p : ℕ} (hx : 3^(n+1)∣X+1)
    (bridge : 3^(n+1)∣2^p*X+1) : 3^n∣p := by
  let R := ZMod (3^(n+1))
  have hx' : (X:R)+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hx
    exact_mod_cast h
  have hb : (2:R)^p*(X:R)+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 bridge
    exact_mod_cast h
  have hxneg : (X:R)= -1 := eq_neg_of_add_eq_zero_left hx'
  rw [hxneg,mul_neg,mul_one] at hb
  have base : (2:R)^p=1 := by
    linear_combination -hb
  have order : orderOf (4 : R)=3^n := by
    rw [show (4:R)=1+3 by ring]
    exact ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide : 3≠2) n
  rw [←order,orderOf_dvd_iff_pow_eq_one]
  calc
    (4:R)^p = ((2:R)^2)^p := by rw [show (2:R)^2=4 by ring]
    _ = ((2:R)^p)^2 := pow_right_comm ..
    _ = 1 := by rw [base,one_pow]

private theorem exponential_gt (s : ℕ) : 3*(s+2)+10<3^(s+3) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+3=s+3+1 by omega,pow_succ]
    omega

/-- A target close to −1 in the ternary coordinate cannot be reached by a smaller
 canonical source on the two-run path if its binary size is below the ternary clock bound. -/
theorem no_smaller_canonical_gate {H k q w p X : ℕ} (hH : 6≤H)
    (hp : 0<p) (small : parent k<X)
    (bound : 3*X.size+10<3^(H-1))
    (hX : 3^H∣X+1) (phase : 17+243*k=2^q*w)
    (bridge : 3^(q+2)*w=2^p*X+1) : ¬oorWitness (parent k) := by
  intro membership
  have posX : 0<X := by unfold parent at small; omega
  have hw : 0<w := by
    by_cases wzero : w=0
    · simp [wzero] at phase
    · omega
  have clock : p<3*q+11 := by
    by_contra bad
    exact (no_long_canonical_source posX phase bridge (by omega)) membership
  have div_bridge : 3^(q+2)∣2^p*X+1 := ⟨w,bridge.symm⟩
  have before : H<q+2 := by
    by_contra bad
    have hpower : 3^(q+2)∣3^H := pow_dvd_pow _ (by omega)
    have div := three_pow_dvd_clock (n:=q+1) (hpower.trans hX) div_bridge
    have big := Nat.le_of_dvd hp div
    by_cases qsmall : q≤1
    · have large_X : 728≤X := by
        have lo := Nat.le_of_dvd (by omega : 0<X+1) hX
        have pow_lo : 729≤3^H := by
          change (3:ℕ)^6≤3^H
          exact Nat.pow_le_pow_right (by decide) hH
        omega
      have pq : q+2≤p := by interval_cases q <;> norm_num at big ⊢ <;> omega
      have bFuel : 2*q+8≤(source k).size := by
        apply source_fuel_of_cross phase bridge
        interval_cases q
        · norm_num at big
          calc
            _ ≤ (2:ℕ)^0*2^3*728 := by decide
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) big)) large_X
        · norm_num at big
          calc
            _ ≤ (2:ℕ)^1*2^9*728 := by decide
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) big)) large_X
      exact no_canonical_source_of_fuel phase bridge pq bFuel membership
    · obtain ⟨s,h⟩ : ∃ s, q=s+2 := ⟨q-2,by omega⟩
      have lower := exponential_gt s
      rw [h,show s+2+1=s+3 by omega] at big
      rw [h] at clock
      omega
  have htop : q≤X.size := by
    by_contra high
    have hle : (2:ℕ)^(X.size+1)≤2^q := Nat.pow_le_pow_right (by decide) (by omega)
    have hfar : 2^(X.size+1)≤2^q*w := hle.trans (Nat.le_mul_of_pos_right _ hw)
    rw [pow_succ] at hfar
    have form : 27*parent k+2=16*(2^q*w) := by unfold parent; omega
    have height := Nat.lt_size_self X
    omega
  obtain ⟨j,hj⟩ : ∃ j, H=j+1 := ⟨H-1,by omega⟩
  have hpow : 3^(j+1)∣3^(q+2) := pow_dvd_pow _ (by omega)
  have div := three_pow_dvd_clock (n:=j) (by simpa [hj] using hX) (hpow.trans div_bridge)
  have large := Nat.le_of_dvd hp div
  rw [hj,Nat.add_sub_cancel] at bound
  omega

private theorem phase_coprime {k q w : ℕ} (phase : 17+243*k=2^q*w) : ¬3∣w := by
  intro divides
  have hit : 3∣2^q*w := dvd_mul_of_dvd_right divides _
  rw [←phase] at hit
  obtain ⟨r,hr⟩ := hit
  omega

/-- At the same odd-tower state, a profile contact without an even tail identifies
 the original parent rather than a smaller helper. -/
theorem no_distinct_zero_tail {k i q j u w : ℕ}
    (left : 17+243*k=2^q*w) (right : 17+243*i=2^j*u)
    (contact : 3^(q+2)*w=3^(j+2)*u) : k=i := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have wl := phase_coprime left
  have ur := phase_coprime right
  have wz : w≠0 := fun zero => wl (by simp [zero])
  have uz : u≠0 := fun zero => ur (by simp [zero])
  have h := congrArg (multiplicity (3:ℕ)) contact
  rw [Nat.multiplicity_mul (by positivity) wz,Nat.multiplicity_mul (by positivity) uz,
    Nat.multiplicity_prime_pow,Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd wl,multiplicity_eq_zero_of_not_dvd ur] at h
  have eqQ : q=j := by omega
  subst j
  have eqW : w=u := Nat.eq_of_mul_eq_mul_left (by positivity) contact
  rw [eqW] at left
  omega

#print axioms source_to_target
#print axioms upper_to_target
#print axioms no_long_canonical_source
#print axioms three_pow_dvd_clock
#print axioms no_smaller_canonical_gate
#print axioms no_distinct_zero_tail
end CollatzConjecture.Profile214TwoRunSource
