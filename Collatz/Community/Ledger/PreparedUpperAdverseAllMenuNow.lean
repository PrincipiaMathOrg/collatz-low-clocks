import Collatz.Community.Ledger.PreparedUpperNegativeCarryNow
import Collatz.Community.Ledger.PreparedUpperDeepConditioningNow
import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedUpperAdverseAllMenuNow
open Function
open PreparedUpperNegativeCarryNow (zCarry)
open PreparedPureUpperSharpNow (U)
open PureUpperMersenneEntry (b)
open private exact_carry from Collatz.Community.Ledger.PreparedUpperNegativeCarryNow
open private pow_mod_eight step_three from Collatz.Community.Ledger.PreparedPureUpperSharpNow
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

private theorem above_one (n x Q c : ℕ) (hc : Q<c) :
    2^n*Q < zCarry n x Q c := by
  induction n generalizing x Q c with
  | zero => simpa [zCarry] using hc
  | succ n ih =>
    rw [zCarry,pow_succ]
    by_cases hx : x%2=0
    · simp only [hx,ite_true]
      simpa only [mul_assoc] using ih (shortcutStep x) (2*Q) (c+Q) (by omega)
    · simp only [hx,ite_false]
      simpa only [mul_assoc] using ih (shortcutStep x) (2*Q) (3*c) (by omega)

private theorem above_three_quarters (n x Q c : ℕ) (hc : 3*Q<4*c)
    (ho : 1 ≤ shortcutOddCount n x) :
    2^n*Q < zCarry n x Q c := by
  induction n generalizing x Q c with
  | zero => simp [shortcutOddCount] at ho
  | succ n ih =>
    rw [zCarry,pow_succ]
    rw [shortcutOddCount_succ_mod] at ho
    by_cases hx : x%2=0
    · simp only [hx,ite_true]
      rw [hx,add_zero] at ho
      simpa only [mul_assoc] using ih (shortcutStep x) (2*Q) (c+Q) (by omega) ho
    · simp only [hx,ite_false]
      simpa only [mul_assoc] using above_one n (shortcutStep x) (2*Q) (3*c) (by omega)

private theorem above_half (n x Q c : ℕ) (hc : Q<2*c)
    (ho : 2 ≤ shortcutOddCount n x) :
    2^n*Q < zCarry n x Q c := by
  induction n generalizing x Q c with
  | zero => simp [shortcutOddCount] at ho
  | succ n ih =>
    rw [zCarry,pow_succ]
    rw [shortcutOddCount_succ_mod] at ho
    by_cases hx : x%2=0
    · simp only [hx,ite_true]
      rw [hx,add_zero] at ho
      simpa only [mul_assoc] using ih (shortcutStep x) (2*Q) (c+Q) (by omega) ho
    · simp only [hx,ite_false]
      have h1 : x%2=1 := by omega
      rw [h1] at ho
      simpa only [mul_assoc] using above_three_quarters n (shortcutStep x) (2*Q) (3*c) (by omega) (by omega)

/-- Every count-matched Mersenne trajectory has positive signed carry in
the adverse all-even target. This includes large negative exponent offsets. -/
theorem count_matched_no_hit (K x s z : ℕ) (hK : 0<K) (hx : x%2=0)
    (hscale : 3^s*(x+1)=2^K*z+49)
    (ho : shortcutOddCount K x=s) : shortcutStep^[K] x≠z := by
  intro hit
  have hc := exact_carry K x (3^s) (2^K*z) 49 hscale
  rw [ho,hit] at hc
  have heq : zCarry K x (3^s) 49=2^K*3^s := by nlinarith only [hc]
  have hp : 2^K*3^s < zCarry K x (3^s) 49 := by
    by_cases hs : s≤3
    · have hq := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) hs
      exact above_one K x (3^s) 49 (by norm_num at hq;omega)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
      rw [shortcutOddCount_succ_mod,hx,add_zero] at ho
      rw [zCarry,hx,pow_succ]
      simp only [ite_true]
      simpa only [mul_assoc] using above_half k (shortcutStep x) (2*3^s) (49+3^s) (by omega) (by omega)
  omega

/-- An exact all-even suffix condition on the first prepared orbit
fixes both its clock-K endpoint and its total leading exponent. -/
theorem all_even_upper (t K z : ℕ) (hK : 3≤K)
    (hz : (3:ℕ)^(b t+1)=49+2^K*z) :
    shortcutStep^[K] (U t)=z ∧ shortcutOddCount K (U t)=1 := by
  have hb : b t%2=1 := by unfold b;omega
  have hp : (3:ℕ)^(b t)%8=3 := pow_mod_eight (b t) hb
  have hlo : 19≤(3:ℕ)^(b t) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b t by unfold b;omega)
    omega
  let k := ((3:ℕ)^(b t)-19)/8
  have hk : (3:ℕ)^(b t)=8*k+19 := by dsimp [k];omega
  have hu : U t=8*k+2 := by unfold U;omega
  have hc3 : shortcutOddCount 3 (U t)=1 := by
    rw [hu]
    have e1 : shortcutStep (8*k+2)=4*k+1 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
    have e2 : shortcutStep (4*k+1)=6*k+2 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
    have e3 : shortcutStep (6*k+2)=3*k+1 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
    change shortcutOddCount (2+1) (8*k+2)=1
    rw [shortcutOddCount_succ_mod,e1]
    change shortcutOddCount (1+1) (4*k+1)+(8*k+2)%2=1
    rw [shortcutOddCount_succ_mod,e2]
    change shortcutOddCount (0+1) (6*k+2)+(4*k+1)%2+(8*k+2)%2=1
    rw [shortcutOddCount_succ_mod,e3]
    simp only [shortcutOddCount] <;> omega
  let m := K-3
  have hm : K=3+m := by dsimp [m];omega
  have hs : (2:ℕ)^K=8*2^m := by rw [hm,pow_add];norm_num
  have hv : 3*k+1=2^m*z := by
    rw [pow_succ,hk,hs] at hz
    nlinarith only [hz]
  have h3 : shortcutStep^[3] (U t)=2^m*z := by rw [hu,step_three,hv]
  constructor
  · rw [show K=m+3 by omega,iterate_add_apply,h3,shortcutIterate_two_pow_mul]
  · rw [hm,shortcutOddCount_iterate_add,hc3,h3,shortcutOddCount_two_pow_mul,add_zero]

/-- On any grade of adequate headroom with the all-even prepared suffix,
no Mersenne input (of any positive exponent) meets the upper input
at any two independent clocks up to K. -/
theorem no_capped_menu (t K z h I J : ℕ) (hK : 3≤K) (ht : K≤t) (hh : 1≤h)
    (hz : (3:ℕ)^(b t+1)=49+2^K*z) (hI : I≤K) (hJ : J≤K) :
    shortcutStep^[I] (U t) ≠ shortcutStep^[J] (3^h-1) := by
  intro hit
  obtain ⟨hU,hcount⟩ := all_even_upper t K z hK hz
  have hm : max I J ≤ K := max_le hI hJ
  have hs := PreparedMersenneClockSync.pure_upper t h I J (by omega) hit
  have heq : I=J := hs.1
  have hp : shortcutStep^[K] (U t)=shortcutStep^[K] (3^h-1) := by
    have hk : K=(K-J)+J := by omega
    rw [heq] at hit
    calc
      _ = shortcutStep^[K-J] (shortcutStep^[J] (U t)) := by rw [←iterate_add_apply, ←hk]
      _ = shortcutStep^[K-J] (shortcutStep^[J] (3^h-1)) := by rw [hit]
      _ = _ := by rw [←iterate_add_apply, ←hk]
  have hpad := PreparedMersenneClockSync.pure_upper t h K K (by omega) hp
  have hcounts : b t+1=h+shortcutOddCount K (3^h-1) := by
    have hcount' : shortcutOddCount K (3^(517+42*t)-17)=1 := hcount
    have h := hpad.2.1
    rw [hcount'] at h
    exact h
  let s := shortcutOddCount K (3^h-1)
  have hbs : b t+1=h+s := hcounts
  have hscale : (3:ℕ)^s*((3^h-1)+1)=2^K*z+49 := by
    have hpos : 0<(3:ℕ)^h := by positivity
    rw [show (3:ℕ)^h-1+1=3^h by omega,←pow_add]
    rw [show s+h=b t+1 by omega,hz]
    omega
  have hx : ((3:ℕ)^h-1)%2=0 := by
    have hodd : (3:ℕ)^h%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    omega
  exact count_matched_no_hit K (3^h-1) s z (by omega) hx hscale rfl (hp.symm.trans hU)

/-- For every p, a residue modulo 2^(2p+6) excludes the entire prepared
Mersenne family at its corresponding odd cap, uniformly over odd strides. -/
theorem adverse_all_menu (p : ℕ) :
    ∃ r : ℕ, r<2^(2*p+6) ∧ ∀ N : ℕ, N%2=1 →
    ∀ i h I J : ℕ, (3+(2*p+6))≤r+2^(2*p+6)*N*i → 1≤h →
    I≤3+(2*p+6) → J≤3+(2*p+6) →
    shortcutStep^[I] (U (r+2^(2*p+6)*N*i)) ≠ shortcutStep^[J] (3^h-1) := by
  obtain ⟨r,hr,hlift⟩ := PreparedUpperDeepConditioningNow.lifted_upper_prefix p
  refine ⟨r,hr,?_⟩
  intro N hN i h I J ht hh hI hJ
  obtain ⟨F,_,hFR⟩ := hlift N hN
  let t := r+2^(2*p+6)*N*i
  let K := 3+(2*p+6)
  let z := shortcutStep^[K] (U t)
  have hf : (z:ℤ)=F i := (hFR i).1
  have hz : (3:ℤ)^(b t+1)=49+2^K*(z:ℤ) := by rw [hf];exact (hFR i).2.2
  have hn : (3:ℕ)^(b t+1)=49+2^K*z := by exact_mod_cast hz
  exact no_capped_menu t K z h I J (by dsimp [K];omega) ht hh hn hI hJ

#print axioms count_matched_no_hit
#print axioms all_even_upper
#print axioms no_capped_menu
#print axioms adverse_all_menu
end CollatzConjecture.PreparedUpperAdverseAllMenuNow
