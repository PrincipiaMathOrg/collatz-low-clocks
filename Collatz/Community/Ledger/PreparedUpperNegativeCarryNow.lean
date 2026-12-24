import Collatz.Community.Ledger.ShortcutBasics
namespace CollatzConjecture.PreparedUpperNegativeCarryNow
open Function
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-- Numerator of shifted affine carry, at scaled denominator 2^n Q. -/
def zCarry : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | n+1, x,Q,c =>
    zCarry n (shortcutStep x) (2*Q) (if x%2=0 then c+Q else 3*c)

private theorem exact_carry (n x Q A c : ℕ) (h : Q*(x+1)=A+c) :
    2^n*Q*(shortcutStep^[n] x+1)=3^shortcutOddCount n x*A+zCarry n x Q c := by
  induction n generalizing x Q A c with
  | zero => simpa [shortcutOddCount,zCarry] using h
  | succ n ih =>
    rw [iterate_succ_apply,shortcutOddCount_succ_mod,zCarry]
    by_cases hx : x%2=0
    · have hs := two_mul_shortcutStep_of_mod_two_eq_zero hx
      have hh : (2*Q)*(shortcutStep x+1)=A+(c+Q) := by
        nlinarith only [congrArg (fun k : ℕ => Q*k) hs,h]
      have hi := ih (shortcutStep x) (2*Q) A (c+Q) hh
      simp only [hx,if_true,add_zero] at ⊢
      rw [pow_succ]
      calc
        _ = 2^n*(2*Q)*(shortcutStep^[n] (shortcutStep x)+1) := by ring
        _ = _ := hi
    · have h1 : x%2=1 := by omega
      have hs := two_mul_shortcutStep_of_mod_two_eq_one h1
      have hh : (2*Q)*(shortcutStep x+1)=3*A+3*c := by
        nlinarith only [congrArg (fun k : ℕ => Q*k) hs,h]
      have hi := ih (shortcutStep x) (2*Q) (3*A) (3*c) hh
      simp only [h1,Nat.one_ne_zero,ite_false] at ⊢
      rw [pow_succ,pow_succ]
      calc
        _ = 2^n*(2*Q)*(shortcutStep^[n] (shortcutStep x)+1) := by ring
        _ = _ := by rw [hi];ring

private theorem lower_carry (n x Q c : ℕ) :
    3^shortcutOddCount n x*c ≤ zCarry n x Q c := by
  induction n generalizing x Q c with
  | zero => simp [shortcutOddCount,zCarry]
  | succ n ih =>
    rw [shortcutOddCount_succ_mod,zCarry]
    by_cases hx : x%2=0
    · simp only [hx,if_true,add_zero]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (ih _ _ _)
    · have h1 : x%2=1 := by omega
      simp only [hx,if_false,h1,pow_succ]
      rw [Nat.mul_assoc]
      exact ih _ _ _

private theorem upper_carry (n x Q c : ℕ) (hc : Q≤c) :
    zCarry n x Q c ≤ 3^shortcutOddCount n x*2^(n-shortcutOddCount n x)*c := by
  induction n generalizing x Q c with
  | zero => simp [shortcutOddCount,zCarry]
  | succ n ih =>
    rw [shortcutOddCount_succ_mod,zCarry]
    let o := shortcutOddCount n (shortcutStep x)
    have ho : o≤n := shortcutOddCount_le _ _
    by_cases hx : x%2=0
    · simp only [hx,if_true,add_zero]
      change zCarry n (shortcutStep x) (2*Q) (c+Q) ≤ 3^o*2^(n+1-o)*c
      have hi := ih (shortcutStep x) (2*Q) (c+Q) (by omega)
      calc
        _ ≤ 3^o*2^(n-o)*(c+Q) := hi
        _ ≤ 3^o*2^(n-o)*(2*c) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [show n+1-o=n-o+1 by omega,pow_succ];ring
    · have h1 : x%2=1 := by omega
      simp only [hx,if_false,h1]
      change zCarry n (shortcutStep x) (2*Q) (3*c) ≤ 3^(o+1)*2^(n+1-(o+1))*c
      have hi := ih (shortcutStep x) (2*Q) (3*c) (by omega)
      calc
        _ ≤ 3^o*2^(n-o)*(3*c) := hi
        _ = _ := by rw [show n+1-(o+1)=n-o by omega,pow_succ];ring

private theorem first_even_strict (K x Q c : ℕ) (hK : 0<K) (hx : x%2=0) (hc : 0<c) :
    3^shortcutOddCount K x*Q < zCarry K x Q c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  rw [shortcutOddCount_succ_mod,zCarry]
  simp only [hx,if_true,add_zero]
  exact (Nat.mul_lt_mul_of_pos_left (show Q<c+Q by omega) (by positivity)).trans_le
    (lower_carry _ _ _ _)

/-- A count-matched negative-offset contact beyond the lifted prefix
must obey the strict integer exponential wedge. No rational arithmetic
or assumption about convergence is required. -/
theorem large_negative_carry (x F L H s : ℕ) (hK : 0<L+H)
    (hx : x%2=0) (hscale : 3^s*(x+1)=2^L*F+49)
    (hit : shortcutStep^[L+H] x=shortcutStep^[H] F)
    (hcount : shortcutOddCount (L+H) x=s+shortcutOddCount H F) :
    (3:ℕ)^s<2^(L+H-shortcutOddCount H F) := by
  let u := shortcutOddCount H F
  let Q := (3:ℕ)^s
  let cR := zCarry (L+H) x Q 49
  let cU := zCarry H F 1 1
  have hR := exact_carry (L+H) x Q (2^L*F) 49 hscale
  have hU := exact_carry H F 1 F 1 (by simp)
  change 2^(L+H)*Q*(shortcutStep^[L+H] x+1)=3^shortcutOddCount (L+H) x*(2^L*F)+cR at hR
  change 2^H*1*(shortcutStep^[H] F+1)=3^u*F+cU at hU
  rw [hit,hcount,pow_add,pow_add] at hR
  have he : cR=2^L*Q*cU := by
    have hh := congrArg (fun a : ℕ => 2^L*Q*a) hU
    dsimp [Q] at hR hh ⊢
    nlinarith only [hR,hh]
  have hlo := first_even_strict (L+H) x Q 49 hK hx (by decide)
  change 3^shortcutOddCount (L+H) x*Q<cR at hlo
  rw [hcount,pow_add,he] at hlo
  have hup := upper_carry H F 1 1 le_rfl
  change cU≤3^u*2^(H-u)*1 at hup
  rw [mul_one] at hup
  have hh := hlo.trans_le (Nat.mul_le_mul_left (2^L*Q) hup)
  have hu : u≤H := shortcutOddCount_le _ _
  have hp : (2:ℕ)^L*Q*(3^u*2^(H-u))=(3^u*Q)*2^(L+H-u) := by
    rw [show L+H-u=L+(H-u) by omega,pow_add]
    ring
  rw [hp,show (3:ℕ)^s*3^u*Q=(3^u*Q)*3^s by ring] at hh
  exact (Nat.lt_of_mul_lt_mul_left hh)
#print axioms large_negative_carry
end CollatzConjecture.PreparedUpperNegativeCarryNow
