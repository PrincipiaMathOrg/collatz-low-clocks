import Collatz.Community.Ledger.WalletClockPaddingTickets
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.WalletIndependentClocks
open WalletClockPaddingCore (T)
set_option maxHeartbeats 650000

private theorem coeff (d n : ℕ) : Odd (shortcutSlope d n) :=by
  rw [shortcutSlope_eq_three_pow];exact (by decide : Odd 3).pow
private theorem cap (d n : ℕ) : shortcutSlope d n ≤ 3^d :=by
  rw [shortcutSlope_eq_three_pow];exact Nat.pow_le_pow_right (by decide) (shortcutOddCount_le ..)
theorem affine (s x : ℕ) : ∃ u,u<4^s ∧ 2^s*T^[s] x=shortcutSlope s x*x+u :=by
  induction s generalizing x with
  | zero=>exact ⟨0,by decide,by simp [shortcutSlope]⟩
  | succ s ih=>
    obtain ⟨u,ub,eq⟩:=ih (T x)
    by_cases h : Even x
    · have he : 2*T x=x :=by unfold T shortcutStep;rw [ite_eq_left h];rw [Nat.even_iff] at h;omega
      refine ⟨2*u,by rw [pow_succ];omega,?_⟩
      rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_left h,one_mul]
      calc 2 * 2^s * T^[s] (T x) = 2*(shortcutSlope s (T x)*T x+u) :=by rw [←eq];ring
           _ = shortcutSlope s (T x)*x+2*u :=by
             calc _ = shortcutSlope s (T x)*(2*T x)+2*u :=by ring
                  _ = _ :=by rw [he]
    · have he : 2*T x=3*x+1 :=by unfold T shortcutStep;rw [ite_eq_right h];rw [Nat.even_iff] at h;omega
      have sc : shortcutSlope s (T x) ≤ 4^s :=(cap ..).trans (Nat.pow_le_pow_left (by decide) _)
      refine ⟨shortcutSlope s (T x)+2*u,by rw [pow_succ];omega,?_⟩
      rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_right h]
      calc 2 * 2^s * T^[s] (T x) = 2*(shortcutSlope s (T x)*T x+u) :=by rw [←eq];ring
           _ = 3*shortcutSlope s (T x)*x+(shortcutSlope s (T x)+2*u) :=by
             calc _ = shortcutSlope s (T x)*(2*T x)+2*u :=by ring
                  _ = _ :=by rw [he];ring

theorem early (b f n i : ℕ) (le : i ≤ n) :
    T^[i] (b+f*2^n)=T^[i] b+2^(n-i)*(shortcutSlope i b*f) :=by
  have pw : 2^n=2^i*2^(n-i) :=by rw [←pow_add,show i+(n-i)=n by omega]
  rw [show f*2^n=2^i*(f*2^(n-i)) by rw [pw];ring,shortcutIterate_add_pow];ring

theorem odd_cycles {c : ℕ} (hc : c=1 ∨ c=2) (k : ℕ) : shortcutOddCount (2*k) c=k :=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega,shortcutOddCount_add,WalletClockPaddingCore.cycle c hc,ih]
    rcases hc with rfl|rfl <;> rfl

private theorem late_dvd {b i E : ℕ} (hc : T^[200] b=1 ∨ T^[200] b=2)
    (big : 200+2*E ≤ i) : 3^E ∣ shortcutSlope i b :=by
  rw [shortcutSlope_eq_three_pow]
  apply Nat.pow_dvd_pow
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le big
  rw [shortcutOddCount_add,shortcutOddCount_add,odd_cycles hc];omega

private theorem exponent {a b i j : ℕ} (oa : Odd a) (ob : Odd b)
    (eq : 2^i*a=2^j*b) : i=j :=by
  have side {x y u v : ℕ} (less : u<v) (ox : Odd x) (h : 2^u*x=2^v*y) : False :=by
    obtain ⟨d,rd⟩:=Nat.exists_eq_add_of_le (show u+1 ≤ v by omega)
    rw [rd,show u+1+d=u+(1+d) by omega,pow_add,Nat.mul_assoc] at h
    have bad:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) h
    have ev : Even (2^(1+d)*y) :=⟨2^d*y,by rw [pow_add];ring⟩
    exact (Nat.not_even_iff_odd.mpr ox) (bad ▸ ev)
  exact Nat.le_antisymm (le_of_not_gt (fun h=>side h ob eq.symm)) (le_of_not_gt (fun h=>side h oa eq))

def Lim (P C : ℕ) :=2^P*(3^P*C+4^P)+1
structure Code (P n i y E : ℕ) where
  residue : ℕ
  factor : ℕ
  small : residue<3^E
  odd : Odd factor
  div : 3^E∣factor
  eqn : 2^P*y=residue+2^(n+P-i)*factor

theorem recover {P n i j x y E : ℕ} (li : i ≤ n+P) (lj : j ≤ n+P)
    (a : Code P n i x E) (b : Code P n j y E) (eq : x=y) : i=j :=by
  have e:=a.eqn.symm.trans ((congrArg (fun z=>2^P*z) eq).trans b.eqn)
  obtain ⟨u,hu⟩:=a.div;obtain ⟨v,hv⟩:=b.div
  have rr:=congrArg (fun z=>z%(3^E)) e
  rw [hu,hv,show 2^(n+P-i)*(3^E*u)=3^E*(2^(n+P-i)*u) by ring,
    show 2^(n+P-j)*(3^E*v)=3^E*(2^(n+P-j)*v) by ring,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.small,Nat.mod_eq_of_lt b.small] at rr
  rw [rr] at e
  have h:=exponent a.odd b.odd (Nat.add_left_cancel e)
  omega

theorem code_of {b f C n P i E : ℕ} (of' : Odd f)
    (bounded : ∀ l,T^[l] b ≤ C) (hc : T^[200] b=1 ∨ T^[200] b=2)
    (bound : 2^P*(3^P*C+4^P)<3^E)
    (nd : 200+2*E ≤ n) (il : 200+2*E ≤ i) (iu : i ≤ n+P) :
    Nonempty (Code P n i (T^[i] (b+f*2^n)) E) :=by
  by_cases h : i ≤ n
  · refine ⟨⟨2^P*T^[i] b,shortcutSlope i b*f,?_,(coeff ..).mul of',
        dvd_mul_of_dvd_left (late_dvd hc il) _,?_⟩⟩
    · apply lt_of_le_of_lt _ bound
      apply Nat.mul_le_mul_left
      calc T^[i] b  ≤  C :=bounded i
           _ ≤ 3^P*C+4^P :=(Nat.le_mul_of_pos_left C (by positivity : 0<3^P)).trans (Nat.le_add_right _ _)
    · rw [early _ _ _ _ h,show n+P-i=P+(n-i) by omega,pow_add];ring
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have sp : s ≤ P :=by omega
    let x:=T^[n] (b+f*2^n)
    obtain ⟨u,ub,eq⟩:=affine s x
    have on : x=T^[n] b+shortcutSlope n b*f :=by dsimp [x];simpa using early b f n n le_rfl
    let K:=shortcutSlope s x
    have sc : K ≤ 3^P :=(cap ..).trans (Nat.pow_le_pow_right (by decide) sp)
    have ou : u ≤ 4^P :=ub.le.trans (Nat.pow_le_pow_right (by decide) sp)
    have ps : 2^P=2^(P-s)*2^s :=by rw [←pow_add,show P-s+s=P by omega]
    refine ⟨⟨2^(P-s)*(K*T^[n] b+u),K*(shortcutSlope n b*f),?_,
      (coeff ..).mul ((coeff ..).mul of'),dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (late_dvd hc nd) _) _,?_⟩⟩
    · apply lt_of_le_of_lt _ bound
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : P-s ≤ P))
        (Nat.add_le_add (Nat.mul_le_mul sc (bounded n)) ou)
    · rw [Nat.add_comm n s,Function.iterate_add_apply]
      change 2^P*T^[s] x=_
      rw [ps,Nat.mul_assoc,eq,←show K=shortcutSlope s x from rfl]
      rw [show n+P-(s+n)=P-s by omega,on];ring

theorem code {b f C n P i : ℕ} (of' : Odd f)
    (bounded : ∀ l,T^[l] b ≤ C) (hc : T^[200] b=1 ∨ T^[200] b=2)
    (nd : 200+2*Lim P C ≤ n) (il : 200+2*Lim P C ≤ i) (iu : i ≤ n+P) :
    Nonempty (Code P n i (T^[i] (b+f*2^n)) (Lim P C)) :=by
  let E:=Lim P C
  have bound : 2^P*(3^P*C+4^P)<3^E :=by
    have inc : E<3^E :=(Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _)
    dsimp [E,Lim] at *;omega
  exact code_of of' bounded hc bound nd il iu

#print axioms recover
#print axioms code
end CollatzConjecture.WalletIndependentClocks
