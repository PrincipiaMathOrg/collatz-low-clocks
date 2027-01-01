import Collatz.Community.Ledger.DoubleExitBarrier

/- An inverse residue can reserve two of the even departures until
   at least p odd ones have elapsed. This improves the additive error
   for any number of intervening even departures. -/
namespace CollatzConjecture.ReservedHalvings
open Function DoubleExitBarrier OneHalvingBarrier FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- With only two halvings available, the first c-b steps are odd. -/
theorem initial {b v Y j x : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+2=j) :
    2^(shortcutOddCount j x-b) ∣ x+1 := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    rw [shortcutOddCount_succ_mod] at hc ⊢
    rw [iterate_succ_apply] at hs
    by_cases ht : shortcutOddCount j (shortcutStep x)+x%2≤b
    · rw [Nat.sub_eq_zero_of_le ht,pow_zero];simp
    have ho : x%2=1 := by
      by_contra! h
      have := need_two hy hv hs (by omega)
      omega
    obtain ⟨u,hu⟩ := ih hs (by omega)
    have heq : 3*(x+1)=2*(shortcutStep x+1) := by
      rw [shortcutStep_of_mod_two_eq_one ho];omega
    rw [ho,show shortcutOddCount j (shortcutStep x)+1-b=shortcutOddCount j (shortcutStep x)-b+1 by omega]
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [heq,hu,←mul_assoc,←pow_succ']
    exact dvd_mul_right _ _

/-- Bound the additive term by 2^t times (1+3*(2/3)^p), where
    t is the number of halvings in excess of the reserved pair. -/
theorem cap {b v Y j x p t : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+t+2=j)
    (hp : p+b≤ shortcutOddCount j x) :
    3^p*(2^j*(Y+1)) ≤ 3^shortcutOddCount j x*(3^p*x+2^t*(3^p+3*2^p)) := by
  induction j generalizing x p t with
  | zero => omega
  | succ j ih =>
    cases p with
    | zero =>
      have hh := even_cap (j+1) x
      rw [hs,show j+1-shortcutOddCount (j+1) x=t+2 by omega,pow_add _ t] at hh
      simpa [show (2:ℕ)^2=4 by rfl] using hh
    | succ p =>
      rw [iterate_succ_apply] at hs
      rw [shortcutOddCount_succ_mod] at hc hp ⊢
      let c := shortcutOddCount j (shortcutStep x)
      by_cases hx : x%2=0
      · have hh := need_two hy hv hs (by omega)
        obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
        have hb := ih (p:=p+1) (t:=u) hs (by omega) (by omega)
        have he : x=2*shortcutStep x := by rw [shortcutStep_of_mod_two_eq_zero hx];omega
        rw [hx,add_zero,pow_succ (2:ℕ) j,pow_succ (2:ℕ) u]
        change _ ≤ 3^c*_
        have hmul := congrArg (fun z => 3^c*(3^(p+1)*z)) he
        change 3^(p+1)*(2^j*(Y+1)) ≤ 3^c*_ at hb
        linarith only [hb,hmul]
      · have ho : x%2=1 := by omega
        have hb := ih (p:=p) (t:=t) hs (by omega) (by omega)
        have he : 2*shortcutStep x=3*x+1 := by rw [shortcutStep_of_mod_two_eq_one ho];omega
        have hmul := congrArg (fun z => 3^c*(3^p*z)) he
        have hpos := Nat.mul_le_mul_left (3^c*3^p) (show 1≤2^t by exact Nat.one_le_pow _ _ (by decide))
        rw [ho,pow_succ (2:ℕ) j,pow_succ (2:ℕ) p,pow_succ (3:ℕ) p,pow_succ]
        change _ ≤ 3^c*3*_
        change 3^p*(2^j*(Y+1)) ≤ 3^c*_ at hb
        linarith only [hb,hmul,hpos]

theorem five {b v Y j x t : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+t+2=j)
    (hp : b+5≤ shortcutOddCount j x) :
    5*(2^j*(Y+1)) ≤ 3^shortcutOddCount j x*(5*x+7*2^t) := by
  have h := cap (p:=5) hy hv hs hc (by omega)
  rw [show (3:ℕ)^5=243 by rfl,show (2:ℕ)^5=32 by rfl] at h
  linarith only [h,Nat.zero_le (3^shortcutOddCount j x*2^t)]

#print axioms initial
#print axioms cap
#print axioms five
end CollatzConjecture.ReservedHalvings
