import Collatz.Community.Ledger.OddForkProjection

/- A shifted divisibility obstruction that persists through one halving.
   The second odd stretch and the length of the visitor are arbitrary. -/
namespace CollatzConjecture.OneHalvingBarrier
open Function FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Only the number of even departures is needed in the additive error. -/
theorem even_cap (f n : ℕ) :
    2^f * (shortcutStep^[f] n + 1) ≤
    3^shortcutOddCount f n * (n + 2^(f-shortcutOddCount f n)) := by
  induction f generalizing n with
  | zero => simp [shortcutOddCount]
  | succ f ih =>
    let k := shortcutOddCount f (shortcutStep n)
    have hk : k ≤ f := shortcutOddCount_le _ _
    rw [iterate_succ_apply,shortcutOddCount_succ_mod,pow_succ',mul_assoc]
    refine (Nat.mul_le_mul_left 2 (ih (shortcutStep n))).trans ?_
    change 2*(3^k*(shortcutStep n+2^(f-k))) ≤ 3^(k+n%2)*(n+2^(f+1-(k+n%2)))
    rw [mul_left_comm,pow_add,mul_assoc]
    apply Nat.mul_le_mul_left
    by_cases he : n%2=0
    · rw [he,add_zero,show f+1-k=f-k+1 by omega,pow_succ,shortcutStep,
        ite_eq_left (Nat.even_iff.mpr he),pow_zero,one_mul]
      omega
    · rw [show n%2=1 by omega,show f+1-(k+1)=f-k by omega,pow_one,
        shortcutStep,ite_eq_right (mt Nat.even_iff.mp he)]
      have : 0<2^(f-k) := by positivity
      omega

private theorem small {w : ℕ} (hw : w≤6) (p : ℕ) :
    shortcutStep^[p] w ≤ 6 ∨ shortcutStep^[p] w = 8 := by
  induction p with
  | zero => exact Or.inl (by simpa using show w ≤ 6 by omega)
  | succ p ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he <;> rw [Nat.even_iff] at he <;> omega

private theorem tiny {w : ℕ} (hw : w≤2) (p : ℕ) : shortcutStep^[p] w ≤ 2 := by
  induction p with
  | zero => exact hw
  | succ p ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he <;> rw [Nat.even_iff] at he <;> omega

/-- Project the visitor's cut to a small starting value. -/
theorem forbid {d n m p : ℕ} (hd : 3≤d) (hn : 3<n) (hm : m<n)
    (hdiv : shortcutSlope p m ∣ d*(n-3))
    (hl : d*(n+1) ≤ shortcutStep^[p] m + 3*d)
    (hu : shortcutStep^[p] m + 1 ≤ d*(n+4)) : False := by
  let A := shortcutSlope p m
  obtain ⟨u,hu'⟩ := hdiv
  change d*(n-3)=A*u at hu'
  have eq : d*(n+1)=A*u+4*d := by
    rw [← hu',show n+1=n-3+4 by omega,mul_add]; ring
  have eq' : d*(n+4)=A*u+7*d := by
    rw [← hu',show n+4=n-3+7 by omega,mul_add]; ring
  have ha : shortcutSlope p m*u ≤ shortcutStep^[p] m := by change A*u≤_; omega
  have h2 : 2^p*u ≤ m :=
    Nat.le_of_not_gt fun h => (not_lt_of_ge ha)
      ((shortcutIterate_lt_slope_mul_iff p m _).mpr h)
  let w := m-2^p*u
  have hw : w+2^p*u=m := Nat.sub_add_cancel h2
  obtain ⟨hs,hx⟩ := shortcutIterate_sub_pow_block p m u ha
  change shortcutSlope p w=A at hs
  change shortcutStep^[p] w=shortcutStep^[p] m-A*u at hx
  have hw3 : 3 ≤ w := by
    by_contra! hn'
    have := tiny (w:=w) (by omega) p
    omega
  have hv : 0<u := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hu'
    have : 0<d*(n-3) := Nat.mul_pos (by omega) (by omega)
    omega)
  have hA : d*2^p < A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=u)
    rw [mul_assoc,←hu']
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlow : d*w < shortcutStep^[p] w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^p)
    rw [← mul_assoc,mul_comm (2^p)]
    have hb := shortcutSlope_mul_le_shortcutIterate p w
    rw [hs] at hb
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hA (by omega)) hb
  have hw4 : w≤6 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [mul_comm d 7]
    omega
  have := small hw4 p
  have := Nat.mul_le_mul hd hw3
  omega

/-- The last k+1 steps from a fresh arrival have at most k-1 odds.
    The original endpoint is 2 mod 3, so the even entrance requires
    two consecutive halvings. -/
theorem fresh {k n K j m X : ℕ} (hk : 0<k) (hn : 3<n) (hd : 3^K ∣ n-3)
    (lo : 3^k*(n+1) ≤ 2^(k+1)*(X+1)) (hi : 2^(k+1)*(X+1) ≤ 3^k*(n+2))
    (hX : X%3=2) (hm : m<n) (hs : shortcutStep^[j] m=2*X) :
    k+K < shortcutOddCount (j+1) m := by
  have hj : k < j := by
    by_contra! h
    have ht := ceiling ((shortcutOddCount_le j m).trans h)
    rw [hs] at ht
    have h1 := ht.trans (Nat.mul_le_mul_left _ (show m+1≤n by omega))
    have h2 := Nat.pow_lt_pow_left (show (2:ℕ)<3 by decide) hk.ne'
    rw [pow_succ,mul_add (2^k*2),mul_one,mul_add (3^k),mul_one] at lo
    rw [mul_add,mul_one,←mul_assoc] at h1
    omega
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hj.le
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k] x=2*X := by unfold x; rw [← iterate_add_apply,←hp,hs]
  let c := shortcutOddCount k x
  have hc : c<k := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    subst k
    unfold c
    rw [shortcutOddCount_succ_last]
    rw [iterate_succ_apply',shortcutStep] at hx
    have := shortcutOddCount_le i x
    split_ifs at hx with he <;> rw [Nat.even_iff] at he <;> omega
  have hc' : shortcutOddCount (k+1) x=c := by rw [shortcutOddCount_succ_last,hx]; unfold c; omega
  have ht : shortcutStep^[k+1] x=X := by rw [iterate_succ_apply',hx,shortcutStep_two_mul]
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  obtain ⟨lb,ub⟩ := shortcutIterate_add_one_bounds (k+1) x
  rw [shortcutSlope_eq_three_pow,hc',ht] at lb ub
  have hlow : d*(n+1) ≤ x+3*d := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod,mul_add (3^c),mul_left_comm (3^c) 3,hprod,mul_comm 3 (3^k)]
    rw [pow_succ 3] at ub
    exact lo.trans ub
  have hu : x+1 ≤ d*(n+2) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lb.trans hi
  by_contra! h
  have hct : shortcutOddCount p m+c ≤ k+K := by
    rw [hp,add_comm k p,add_assoc,shortcutOddCount_iterate_add] at h
    exact hc' ▸ h
  have hdiv : shortcutSlope p m ∣ d*(n-3) := by
    rw [shortcutSlope_eq_three_pow]
    refine (pow_dvd_pow 3 (show shortcutOddCount p m≤k-c+K by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left d hd
  exact forbid hd3 hn hm hdiv hlow (hu.trans (Nat.mul_le_mul_left d (by omega)))

private theorem odd_image {z : ℕ} (hz : z%2=1) : shortcutStep z%3=2 := by
  rw [shortcutStep_of_mod_two_eq_one hz]
  omega

/-- Any surviving prefix containing at most one even departure.
    Count all arrivals, including the ones that met at an earlier visit. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+1)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero =>
    rw [iterate_zero_apply] at hs
    exact False.elim ((not_le_of_gt hlt) (triple hs hn3))
  | succ f ih =>
    by_cases hfull : shortcutOddCount (f+1) n=f+1
    · have hmod : 2^(f+1) ∣ n+1 :=
        ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right (f+1)).dvd_of_dvd_mul_left
          ⟨_,(full hfull).symm⟩
      rw [hfull]
      exact OddForkProjection.shifted hmod (Or.inl rfl) hn hk hd hm hlt hs
    have hcf : shortcutOddCount (f+1) n=f := by have := shortcutOddCount_le (f+1) n; omega
    have hcf' := shortcutOddCount_succ_last f n
    have hpre : f ≤ shortcutOddCount f n+1 := by omega
    obtain ⟨l,rfl,he⟩ := peel hs (hlt.trans (hsafe _ (by omega) le_rfl))
    have common (hc : shortcutStep^[l] m=shortcutStep^[f] n) :
        shortcutOddCount (f+1) n + K < shortcutOddCount (l+1) m := by
      have := ih hpre (fun i hi hil => hsafe i hi (by omega)) hc
      rw [shortcutOddCount_succ_last l,hc]
      omega
    by_cases ho : shortcutStep^[f] n%2=1
    · rcases he with he|he
      · have lo := (shortcutIterate_add_one_bounds (f+1) n).1
        have hi := even_cap (f+1) n
        rw [shortcutSlope_eq_three_pow,hcf] at lo
        rw [hcf,show f+1-f=1 by omega,pow_one] at hi
        have hx : shortcutStep^[f+1] n%3=2 := by rw [iterate_succ_apply']; exact odd_image ho
        rw [hcf]
        exact fresh (by omega) hn hd lo hi hx hlt he
      · apply common
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho] at he
        omega
    · have hres : shortcutStep^[f] n%3≠1 := by
        cases f with
        | zero => rw [iterate_zero_apply]; omega
        | succ t =>
          have := shortcutOddCount_succ_last t n
          have := shortcutOddCount_le t n
          rw [iterate_succ_apply',odd_image (show shortcutStep^[t] n%2=1 by omega)]
          decide
      rw [iterate_succ_apply',shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))] at he
      exact common (by omega)

#print axioms even_cap
#print axioms fresh
#print axioms all_visits
end CollatzConjecture.OneHalvingBarrier
