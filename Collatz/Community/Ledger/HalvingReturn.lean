import Collatz.Community.Ledger.CommonContinuation
import Collatz.Community.Ledger.ShortcutBasics

/- A terminal halving block lets us copy an arbitrary mixed segment.
   The copied segment need not begin at the original starting input,
   and its odd steps need not be consecutive. -/
namespace CollatzConjecture.HalvingReturn
open Function CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Dropping a multiple of the ternary slope at the endpoint moves
    the input down by the same multiple of the dyadic denominator. -/
theorem pull {u h y t : ℕ} (hy : 0< y)
    (he : shortcutStep^[h] u = y + shortcutSlope h u*t) :
    ∃ m, 0< m ∧ m+2^h*t=u ∧ shortcutStep^[h] m=y ∧
      shortcutOddCount h m=shortcutOddCount h u := by
  have hb : shortcutSlope h u*t ≤ shortcutStep^[h] u := by omega
  have hl : 2^h*t ≤ u := Nat.le_of_not_gt fun e =>
    (not_lt_of_ge hb) ((shortcutIterate_lt_slope_mul_iff h u t).mpr e)
  obtain ⟨ha,hx⟩ := shortcutIterate_sub_pow_block h u t hb
  rw [he,Nat.add_sub_cancel] at hx
  refine ⟨_,?_,Nat.sub_add_cancel hl,hx,?_⟩
  · by_contra! hz
    rw [show u-2^h*t=0 by omega,shortcutIterate_zero] at hx
    omega
  · rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at ha
    exact Nat.pow_right_injective (by decide : 2≤3) ha

/-- Copy the h steps at a reduced input. The final d halvings disappear.
    The visitor is at most 1/2^d of the input of the copied segment. -/
theorem copy {u h d y : ℕ} (hu : 0< u) (hdiv : 3^shortcutOddCount h u ∣ 2^d-1)
    (he : shortcutStep^[h] u = 2^d*y) :
    ∃ m, 0< m ∧ 2^d*m≤ u ∧ shortcutStep^[h] m=y ∧
      shortcutOddCount h m=shortcutOddCount h u := by
  have hy : 0< y := by
    have := shortcutIterate_pos hu h
    by_contra! h
    rw [he,show y=0 by omega,mul_zero] at this
    omega
  rw [←shortcutSlope_eq_three_pow] at hdiv
  obtain ⟨v,hv⟩ := hdiv
  have hd : 2^d=1+shortcutSlope h u*v := by
    have : 0<(2:ℕ)^d := by positivity
    omega
  have ep : shortcutStep^[h] u = y + shortcutSlope h u*(v*y) := by
    rw [he,hd];ring
  obtain ⟨m,hm,em,hx,ha⟩ := pull hy ep
  have hlow := shortcutSlope_mul_le_shortcutIterate h m
  rw [hx,shortcutSlope_eq_three_pow,ha,←shortcutSlope_eq_three_pow] at hlow
  have hle : 2^d*m ≤ u := by
    rw [hd]
    linarith only [em,Nat.mul_le_mul_left v hlow]
  exact ⟨m,hm,hle,hx,ha⟩

/-- Admissible block length for any number of odd inputs. -/
theorem period (j : ℕ) : (3:ℕ)^(j+1) ∣ 2^(2*3^j)-1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    let t := (2:ℕ)^(2*3^j)
    have hp : 0< t := by unfold t;positivity
    have hc : 3 ∣ t-1 := dvd_trans (dvd_pow_self 3 (by omega : j+1≠0)) ih
    have hl : 3 ∣ t*t+t+1 := by
      obtain ⟨w,hw⟩ := hc
      rw [show t=3*w+1 by omega]
      exact ⟨3*w*w+3*w+1,by ring⟩
    rw [pow_succ 3 (j+1),pow_succ 3 j,←mul_assoc,pow_mul]
    change 3^(j+1)*3 ∣ t^3-1
    have he : t^3-1=(t-1)*(t*t+t+1) := by
      have h := congrArg (fun z => z*(t*t+t+1)) (Nat.sub_add_cancel (show 1≤ t by omega))
      have hh : t^3=(t-1)*(t*t+t+1)+1 := by linarith only [h]
      omega
    rw [he]
    exact Nat.mul_dvd_mul ih hl

theorem merge {n u h d y : ℕ} (hl : Linked n u) (hb : u<2^d*n)
    (hdiv : 3^shortcutOddCount h u ∣ 2^d-1) (he : shortcutStep^[h] u=2^d*y) :
    ∃ m, 0< m ∧ m< n ∧ shortcutStep^[h] m=y ∧
      shortcutStep^[h+d] u=y ∧ MeetsSmaller n := by
  obtain ⟨m,hm,hm',hx,_⟩ := copy hl.1 hdiv he
  have ht : shortcutStep^[h+d] u=y := by
    rw [add_comm,iterate_add_apply,he,shortcutIterate_two_pow_mul]
  have hmn := Nat.lt_of_mul_lt_mul_left (hm'.trans_lt hb)
  refine ⟨m,hm,hmn,hx,ht,?_⟩
  by_contra hno
  have link := hl.join (y:=m) ⟨hm,h+d,h,ht.trans hx.symm⟩
  exact hmn.not_ge (link.floor hno)

/-- A mixed application with an arbitrarily ordered first 36 steps.
    Exactly 34 odd steps there, three in the next four, then 18 halves.
    The original path is still more than 50 percent above its start
    when the visitor arrives, with no requirement on the next step. -/
theorem high_return {n y : ℕ} (hn : 128≤ n) (ha : shortcutOddCount 36 n=34)
    (hb : shortcutOddCount 4 (shortcutStep^[36] n)=3)
    (hc : shortcutStep^[40] n=2^18*y) :
    3*n<2*y ∧ shortcutStep^[58] n=y ∧
    (∃ m, 0< m ∧ m< n ∧ shortcutStep^[4] m=y) ∧ MeetsSmaller n := by
  have hcap := (shortcutIterate_add_one_bounds 36 n).2
  rw [shortcutSlope_eq_three_pow,ha] at hcap
  have hu : shortcutStep^[36] n < 2^18*n := by norm_num at hcap ⊢;omega
  have hd : 3^shortcutOddCount 4 (shortcutStep^[36] n) ∣ 2^18-1 := by
    rw [hb]
    exact period 2
  have he : shortcutStep^[4] (shortcutStep^[36] n)=2^18*y := by
    rw [←iterate_add_apply]
    exact hc
  obtain ⟨m,hm,hlt,hx,ht,hmeet⟩ := merge ((self (by omega : 0< n)).future 36) hu hd he
  have hlow := shortcutSlope_mul_le_shortcutIterate 40 n
  rw [shortcutSlope_eq_three_pow,show (40:ℕ)=36+4 by rfl,shortcutOddCount_iterate_add,ha,hb] at hlow
  change 3^(34+3)*n≤2^40*shortcutStep^[40] n at hlow
  rw [hc] at hlow
  rw [←iterate_add_apply] at ht
  refine ⟨?_,ht,⟨m,hm,hlt,hx⟩,hmeet⟩
  norm_num at hlow
  omega

/-- At a high endpoint not equal to -1 modulo nine, a smaller
    visitor needs at least four steps. Two final odd steps would
    force that residue, and the other two-step suffixes are too slow. -/
theorem four_needed {n m y j : ℕ} (hm : m<n) (hy : 3*n<2*y)
    (hr : ¬9 ∣ y+1) (he : shortcutStep^[j] m=y) : 4≤ j := by
  have slow (p : ℕ) (h : shortcutStep (shortcutStep p)=y) : 4*y≤3*p+2 := by
    by_cases hp : p%2=0
    · rw [shortcutStep_of_mod_two_eq_zero hp,shortcutStep_eq_ite_mod] at h
      split_ifs at h <;> omega
    have ho : p%2=1 := by omega
    by_cases ht : shortcutStep p%2=0
    · rw [shortcutStep_of_mod_two_eq_zero ht,shortcutStep_of_mod_two_eq_one ho] at h
      omega
    have hh : 2*(y+1)=3*(shortcutStep p+1) := by
      rw [←h,shortcutStep_of_mod_two_eq_one (by omega : shortcutStep p%2=1)]
      omega
    have h1 : 2*(shortcutStep p+1)=3*(p+1) := by
      rw [shortcutStep_of_mod_two_eq_one ho]
      omega
    exact (hr (by omega)).elim
  have ht : 2*shortcutStep m ≤ 3*m+1 := by rw [shortcutStep_eq_ite_mod];split_ifs <;> omega
  by_contra! hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change m=y at he
    omega
  · change shortcutStep m=y at he
    omega
  · have := slow m he
    omega
  · have := slow (shortcutStep m) he
    omega

#print axioms four_needed
#print axioms period
#print axioms merge
#print axioms high_return
end CollatzConjecture.HalvingReturn
