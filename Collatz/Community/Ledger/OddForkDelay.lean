import Collatz.Community.Ledger.NegativePrefixProduct
import Collatz.Community.Ledger.FirstForkClock

/- A lower bound for the length of ANY incoming path at a first contact
   following an odd stretch. All clocks are shortcut clocks. -/
namespace CollatzConjecture.OddForkDelay
open Function NegativePrefix FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Match the final part of an actual positive path with the inverse tree
    of -1. The last step of the visitor is even, from 2*x to x. -/
theorem shadow {x m j : ℕ} (he : shortcutStep^[j] m = 2*x)
    (hd : 3^shortcutOddCount j m ∣ x+1) :
    ∃ w e u, Path w e u ∧ w.length=j+1 ∧ shortcutOddCount j m+e=j+1 ∧
      1 < u ∧ (0 < shortcutOddCount j m → 3 ≤ u) ∧
      3^shortcutOddCount j m*(m+u)=2^(j+1)*(x+1) := by
  induction j generalizing m with
  | zero =>
    simp only [iterate_zero_apply] at he
    exact ⟨[true],1,2,Path.dbl Path.root rfl,rfl,rfl,by decide,
      by simp [shortcutOddCount],by simp [shortcutOddCount,he]; ring⟩
  | succ j ih =>
    rw [iterate_succ_apply] at he
    rw [shortcutOddCount] at hd ⊢
    obtain ⟨w,e,u,hp,hw,hk,hu,hu3,hf⟩ :=
      ih he ((pow_dvd_pow 3 (Nat.le_add_right _ _)).trans hd)
    by_cases hm : Even m
    · rw [ite_eq_left hm,add_zero] at hd ⊢
      have hs : 2*shortcutStep m=m := by
        rw [shortcutStep,ite_eq_left hm]
        rw [Nat.even_iff] at hm
        omega
      refine ⟨true::w,e+1,2*u,.dbl hp rfl,by simp [hw],by omega,by omega,by omega,?_⟩
      rw [pow_succ _ (j+1)]
      have h2 : m+2*u=2*(shortcutStep m+u) := by omega
      rw [h2,mul_left_comm,hf,mul_comm 2]
      ring
    · rw [ite_eq_right hm] at hd ⊢
      have hs : 2*shortcutStep m=3*m+1 := by
        rw [shortcutStep,ite_eq_right hm]
        rw [Nat.even_iff] at hm
        omega
      obtain ⟨c,hc⟩ := hd
      have hv : shortcutStep m+u=3*(2^(j+1)*c) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^shortcutOddCount j (shortcutStep m) by positivity)
        rw [hf,hc,pow_succ _ (shortcutOddCount j (shortcutStep m))]
        ring
      let v := (2*u+1)/3
      have vv : 3*v=2*u+1 := by unfold v; omega
      refine ⟨false::w,e,v,.odd hp hu vv,by simp [hw],by omega,by omega,by omega,?_⟩
      rw [pow_succ _ (j+1),pow_succ _ (shortcutOddCount j (shortcutStep m)),mul_assoc,
        show 3*(m+v)=2*(shortcutStep m+u) by omega,mul_left_comm,hf]
      ring

private theorem suffix {h j m : ℕ} (hk : h ≤ shortcutOddCount j m) :
    ∃ r l, j=r+l ∧ shortcutOddCount l (shortcutStep^[r] m)=h := by
  induction j generalizing m with
  | zero => exact ⟨0,0,rfl,Nat.eq_zero_of_le_zero hk |>.symm⟩
  | succ j ih =>
    by_cases hh : shortcutOddCount (j+1) m=h
    · exact ⟨0,j+1,by omega,hh⟩
    rw [shortcutOddCount] at hh hk
    have hl : h ≤ shortcutOddCount j (shortcutStep m) := by split_ifs at hk hh <;> omega
    obtain ⟨r,l,hj,he⟩ := ih hl
    exact ⟨r+1,l,by omega,by rw [iterate_succ_apply]; exact he⟩

/-- The h-odd suffix needs e halvings. The earlier part, with r odd
    steps, must raise the smaller start to at least 2^e times the base. -/
theorem delay {h x n m j : ℕ} (hh : 0 < h)
    (hx : 2^h*(x+1)=3^h*(n+1)) (hm : m<n)
    (he : shortcutStep^[j] m=2*x) :
    ∃ e r : ℕ, r+(h+e) ≤ j+1 ∧ shortcutOddCount (j+1) m = r+h ∧
      (3^h*3)^6 ≤ (2^(h+e))^6 * (2*h+1) ∧ 2^(r+e)<3^r := by
  have hg : 3^h*n ≤ 2^h*x := by
    rw [mul_add,mul_add,mul_one,mul_one] at hx
    have := Nat.pow_le_pow_left (show 2≤3 by decide) h
    omega
  have hk : h ≤ shortcutOddCount j m := by
    by_contra! hlt
    have hb := ceiling (j:=j) (m:=m) (u:=h) hlt.le
    rw [he] at hb
    have hl := hb.trans (Nat.mul_le_mul_left _ (show m+1≤n from hm))
    have hpos : 0 < 2^h := by positivity
    linarith only [hg,hl,hpos,Nat.zero_le (2^h*x)]
  obtain ⟨r,l,hr,hl⟩ := suffix hk
  have hcop : Nat.Coprime (3^h) (2^h) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have hd : 3^h ∣ x+1 := hcop.dvd_of_dvd_mul_left ⟨n+1,hx⟩
  rw [hr,add_comm,iterate_add_apply] at he
  obtain ⟨w,e,u,hp,hw,hk',_,hu,hf⟩ := shadow he (by rw [hl]; exact hd)
  rw [hl] at hk' hu hf
  refine ⟨e,shortcutOddCount r m,by have := shortcutOddCount_le r m; omega,?_,?_,?_⟩
  · have hlast : shortcutStep^[j] m=2*x := by rw [hr,add_comm,iterate_add_apply]; exact he
    have h1 : shortcutSlope 1 (2*x)=1 := by simp [shortcutSlope]
    apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
    change 3^shortcutOddCount (j+1) m=3^(shortcutOddCount r m+h)
    rw [←shortcutSlope_eq_three_pow,shortcutSlope_add,hlast,h1,mul_one,hr,
      shortcutSlope_add,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,hl,pow_add]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hu hh)) 6).trans
      (sixth hp (hk'.trans hw.symm))
  · have hstart : shortcutStep^[r] m+u=2^e*(n+1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^h by positivity)
      rw [hf,← hk',pow_add]
      calc
        _ = 2^e*(2^h*(x+1)) := by ring
        _ = _ := by rw [hx]; ring
    have hlow : 2^e*n ≤ shortcutStep^[r] m := by
      have := (bounds hp).2
      rw [mul_add,mul_one] at hstart
      omega
    have hc := growth r m
    refine Nat.lt_of_mul_lt_mul_right
      (show 2^(shortcutOddCount r m+e)*n < 3^shortcutOddCount r m*n from ?_)
    rw [pow_add,mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hlow) (show 0<2^shortcutOddCount r m by positivity)).trans_le
      (hc.trans (Nat.mul_le_mul_left _ (show m+1≤n from hm)))

/-- Through 363 consecutive odds, the visitor's clock J=j+1 satisfies
    2^J > 2*6^h. This includes every initial odd run below 2^71. -/
theorem exponential {h x n m j : ℕ} (hh : 0 < h) (hu : h ≤ 363)
    (hx : 2^h*(x+1)=3^h*(n+1)) (hm : m<n)
    (he : shortcutStep^[j] m=2*x) :
    2 * 6^h < 2^(j+1) ∧ 2*h < shortcutOddCount (j+1) m := by
  obtain ⟨e,r,hj,ho,ha,hb⟩ := delay hh hx hm he
  have hcut : 3^h < 2^(h+e) := by
    by_contra! hge
    have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_right 3 hge) 6
    rw [mul_pow] at h1
    have h2 := Nat.le_of_mul_le_mul_left (h1.trans ha) (by positivity)
    norm_num at h2
    omega
  have hr : h < r := by
    by_contra! hle
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    have hp : 2^d ≤ (3:ℕ)^d := Nat.pow_le_pow_left (by decide) d
    have hq := Nat.mul_lt_mul_of_pos_right hb (show 0<2^d by positivity)
    rw [hd,pow_add,show r+d+e=r+e+d by omega,pow_add _ (r+e)] at hcut
    exact not_lt_of_ge (Nat.mul_le_mul_left _ hp) (hcut.trans hq)
  refine ⟨lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj),by omega⟩
  rw [pow_add _ r,show (6:ℕ)=2*3 by decide,mul_pow,←mul_assoc,←pow_succ']
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) hr) hcut (by positivity)

/-- The final edge is forced whenever the two histories have not yet
    met at the immediate predecessor to x. -/
theorem first_contact {h x n m J : ℕ} (hh : 0 < h) (hu : h ≤ 363)
    (hx : 2^h*(x+1)=3^h*(n+1)) (hm : m<n)
    (he : shortcutStep^[J] m=x)
    (new : ∀ i < J, 3*shortcutStep^[i] m+1 ≠ 2*x) :
    2 * 6^h < 2^J ∧ 2*h < shortcutOddCount J m := by
  have hn : n ≤ x := by
    have hab := Nat.pow_le_pow_left (show 2≤3 by decide) h
    have hle := (Nat.mul_le_mul_right (n+1) hab).trans_eq hx.symm
    exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left hle (by positivity))
  obtain ⟨j,hj,hs⟩ := peel he (hm.trans_le hn)
  subst J
  exact exponential hh hu hx hm (hs.resolve_right (new j (by omega)))

-- A quadratic lower estimate for 729*(730/729)^h, in integers.
private theorem absorb (h : ℕ) : (2*h+1)*729^h < 729*730^h := by
  let P (i : ℕ) := i^2+1457*i+1062882
  have lo : (2*h+1)*1458 < P h := by
    unfold P
    nlinarith [Nat.zero_le h, sq_nonneg ((h:ℤ)-730)]
  have hi : P h * 729^h ≤ 1062882 * 730^h := by
    clear lo
    induction h with
    | zero => simp [P]
    | succ h ih =>
      have he : P (h+1)*729 ≤ P h*730 := by
        unfold P
        nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) h]
      rw [pow_succ,pow_succ,←mul_assoc,mul_right_comm,←mul_assoc 1062882]
      exact (Nat.mul_le_mul_right _ he).trans (by
        rw [mul_right_comm (P h)]
        exact Nat.mul_le_mul_right _ ih)
  have hg := (Nat.mul_lt_mul_of_pos_right lo (show 0 < 729^h by positivity)).trans_le hi
  apply Nat.lt_of_mul_lt_mul_left (a:=1458)
  linarith only [hg]

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 3000 in
private theorem counts {h e r : ℕ}
    (ha : (3^h*3)^6 ≤ (2^(h+e))^6 * (2*h+1)) (hb : 2^(r+e)<3^r) :
    38*h < 65*e ∧ 41*e < 24*r := by
  have step : (3^h)^6 * 729^h < (2^(h+e))^6 * 730^h := by
    rw [mul_pow] at ha
    have h1 := Nat.mul_le_mul_right (729^h) ha
    have h2 := Nat.mul_lt_mul_of_pos_left (absorb h) (show 0 < (2^(h+e))^6 by positivity)
    linarith only [h1,h2]
  constructor
  · by_contra! he
    have hm := Nat.pow_lt_pow_left step (by decide : 65 ≠ 0)
    apply (not_le_of_gt hm)
    calc
      _ ≤ (2^(103*6) * 730^65)^h := by
        rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
          Nat.mul_comm 65 h]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ (3^(65*6) * 729^65)^h := Nat.pow_le_pow_left (by decide) _
      _ = _ := by
        simp only [mul_pow,←pow_mul]
        ring_nf
  · by_contra! he
    have hm := Nat.pow_lt_pow_left hb (by decide : 41 ≠ 0)
    apply (not_le_of_gt hm)
    calc
      _ = ((3:ℕ)^41)^r := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ ((2:ℕ)^65)^r := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [←pow_mul,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Uniform in h, n and the visitor's entire parity word. If the terminal
    point of the odd stretch is a new contact, its visitor must have
    taken strictly more than 31h/12 steps. -/
theorem linear {h x n m J : ℕ} (hh : 0 < h)
    (hx : 2^h*(x+1)=3^h*(n+1)) (hm : m<n) (he : shortcutStep^[J] m=x)
    (new : ∀ i < J, 3*shortcutStep^[i] m+1 ≠ 2*x) :
    31*h < 12*J ∧ 1559*h < 780*shortcutOddCount J m := by
  have hn : n ≤ x := by
    have hab := Nat.pow_le_pow_left (show 2≤3 by decide) h
    have hle := (Nat.mul_le_mul_right (n+1) hab).trans_eq hx.symm
    exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left hle (by positivity))
  obtain ⟨j,hj,hs⟩ := peel he (hm.trans_le hn)
  obtain ⟨e,r,hr,ho,ha,hb⟩ := delay hh hx hm (hs.resolve_right (new j (by omega)))
  obtain ⟨hc,hd⟩ := counts ha hb
  rw [hj]
  omega

/-- Specialization to an initial all-odd stretch below 2^71. Only the
    original start is capped. The visitor may be arbitrarily late. -/
theorem initial71 {h n m J : ℕ} (hh : 0 < h) (hn : n < 2^71)
    (ho : AllOddShortcutPrefix h n) (hm : m < n)
    (he : shortcutStep^[J] m = shortcutStep^[h] n)
    (fresh : ∀ i < J, shortcutStep^[i] m ≠ shortcutStep^[h-1] n) :
    2*6^h < 2^J ∧ 2*h < shortcutOddCount J m := by
  have hx := shortcutIterate_add_one_of_allOdd ho
  have hc : Nat.Coprime (2^h) (3^h) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have hd : 2^h ∣ n+1 := hc.dvd_of_dvd_mul_left ⟨_,hx.symm⟩
  have hle : h ≤ 71 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_of_dvd (by omega) hd).trans (by omega))
  apply first_contact hh (by omega) hx hm he
  intro i hi eq
  apply fresh i hi
  have hp : 3*shortcutStep^[h-1] n+1=2*shortcutStep^[h] n := by
    have hg := ProtectedRunReturnAlgebra.two_mul_step (shortcutStep^[h-1] n)
    rw [ite_eq_right (ho _ (by omega)),←iterate_succ_apply' shortcutStep (h-1) n,show (h-1).succ=h by omega] at hg
    exact hg.symm
  omega

#print axioms initial71

#print axioms linear
#print axioms first_contact
#print axioms shadow
#print axioms delay
end CollatzConjecture.OddForkDelay
