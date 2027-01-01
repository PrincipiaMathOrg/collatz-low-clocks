import Collatz.Community.Ledger.PairedSuffixCertificates
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp lower bounds on the number of odd departures by any
smaller visitor arriving at either exact signed endpoint. The
attainment progressions cannot occur together on the same lift.

The initial logarithmic bound reduces arbitrary visitor paths to
a bounded inverse check on affine rays. No bound on the original
visitor clock is imposed. -/

namespace CollatzConjecture.NegBarrier

def F (d : ℕ) := if d%2=0 then d/2 else (3*d-1)/2

def W (d : ℕ) := Nat.log2 (3*d^7)

private theorem small_gain : ∀ j : Fin 20, let d := 17+j.val
    W d + 11*(d%2) ≤ W (F d)+7 := by
  decide +kernel

/-- For odd d ≥ 37 the ratio F d / d is at least 55/37. -/
private theorem odd_growth {d : ℕ} (hd : 37 ≤ d) (odd : d%2 ≠ 0) :
    16*d^7 ≤ (F d)^7 := by
  have ratio : 55*d ≤ 37*F d := by
    rw [F, ite_eq_right odd]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 37^7 by decide)
  calc
    37^7*(16*d^7) = (37^7*16)*d^7 := by rw [mul_assoc]
    _ ≤ 55^7*d^7 := Nat.mul_le_mul_right _ (by decide)
    _ = (55*d)^7 := (mul_pow _ _ _).symm
    _ ≤ (37*F d)^7 := Nat.pow_le_pow_left ratio _
    _ = 37^7*(F d)^7 := mul_pow _ _ _

theorem gain {d : ℕ} (hd : 17 ≤ d) : W d + 11*(d%2) ≤ W (F d)+7 := by
  have pd : 0 < d := by omega
  by_cases ev : d%2=0
  · have twice : 2*F d = d := by rw [F, ite_eq_left ev]; omega
    have hw : W d < W (F d)+7+1 := by
      apply (Nat.log2_lt (show 3*d^7 ≠ 0 by positivity)).mpr
      rw [show W (F d)+7+1 = 7+(W (F d)+1) by omega, pow_add]
      calc
        3*d^7 = 3*(2*F d)^7 := by rw [twice]
        _ = 2^7*(3*(F d)^7) := by ring
        _ < 2^7*2^(W (F d)+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
    omega
  by_cases large : 37 ≤ d
  · have pf : 0 < F d := by rw [F, ite_eq_right ev]; omega
    have hw : W d+4 ≤ W (F d) := by
      apply (Nat.le_log2 (show 3*(F d)^7 ≠ 0 by positivity)).mpr
      rw [pow_add]
      calc
        2^(W d)*2^4 ≤ 3*d^7*2^4 :=
          Nat.mul_le_mul_right _ (Nat.log2_self_le (by positivity : 3*d^7 ≠ 0))
        _ = 3*(16*d^7) := by ring
        _ ≤ 3*(F d)^7 := Nat.mul_le_mul_left _ (odd_growth large ev)
    omega
  have h := small_gain ⟨d-17, by omega⟩
  dsimp only at h
  rwa [Nat.add_sub_of_le hd] at h

theorem phase_w {i : ℕ} (hi : i<11) :
    W (PairedSuffix.d i)+7*i = 39+11*PairedSuffix.k i := by
  have all : ∀ j : Fin 11,
      W (PairedSuffix.d j.val)+7*j.val = 39+11*PairedSuffix.k j.val := by
    decide +kernel
  exact all ⟨i,hi⟩

theorem lower {d : ℕ} (hd : 17 ≤ d) : 30 ≤ W d := by
  have pd : 0 < d := by omega
  apply (Nat.le_log2 (show 3*d^7 ≠ 0 by positivity)).mpr
  exact (show 2^30 ≤ 3*17^7 by decide).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier

open Function

def odds (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => odds f j (f x) + x % 2

/-- Reverse one step by taking the complement of y in 2X. -/
private theorem reverse_step {y E X : ℕ} (pos : 0 < E)
    (eq : shortcutStep y + E = 3^(y%2)*X) :
    ∃ D : ℕ, 0 < D ∧ y+D = 2*X ∧ F D = E ∧ D%2 = y%2 := by
  refine ⟨2*X-y, ?_⟩
  unfold F
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [shortcutStep_of_mod_two_eq_zero h, h, pow_zero, one_mul] at eq
    split <;> omega
  · rw [shortcutStep_of_mod_two_eq_one h, h, pow_one] at eq
    split <;> omega

/-- A positive final gap lifts to a positive initial gap whose F orbit
reaches d and has the same odd count as the shortcut orbit. -/
theorem shadow {L y d Z : ℕ} (pos : 0 < d)
    (hit : shortcutStep^[L] y + d = 3^(odds shortcutStep L y)*Z) :
    ∃ D : ℕ, 0 < D ∧ y+D = 2^L*Z ∧ F^[L] D = d ∧ odds F L D = odds shortcutStep L y := by
  induction L generalizing y Z with
  | zero => exact ⟨d, pos, by simpa [odds] using hit, rfl, rfl⟩
  | succ L ih =>
    rw [iterate_succ_apply, odds, pow_add, mul_assoc] at hit
    obtain ⟨E, pe, sum, reach, count⟩ := ih hit
    rw [mul_left_comm] at sum
    obtain ⟨D, pd, eq, step, parity⟩ := reverse_step pe sum
    refine ⟨D, pd, ?_, ?_, ?_⟩
    · rw [pow_succ', mul_assoc, eq]
    · rw [iterate_succ_apply, step, reach]
    · rw [odds, odds, step, parity, count]

/-- Only even inputs can decrease the gap, and each such step halves it. -/
theorem cost (L D : ℕ) : 2^(odds F L D)*D ≤ 2^L * (F^[L] D) := by
  induction L generalizing D with
  | zero => simp [odds]
  | succ L ih =>
    rw [odds, pow_add, iterate_succ_apply, pow_succ', mul_assoc, mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (ih (F D)))
    rw [Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    unfold F
    rcases Nat.mod_two_eq_zero_or_one D with h | h <;> rw [h] <;> split <;> omega

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier

/-- The exponent gap pays for the scale ratio, including up to four excess
    powers of three. -/
theorem scale {L H u e : ℕ} (small : u ≤ e+4) (gap : 11*u+7*H+2 ≤ 7*L+11*e) :
    2^H*3^u ≤ 2^L*3^e := by
  rcases le_or_gt u e with le | gt
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
    have h : 2^H ≤ 2^L*3^r := by
      apply (Nat.pow_le_pow_iff_left (by decide : (7 : ℕ) ≠ 0)).mp
      calc
        (2^H)^7 = 2^(H*7) := (Nat.pow_mul _ _ _).symm
        _ ≤ 2^(L*7+11*r) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^L)^7*(2^11)^r := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
        _ ≤ (2^L)^7*(3^7)^r := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by decide : 2^11 ≤ 3^7) r)
        _ = (2^L*3^r)^7 := by
          rw [mul_pow, ← Nat.pow_mul 3 7, Nat.mul_comm 7 r, Nat.pow_mul]
    calc
      _ ≤ (2^L*3^r)*3^u := Nat.mul_le_mul_right _ h
      _ = 2^L*3^(u+r) := by rw [Nat.pow_add, Nat.mul_right_comm, Nat.mul_assoc]
  · have step (r s : ℕ) (hu : u=e+r) (hs : H+s ≤ L) (fit : 3^r≤2^s) :
        2^H*3^u ≤ 2^L*3^e := by
      calc
        _ = (2^H*3^r)*3^e := by rw [hu, Nat.pow_add, Nat.mul_right_comm, Nat.mul_assoc]
        _ ≤ (2^H*2^s)*3^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fit)
        _ ≤ 2^L*3^e := by
          rw [← Nat.pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)
    rcases (show u=e+1 ∨ u=e+2 ∨ u=e+3 ∨ u=e+4 by omega) with h | h | h | h
    · exact step 1 2 h (by omega) (by decide)
    · exact step 2 4 h (by omega) (by decide)
    · exact step 3 5 h (by omega) (by decide)
    · exact step 4 7 h (by omega) (by decide)

/-- The bounded signed offset takes at most one thirty-second of the leading term. -/
theorem tiny_offset {D L u e n d : ℕ} (cost : 2^u*D ≤ 2^L*d) (hi : d≤136)
    (big : 40 ≤ e) (small : u ≤ e+4) (pos : 0 < n) : 32*D ≤ 2^L*(3^(e+4-u)*n) := by
  have bound : 32*d ≤ 2^u*(3^(e+4-u)*n) := by
    calc
      _ ≤ 32*136 := Nat.mul_le_mul_left _ hi
      _ ≤ 2^44 := by decide
      _ ≤ 2^(e+4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^u*2^(e+4-u) := by rw [← Nat.pow_add, Nat.add_sub_of_le small]
      _ ≤ 2^u*(3^(e+4-u)*n) := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.le_mul_of_pos_right _ pos))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^u)
  calc
    2^u*(32*D) = 32*(2^u*D) := Nat.mul_left_comm _ _ _
    _ ≤ 32*(2^L*d) := Nat.mul_le_mul_left _ cost
    _ = 2^L*(32*d) := Nat.mul_left_comm _ _ _
    _ ≤ 2^L*(2^u*(3^(e+4-u)*n)) := Nat.mul_le_mul_left _ bound
    _ = 2^u*(2^L*(3^(e+4-u)*n)) := Nat.mul_left_comm _ _ _

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open PairedInitialClocks Function PairedSuffix

/-- Closed small signed orbits. The eleven-cycle is disjoint from this set. -/
private def Small (d : ℕ) : Prop := d<17 ∨ d=19 ∨ d=22 ∨ d=28

private theorem step_small {d : ℕ} (hs : Small d) : Small (F d) := by
  unfold Small at *
  unfold F
  split <;> omega

private theorem outside {i : ℕ} (hi : i<11) : ¬Small (d i) := by
  have table : ∀ i : Fin 11, ¬ (d i.val<17 ∨ d i.val=19 ∨ d i.val=22 ∨ d i.val=28) := by
    decide +kernel
  exact table ⟨i,hi⟩

private theorem potential {L D : ℕ} (ok : ¬Small (F^[L] D)) :
    ¬Small D ∧ W D + 11*odds F L D ≤ W (F^[L] D)+7*L := by
  induction L generalizing D with
  | zero => exact ⟨ok,by simp [odds]⟩
  | succ j ih =>
    rw [iterate_succ_apply] at ok
    obtain ⟨nxt,rest⟩ := ih ok
    have bad : ¬Small D := fun h => nxt (step_small h)
    have step := gain (by unfold Small at bad; omega : 17 ≤ D)
    rw [iterate_succ_apply,odds]
    exact ⟨bad,by omega⟩

theorem length_bound {L D i : ℕ} (hi : i<11) (endpt : F^[L] D=d i) :
    11*odds F L D+7*i ≤ 7*L+9+11*k i := by
  obtain ⟨big,est⟩ := potential (L:=L) (D:=D) (by rw [endpt]; exact outside hi)
  rw [endpt] at est
  have w := phase_w hi
  have b := lower (d:=D) (by unfold Small at big; omega)
  omega

private theorem odds_le (f : ℕ → ℕ) (L y : ℕ) : odds f L y ≤ L := by
  induction L generalizing y with
  | zero => simp [odds]
  | succ j ih =>
    rw [odds]
    have := ih (f y)
    omega

/-- Any visit from below to the second signed endpoint needs strictly
more odd steps than the visible power of three in its leading term. -/
theorem right_barrier {H n q l i L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (small : y < m q) (hit : shortcutStep^[L] y=shortcutStep^[H+11] (m q)) :
    7*l+k i+5 < odds shortcutStep L y := by
  by_contra! le
  let e := 7*l+k i+1
  let u := odds shortcutStep L y
  have bound : u ≤ e+4 := le
  obtain ⟨pd,hd,_⟩ := phase_bounds hi
  have start : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m,← align,mul_assoc,mul_left_comm (2^H),eq]
    unfold X
    ring
  have first := phase hi (by omega : 0<81*n) start
  rw [← align,← iterate_add_apply,← hit] at first
  have repr : shortcutStep^[L] y+d i=3^u*(3^(e+4-u)*n) := by
    rw [first,← mul_assoc (3^u),← pow_add,show u+(e+4-u)=e+4 by omega,pow_add (3:ℕ) e 4,mul_assoc (3^e)]
    rfl
  obtain ⟨D,_,ys,last,odd⟩ := shadow pd repr
  have cost' : 2^u*D ≤ 2^L*d i := by simpa only [last,odd] using cost L D
  have offset := tiny_offset cost' hd (by unfold e; omega : 40 ≤ e) bound pn
  have path := length_bound hi last
  rw [odd] at path
  have sc := scale bound (by unfold e u; omega : 11*u+7*H+2 ≤ 7*L+11*e)
  have lead : 2^H*(81*n) ≤ 2^L*(3^(e+4-u)*n) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0<3^u)).mp
    rw [mul_left_comm (3^u) (2^L),← mul_assoc (3^u) (3^(e+4-u)),← pow_add,
      show u+(e+4-u)=e+4 by omega,pow_add (3:ℕ) e 4, mul_assoc (3^e)]
    rw [← mul_assoc, mul_comm (3^u),← mul_assoc (2^L)]
    exact Nat.mul_le_mul_right _ sc
  rw [mul_left_comm (2^H),eq] at lead
  unfold m at small
  omega

/-- The corresponding odd-count obstruction on the first signed endpoint. -/
theorem left_barrier {H n q L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q)
    (small : y < t q) (hit : shortcutStep^[L] y=shortcutStep^[H+19] (t q)) :
    H+4 < odds shortcutStep L y := by
  by_contra! le
  let u := odds shortcutStep L y
  have bound : u ≤ H+4 := le
  have start : shortcutStep^[19] (t q) + 1 = 2^H*(81*n) := by
    rw [start_t,mul_left_comm,eq]
    unfold X
    ring
  have repr : shortcutStep^[L] y+1=3^u*(3^(H+4-u)*n) := by
    rw [hit,iterate_add_apply,show shortcutStep^[19] (t q) = 2^H*(81*n)-1 by omega,
      ← mul_assoc (3^u),← pow_add,show u+(H+4-u)=H+4 by omega,pow_add,mul_assoc]
    exact shortcutIterate_two_pow_mul_sub_one_add_one H (by omega : 0<81*n)
  obtain ⟨D,_,ys,last,odd⟩ := shadow (by decide : 0<1) repr
  have cost' : 2^u*D ≤ 2^L*1 := by simpa only [last,odd] using cost L D
  have offset := tiny_offset cost' (by decide) (by omega : 40 ≤ H) bound pn
  have lead : 2^(H+4)*n ≤ 2^L*(3^(H+4-u)*n) := by
    have lo := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (odds_le shortcutStep L y)
    have sh := Nat.mul_le_mul lo (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) (H+4-u))
    change 2^u*2^(H+4-u) ≤ _ at sh
    rw [← pow_add,show u+(H+4-u)=H+4 by omega] at sh
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ sh
  rw [pow_add,mul_right_comm,eq] at lead
  unfold t at small
  omega

#print axioms length_bound
#print axioms right_barrier
#print axioms left_barrier
end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open Function PairedSuffix

def walk : ℕ → ℕ → ℕ × ℕ
  | 0,x => (x,0)
  | j+1,x =>
    if x%2=0 then walk j (x/2)
    else let r := walk j ((3*x-1)/2)
         (r.1,r.2+1)

def cut (b D : ℕ) : Bool :=
  let r := walk (88+b) D
  let x := r.1
  let u := r.2
  decide (17 ≤ x ∧ x≠19 ∧ x≠22 ∧ x≠28 ∧ W x + 11*61 ≤ 39+11*u ∧
    ((walk 11 x).1=x → x=41))

private theorem walk_eq (j x : ℕ) : walk j x = (F^[j] x, odds F j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [walk, iterate_succ_apply, odds]
    by_cases ev : x%2=0
    · have hx : F x = x/2 := by rw [F, ite_eq_left ev]
      rw [ite_eq_left ev, hx, ev, Nat.add_zero, ih]
    · have hx : F x = (3*x-1)/2 := by rw [F, ite_eq_right ev]
      rw [ite_eq_right ev, hx, show x%2=1 by omega, ih]

private theorem odds_append (j r x : ℕ) :
    odds F (j+r) x = odds F j (F^[r] x) + odds F r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, odds, ih, iterate_succ_apply, odds, add_assoc]

private theorem loop_endpoint {i r x : ℕ} (hi : i<11)
    (endpt : F^[11*r+i] x=d i) (loop : F^[11] x=x) : x=41 := by
  have laps : F^[11*r] x=x := by
    clear endpt
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.mul_succ, iterate_add_apply, loop, ih]
  rw [Nat.add_comm, iterate_add_apply, laps] at endpt
  have close : ∀ j : Fin 11, F^[11-j.val] (d j.val)=41 := by decide +kernel
  have h : F^[11-i] (d i)=41 := close ⟨i,hi⟩
  rwa [← endpt, ← iterate_add_apply, show 11-i+i=11 by omega, loop] at h

/-- An admissible endpoint must pass the finite test after 88+b steps. -/
theorem cut_ok {l i b D : ℕ} (big : 10 ≤ l) (hi : i<11)
    (endpt : F^[11*l+i+b] D=PairedSuffix.d i)
    (odd : odds F (11*l+i+b) D=7*l+PairedSuffix.k i+5) : cut b D=true := by
  have splitAt : 11*l+i+b = 11*(l-8)+i+(88+b) := by omega
  rw [splitAt, iterate_add_apply] at endpt
  rw [splitAt, odds_append] at odd
  obtain ⟨out, bound⟩ := potential (L:=11*(l-8)+i) (D:=F^[88+b] D)
    (by rw [endpt]; exact outside hi)
  rw [endpt] at bound
  have weight := phase_w hi
  unfold Small at out
  simp only [cut, walk_eq, decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, loop_endpoint hi endpt⟩

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open Function

def cutT (b D : ℕ) : Bool :=
  let r := walk 100 D
  decide (r.1=1 ∧ r.2+b=104)

private theorem settled : ∀ d : Fin 513, (walk 133 d.val).1 = (walk 100 d.val).1 := by
  decide +kernel

/-- A periodic point whose orbit reaches the fixed point 1 must be 1. -/
private theorem period_to_one {x n : ℕ} (loop : F^[33] x=x)
    (last : F^[n] x=1) : x=1 := by
  have repeats (t : ℕ) : F^[33*t] x=x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, iterate_add_apply, loop, ih]
  have ones (t : ℕ) : F^[t] 1=1 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply, show F 1=1 by rfl, ih]
  have h := repeats n
  rw [show 33*n=32*n+n by omega, iterate_add_apply, last, ones] at h
  exact h.symm

private theorem ones_odds (t : ℕ) : odds F t 1=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [odds, show F 1=1 by rfl, ih]

theorem cutT_ok {H b D : ℕ} (big : 16384 ≤ H) (small : D≤512)
    (endpt : F^[H+b] D=1) (odd : odds F (H+b) D=H+4) : cutT b D=true := by
  have check : (walk 133 D).1 = (walk 100 D).1 := settled ⟨D, by omega⟩
  simp only [walk_eq] at check
  have loop : F^[33] (F^[100] D) = F^[100] D := by
    rw [← iterate_add_apply]
    exact check
  have splitAt : H+b=H+b-100+100 := by omega
  rw [splitAt, iterate_add_apply] at endpt
  have hit := period_to_one loop endpt
  rw [splitAt, odds_append, hit, ones_odds] at odd
  simp only [cutT, walk_eq, decide_eq_true_eq]
  exact ⟨hit, by omega⟩

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks

/-- For a cap a on the odd count the additive error is at most (3/2)^a.
    The exponent max r a keeps the bound integral even for short prefixes. -/
private theorem prefix_rate (r y a : ℕ) (p : odds shortcutStep r y ≤ a) :
    2^(max r a)*(shortcutStep^[r] y+1) ≤ 3^a*(y+2^(r-a)) := by
  induction r generalizing y a with
  | zero =>
    simp only [zero_le, max_eq_right, Nat.zero_sub, pow_zero, iterate_zero_apply]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  | succ r ih =>
    rw [odds] at p
    rw [iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [h, Nat.add_zero, shortcutStep_of_mod_two_eq_zero h] at p
      rw [shortcutStep_of_mod_two_eq_zero h]
      have prev := ih _ _ p
      by_cases long : a ≤ r
      · rw [show max (r+1) a = max r a + 1 by omega, pow_succ', mul_assoc]
        refine (Nat.mul_le_mul_left 2 prev).trans ?_
        rw [mul_left_comm 2]
        apply Nat.mul_le_mul_left
        rw [show r+1-a=r-a+1 by omega, pow_succ']
        omega
      · rw [show max (r+1) a = max r a by omega, show r+1-a=r-a by omega]
        exact prev.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [h, shortcutStep_of_mod_two_eq_one h] at p
      rw [shortcutStep_of_mod_two_eq_one h]
      cases a with
      | zero => omega
      | succ a =>
        have prev := ih _ a (Nat.le_of_succ_le_succ p)
        rw [show max (r+1) (a+1) = max r a + 1 by omega, pow_succ', mul_assoc,
          Nat.succ_sub_succ_eq_sub, pow_succ' 3, mul_assoc]
        refine (Nat.mul_le_mul_left 2 prev).trans ?_
        rw [mul_left_comm 2 (3^a), mul_left_comm 3 (3^a)]
        apply Nat.mul_le_mul_left
        have := Nat.two_pow_pos (r-a)
        omega

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks

-- Multiply the target by N = 2^(r-a) to use the prefix estimate with
-- odd-count cap a. T is the scaled leading term, and V is the scaled hit.
private theorem wide_ineq {q r b y z D a l c : ℕ} (p : odds shortcutStep r y ≤ a)
    (hit : shortcutStep^[r] y=z) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) (low : l ≤ b) (high : c ≤ r-a+b) :
    ∃ T N V : ℕ, 2^a*(V+N) ≤ 3^a*(y+N) ∧ 31*T ≤ 32*V ∧
      2^l*44486*N ≤ T ∧ 2^c*(44486+3^13*q) ≤ T := by
  let j := r-a
  let x := 44486+3^13*q
  refine ⟨2^(j+b)*x, 2^j, 2^j*z, ?_, ?_, ?_, ?_⟩
  · have rate := prefix_rate r y a p
    rw [hit, show max r a = a+j by unfold j; omega, pow_add, mul_assoc,
      Nat.mul_add (2^j), mul_one] at rate
    exact rate
  · have lo : 31*(2^b*x) ≤ 32*z := by unfold x; omega
    have h := Nat.mul_le_mul_left (2^j) lo
    rw [mul_left_comm (2^j) 31, ← mul_assoc (2^j), ← pow_add, mul_left_comm (2^j) 32] at h
    exact h
  · rw [Nat.mul_comm _ (2^j), ← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by unfold x; omega)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) high)

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks PairedSuffix

theorem rare_bound_t {q r b y z D : ℕ} (p : odds shortcutStep r y ≤ 17)
    (hit : shortcutStep^[r] y=z) (small : y < t q) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) : b≤13 ∧ r+b≤30 := by
  by_contra bad
  obtain ⟨T,N,V,rate,lo,err,lead⟩ :=
    wide_ineq p hit eq offset (Nat.zero_le b) (by omega : 14 ≤ r-17+b)
  unfold t at small
  omega

theorem rare_bound_m {q r b y z D : ℕ} (p : odds shortcutStep r y ≤ 21)
    (hit : shortcutStep^[r] y=z) (small : y < m q) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) (low : 7 ≤ b) : b≤18 ∧ r+b≤39 := by
  by_contra bad
  obtain ⟨T,N,V,rate,lo,err,lead⟩ :=
    wide_ineq p hit eq offset low (by omega : 19 ≤ r-21+b)
  unfold m at small
  omega

private theorem odds_41 {i : ℕ} (hi : i<11) (r : ℕ) :
    odds F (11*r+i) 41 = 7*r+k i := by
  induction r with
  | zero =>
    have table : ∀ j : Fin 11, odds F j.val 41 = k j.val := by decide +kernel
    simp only [Nat.mul_zero, Nat.zero_add]
    exact table ⟨i,hi⟩
  | succ r ih =>
    rw [show 11*(r+1)+i=11*r+i+11 by omega, odds_append,
      show F^[11] 41=41 by decide +kernel, show odds F 11 41=7 by decide +kernel, ih]
    omega

/-- If the cut state is already on an eleven-step loop, its endpoint and
    odd count are both forced by the rest of the orbit. -/
theorem rare_loop {l i b D : ℕ} (big : 10 ≤ l) (hi : i<11)
    (endpt : F^[11*l+i+b] D=d i) (odd : odds F (11*l+i+b) D=7*l+k i+5)
    (loop : F^[11] (walk (88+b) D).1 = (walk (88+b) D).1) :
    (walk (88+b) D).1=41 ∧ (walk (88+b) D).2=61 := by
  have splitAt : 11*l+i+b = 11*(l-8)+i+(88+b) := by omega
  rw [splitAt, iterate_add_apply] at endpt
  rw [splitAt, odds_append] at odd
  simp only [walk_eq] at loop ⊢
  have h := loop_endpoint hi endpt loop
  rw [h, odds_41 hi] at odd
  exact ⟨h, by omega⟩

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function

theorem odds_succ_end (f : ℕ → ℕ) (r y : ℕ) :
    odds f (r+1) y = odds f r y + f^[r] y % 2 := by
  induction r generalizing y with
  | zero => simp [odds]
  | succ r ih =>
    rw [odds, ih, odds, iterate_succ_apply]
    omega

/-- Cut a shortcut orbit so that the suffix has exactly a odd steps. -/
lemma split_at {L y a : ℕ} (ha : a ≤ odds shortcutStep L y) :
    ∃ r l : ℕ, L = r+l ∧ odds shortcutStep l (shortcutStep^[r] y) = a ∧
      odds shortcutStep r y + a = odds shortcutStep L y := by
  induction L generalizing y with
  | zero =>
    simp [odds] at ha
    exact ⟨0,0,rfl,ha.symm,by simp [odds,ha]⟩
  | succ L ih =>
    rcases ha.eq_or_lt with eq | lt
    · exact ⟨0,L+1,by simp,eq.symm,by simp [odds,eq]⟩
    rw [odds] at lt
    obtain ⟨r,l,len,suf,total⟩ := ih (y := shortcutStep y) (by omega)
    refine ⟨r+1,l,by omega,?_,?_⟩
    · rw [iterate_succ_apply, suf]
    · rw [odds, odds]
      omega

private theorem wide_digit {C D q : ℕ} (div : D%3 ≠ 0) (res : (C+D*q)%3 = 2) :
    q%3 = if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2 := by
  rw [Nat.add_mod, Nat.mul_mod] at res
  rcases (show q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 by omega) with h | h | h <;>
    rw [h] at res <;> split_ifs <;> omega

private theorem wide_odds (r y : ℕ) : odds shortcutStep r y ≤ r := by
  induction r generalizing y with
  | zero => simp [odds]
  | succ r ih =>
    rw [odds]
    exact Nat.add_le_add (ih _) (by omega)

/-- Only an odd step increases the shifted height, by a factor of 3/2. -/
private theorem wide_growth {r y z : ℕ} (cost : odds shortcutStep r y ≤ z) :
    2^z * (shortcutStep^[r] y + 1) ≤ 3^z * (y+1) := by
  induction r generalizing y z with
  | zero => exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) z)
  | succ r ih =>
    rw [odds] at cost
    rw [iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one y with ev | od
    · refine (ih (z := z) (y := shortcutStep y) (by omega)).trans
        (Nat.mul_le_mul_left _ ?_)
      rw [shortcutStep_of_mod_two_eq_zero ev]
      omega
    · cases z with
      | zero => omega
      | succ z =>
        have step : 2*(shortcutStep y+1) = 3*(y+1) := by
          rw [shortcutStep_of_mod_two_eq_one od]
          omega
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
        refine (Nat.mul_le_mul_left 2 (ih (z := z) (y := shortcutStep y) (by omega))).trans ?_
        rw [Nat.mul_left_comm 2, step, Nat.mul_left_comm (3^z) 3]

private theorem wide_cut {r y z A S C D q : ℕ}
    (cut : 3^z*A < 2^z*C ∧ 3^z*S ≤ 2^z*D) (cost : odds shortcutStep r y ≤ z)
    (hit : shortcutStep^[r] y = C+D*q) : A + S*q ≤ y := by
  by_contra! small
  have growth := wide_growth cost
  rw [hit] at growth
  have below : 3^z*(A+S*q) < 2^z*(C+D*q) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc _ S, ← Nat.mul_assoc _ D]
    exact Nat.add_lt_add_of_lt_of_le cut.1 (Nat.mul_le_mul_right q cut.2)
  have le := growth.trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt small))
  exact below.not_ge ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans le)



def allowed (right : Bool) (A S : ℕ) : Bool :=
  if right then decide ((A = 748574633211 ∨ A = 125531155707) ∧ S = 793437161472)
  else decide (A = 1047922407 ∧ S = 1146617856)

def Rare (right : Bool) (x : ℕ) : Prop :=
  if right then ∃ w, x = 748574633211 + 793437161472*w ∨ x = 125531155707 + 793437161472*w
  else ∃ w, x = 1047922407 + 1146617856*w

def rareRay (right : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | A, S, 0, b, C, D =>
    (decide (b = 0) && allowed right A S) || decide (A ≤ C ∧ S ≤ D)
  | A, S, f+1, b, C, D =>
    (decide (b = 0) && allowed right A S) ||
      (let z := min (f+1) b
       if 3^z*A < 2^z*C ∧ 3^z*S ≤ 2^z*D then true else
         decide (A ≤ C ∧ S ≤ D) && rareRay right A S f b (2*C) (2*D) &&
           (if b = 0 then true else if D%3 = 0 then
              if C%3 = 2 then rareRay right A S f (b-1) ((2*C-1)/3) (2*D/3) else true
            else
              let e := if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2
              rareRay right (A+S*e) (3*S) f (b-1) ((2*(C+D*e)-1)/3) (2*D)))

private theorem allowed_spec {right : Bool} {A S : ℕ} (ok : allowed right A S = true)
    (q : ℕ) : Rare right (A + S*q) := by
  cases right with
  | false =>
    simp [allowed] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨q,rfl⟩
  | true =>
    simp [allowed] at ok
    obtain ⟨rfl | rfl,rfl⟩ := ok
    · exact ⟨q,Or.inl rfl⟩
    · exact ⟨q,Or.inr rfl⟩

/-- A predecessor below the affine bound must spend the full odd budget
and its affine bound must lie in an allowed progression. -/
theorem rare_sound {right : Bool} {A S budget fuel C D r y q : ℕ}
    (ok : rareRay right A S fuel budget C D = true)
    (steps : r ≤ fuel) (cost : odds shortcutStep r y ≤ budget)
    (hit : shortcutStep^[r] y = C+D*q) :
    A + S*q ≤ y ∨ (odds shortcutStep r y = budget ∧ Rare right (A + S*q)) := by
  induction fuel generalizing A S budget C D r q with
  | zero =>
    simp only [rareRay, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨b,allow⟩ | ok
    · exact Or.inr ⟨by omega, allowed_spec allow q⟩
    obtain rfl : r = 0 := by omega
    change y = C+D*q at hit
    exact Or.inl (hit.symm ▸ Nat.add_le_add ok.1 (Nat.mul_le_mul_right q ok.2))
  | succ f ih =>
    simp only [rareRay, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨b,allow⟩ | ok
    · exact Or.inr ⟨by omega, allowed_spec allow q⟩
    split at ok
    · exact Or.inl (wide_cut ‹_› (le_min ((wide_odds r y).trans steps) cost) hit)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨root,even⟩,odd⟩ := ok
    cases r with
    | zero =>
      change y = C+D*q at hit
      exact Or.inl (hit.symm ▸ Nat.add_le_add root.1 (Nat.mul_le_mul_right q root.2))
    | succ r =>
      rw [odds_succ_end] at cost ⊢
      rw [iterate_succ_apply'] at hit
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[r] y) with ev | od
      · rw [shortcutStep_of_mod_two_eq_zero ev] at hit
        rw [ev, Nat.add_zero]
        refine ih (r := r) even (by omega) (by omega) ?_
        rw [mul_assoc]
        omega
      · rw [shortcutStep_of_mod_two_eq_one od] at hit
        rw [od, show (odds shortcutStep r y + 1 = budget) ↔
          (odds shortcutStep r y = budget-1) by omega]
        rw [ite_eq_right (by omega : budget ≠ 0)] at odd
        split at odd
        next div =>
          have scale : 2*D/3*q*3 = 2*(D*q) := by
            rw [Nat.mul_right_comm, Nat.div_mul_cancel
              (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero div) 2), mul_assoc]
          have residue : C%3 = 2 := by omega
          rw [ite_eq_left residue] at odd
          exact ih (r := r) odd (by omega) (by omega) (by omega)
        next div =>
          let e := if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2
          have digit : q%3 = e := wide_digit div (by omega : (C+D*q)%3 = 2)
          have rep : q = e + 3*(q/3) := by rw [← digit, Nat.mod_add_div]
          have refine_ray (T U : ℕ) : T+U*q = T+U*e + 3*(U*(q/3)) := by
            calc
              T+U*q = T+U*(e + 3*(q/3)) := congrArg (fun k => T+U*k) rep
              _ = T+U*e + 3*(U*(q/3)) := by ring
          rw [refine_ray A S, ← Nat.mul_assoc 3 S]
          refine ih (r := r) odd (by omega) (by omega) ?_
          change shortcutStep^[r] y = (2*(C+D*e)-1)/3 + 2*D*(q/3)
          rw [refine_ray C D] at hit
          rw [Nat.mul_assoc 2 D]
          omega

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function

/-- Group odd predecessors by the unique admissible residue of x modulo 3. -/
theorem group_odd {C P S x q z n hi J : ℕ} (pp : P%3≠0) (ss : S%3=0)
    (bd : x ≤ n) (od : z%2=1) (hit : shortcutStep z=C+P*x+S*q) :
    let e := if C%3=2 then 0 else if (C+P)%3=2 then 1 else 2
    e ≤ n ∧ x/3≤(n-e)/3 ∧ hi-J*x=hi-J*e-(3*J)*(x/3) ∧
      z=(2*(C+P*e)-1)/3 + 2*P*(x/3) + (2*S/3)*q := by
  intro e
  rw [shortcutStep_of_mod_two_eq_one od] at hit
  have sq : 2*(S*q) = 3*((2*S/3)*q) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 3*(2*S/3)=2*S by omega]
  have h : (C+P*x)%3=2 := by omega
  have residue : e = x%3 := by
    unfold e
    rw [Nat.add_mod, Nat.mul_mod] at h
    rw [Nat.add_mod C P]
    have table : ∀ c p r : Fin 3, p.val≠0 → (c.val+(p.val*r.val)%3)%3=2 →
        (if c.val=2 then 0 else if (c.val+p.val)%3=2 then 1 else 2) = r.val := by
      decide +kernel
    exact table ⟨C%3, by omega⟩ ⟨P%3, by omega⟩ ⟨x%3, by omega⟩ pp h
  have lin (a : ℕ) : a*x = a*e + (3*a)*(x/3) := by
    rw [residue, Nat.mul_comm 3 a, Nat.mul_assoc a 3, ← Nat.mul_add, Nat.mod_add_div]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [lin J, Nat.sub_add_eq]
  · have hx := lin P
    rw [Nat.mul_comm 3 P, Nat.mul_assoc P 3, Nat.mul_left_comm P 3] at hx
    rw [Nat.mul_assoc 2 P]
    omega

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function

def sweep (valid : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, C, S, _, n, hi, _ =>
    if n=0 then !valid hi || rareRay true 3374331 120932352 0 k C S
    else decide (3374331 ≤ C ∧ 120932352 ≤ S)
  | f+1, k, C, S, P, n, hi, J =>
    if n=0 then !valid hi || rareRay true 3374331 120932352 (f+1) k C S
    else
      let z := min (f+1) k
      if 3^z*3374331 < 2^z*C ∧ 3^z*120932352 ≤ 2^z*S then true else
        decide (3374331 ≤ C ∧ 120932352 ≤ S) &&
        sweep valid f k (2*C) (2*S) (2*P) n hi J &&
        (if k=0 then true else
          let e := if C%3=2 then 0 else if (C+P)%3=2 then 1 else 2
          decide (P%3≠0 ∧ S%3=0) &&
            (if e ≤ n then sweep valid f (k-1) ((2*(C+P*e)-1)/3)
              (2*S/3) (2*P) ((n-e)/3) (hi-J*e) (3*J) else true))

/-- The sweep covers every valid index in its interval. A descent below
the lower bound requires the entire odd budget and a rare lower bound. -/
theorem sweep_sound {valid : ℕ → Bool} {f k C S P n hi J r y q x : ℕ}
    (ok : sweep valid f k C S P n hi J = true) (bd : x ≤ n)
    (good : valid (hi-J*x) = true) (steps : r ≤ f) (paid : odds shortcutStep r y ≤ k)
    (hit : shortcutStep^[r] y = C+P*x+S*q) :
    3374331 + 120932352*q ≤ y ∨
      (odds shortcutStep r y = k ∧ Rare true (3374331 + 120932352*q)) := by
  induction f generalizing k C S P n hi J r x
  all_goals
    by_cases hn : n = 0
    · obtain rfl : x = 0 := by omega
      simp only [Nat.mul_zero, Nat.sub_zero] at good
      simp only [Nat.mul_zero, Nat.add_zero] at hit
      simp only [sweep, ite_eq_left hn, good, Bool.not_true, Bool.false_or] at ok
      exact rare_sound ok steps paid hit
    simp only [sweep, ite_eq_right hn] at ok
  · obtain rfl : r = 0 := by omega
    simp only [decide_eq_true_eq] at ok
    change y = C+P*x+S*q at hit
    exact Or.inl (hit.symm ▸ Nat.add_le_add (ok.1.trans (Nat.le_add_right _ _))
      (Nat.mul_le_mul_right q ok.2))
  · rename_i f ih
    split at ok
    next cut =>
      have grow := cut.1.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right C (P*x)))
      exact Or.inl (wide_cut ⟨grow,cut.2⟩ (le_min ((wide_odds r y).trans steps) paid) hit)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨root,even⟩,odd⟩ := ok
    cases r with
    | zero =>
      change y = C+P*x+S*q at hit
      exact Or.inl (hit.symm ▸ Nat.add_le_add (root.1.trans (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right q root.2))
    | succ r =>
      rw [odds_succ_end] at paid ⊢
      rw [iterate_succ_apply'] at hit
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[r] y) with ev | od
      · rw [shortcutStep_of_mod_two_eq_zero ev] at hit
        rw [ev, Nat.add_zero]
        refine ih (r := r) even bd good (by omega) (by omega) ?_
        rw [Nat.mul_assoc 2 P, Nat.mul_assoc 2 S]
        omega
      · rw [od, show (odds shortcutStep r y + 1 = k) ↔
          (odds shortcutStep r y = k-1) by omega]
        rw [ite_eq_right (by omega : k ≠ 0)] at odd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at odd
        obtain ⟨⟨pp,ss⟩,branch⟩ := odd
        obtain ⟨he,bd',off,nextHit⟩ := group_odd (hi := hi) (J := J) pp ss bd od hit
        rw [ite_eq_left he] at branch
        rw [off] at good
        exact ih (r := r) branch bd' good (by omega) (by omega) nextHit

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks PairedSuffix

def validM (b D : ℕ) : Bool :=
  let r := walk (88+b) D
  let x := r.1
  let u := r.2
  decide (17 ≤ x ∧ x≠19 ∧ x≠22 ∧ x≠28 ∧ W x + 11*61 ≤ 39+11*u ∧
    ((walk 11 x).1=x → x=41 ∧ u=61))

def groupCheck (b N n : ℕ) : Bool :=
  sweep (validM b) (39-b) 21 (2^b*44486-N) (2^b*3^13) 1 n N 1

def rowT (b D : ℕ) : Bool :=
  !cutT b D || rareRay false 394983 14155776 (30-b) 17 (2^b*44486-D) (2^b*3^13)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
private theorem boundedM : ∀ j : Fin 25, groupCheck 7 (j.val+1) 0=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem largeM : ∀ j : Fin 11,
    groupCheck (8+j.val) (50*2^j.val) (50*2^j.val-1)=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem allT : ∀ j : Fin 10, ∀ u : Fin (2^j.val),
    rowT (4+j.val) (u.val+1)=true := by
  decide +kernel

private theorem scan_m {b D r q y : ℕ} (lo : 7 ≤ b) (hi : b≤18) (pd : 0 < D)
    (bd : D≤25*2^(b-7)) (ok : validM b D=true) (steps : r+b≤39)
    (paid : odds shortcutStep r y≤21)
    (hit : shortcutStep^[r] y=2^b*44486-D+(2^b*3^13)*q) (sm : y < m q) :
    odds shortcutStep r y=21 ∧ (q%6561=6190 ∨ q%6561=1038) := by
  have run {N n : ℕ} (pass : groupCheck b N n=true) (dn : D ≤ N) (diff : N-D ≤ n)
      (upper : N≤51200) :
      3374331+120932352*q ≤ y ∨ (odds shortcutStep r y=21 ∧ Rare true (3374331+120932352*q)) := by
    have offset : N-1*(N-D)=D := by omega
    have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lo
    unfold groupCheck at pass
    refine sweep_sound pass diff (by rw [offset];exact ok) (by omega) paid ?_
    omega
  have result : 3374331+120932352*q ≤ y ∨
      (odds shortcutStep r y=21 ∧ Rare true (3374331+120932352*q)) := by
    by_cases h : b=7
    · subst b
      norm_num at bd
      have pass := boundedM ⟨D-1, by omega⟩
      dsimp only at pass
      rw [Nat.sub_add_cancel pd] at pass
      exact run pass le_rfl (by omega) (by omega)
    · have h8 : 8 ≤ b := by omega
      have pass := largeM ⟨b-8,by omega⟩
      dsimp only at pass
      rw [Nat.add_sub_of_le h8] at pass
      rw [show b-7=b-8+1 by omega,pow_succ] at bd
      have ub := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : b-8≤10)
      exact run pass (by omega) (by omega) (by omega)
  rcases result with h | ⟨e,w⟩
  · exact (sm.not_ge h).elim
  obtain ⟨u,hu⟩ := (show ∃ u, 3374331+120932352*q = 748574633211+793437161472*u ∨
      3374331+120932352*q = 125531155707+793437161472*u from w)
  exact ⟨e,by omega⟩

private theorem scan_t {b D r q y : ℕ} (lo : 4 ≤ b) (hi : b≤13) (pd : 0 < D)
    (bd : D≤2^(b-4)) (ok : cutT b D=true) (steps : r+b≤30)
    (paid : odds shortcutStep r y≤17)
    (hit : shortcutStep^[r] y=2^b*44486-D+(2^b*3^13)*q) (sm : y < t q) :
    odds shortcutStep r y=17 ∧ q%81=74 := by
  have pass := allT ⟨b-4,by omega⟩ ⟨D-1,(show D-1<2^(b-4) by omega)⟩
  dsimp only at pass
  rw [Nat.add_sub_of_le lo,Nat.sub_add_cancel pd] at pass
  simp only [rowT,ok,Bool.not_true,Bool.false_or] at pass
  rcases rare_sound pass (by omega) paid hit with h | ⟨e,w⟩
  · exact (sm.not_ge h).elim
  obtain ⟨u,hu⟩ := (show ∃ u, 394983+14155776*q=1047922407+1146617856*u from w)
  exact ⟨e,by omega⟩

private theorem range_m {b D : ℕ} (lo : 7 ≤ b) (hi : b≤18) (wd : W D+16≤7*b) :
    D≤25*2^(b-7) := by
  by_contra! gt
  have finite : ∀ j : Fin 12, 2^(7*(7+j.val)-15) ≤ 3*(25*2^j.val+1)^7 := by
    decide +kernel
  have bound := finite ⟨b-7,by omega⟩
  dsimp only at bound
  rw [Nat.add_sub_of_le lo] at bound
  have pos : 0 < D := by omega
  have large : 7*b-15 ≤ W D := (Nat.le_log2 (show 3*D^7 ≠ 0 by positivity)).mpr
    (bound.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left gt 7)))
  omega

private theorem root_eq {H n q b D z : ℕ} (eq : 2^H*n=44486+3^13*q)
    (ys : z+D=2^(H+b)*n) (bd : D≤51200) (low : 4 ≤ b) :
    z=2^b*44486-D+(2^b*3^13)*q := by
  rw [pow_add,mul_right_comm,eq,mul_comm _ (2^b),mul_add,← mul_assoc (2^b)] at ys
  have pos := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) low
  omega

private theorem offset_bound {H b n q e D d : ℕ}
    (big : 40 ≤ e) (pn : 0 < n) (hd : d≤136)
    (eq : 2^H*n=44486+3^13*q) (cost' : 2^(e+4)*D ≤ 2^(H+b)*d) :
    32*D ≤ 2^b*(44486+3^13*q) := by
  have est := tiny_offset cost' hd big (le_refl _) pn
  rw [Nat.sub_self,pow_zero,one_mul,pow_add,mul_right_comm,eq,mul_comm _ (2^b)] at est
  exact est

/-- A smaller visitor at the signed endpoint of m must have at least
twenty-six odd steps beyond the long-cycle count. -/
theorem right_classify {H n q l i L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (small : y < m q) (hit : shortcutStep^[L] y=shortcutStep^[H+11] (m q)) :
    7*l+k i+26 ≤ odds shortcutStep L y ∧
      (odds shortcutStep L y=7*l+k i+26 → q%6561=6190 ∨ q%6561=1038) := by
  have prev := right_barrier big pn eq hi align small hit
  by_cases le : odds shortcutStep L y ≤ 7*l+k i+26
  case neg => omega
  obtain ⟨r,j,len,oj,total⟩ := split_at prev.le
  have cap : odds shortcutStep r y≤21 := by omega
  obtain ⟨pd,hd,_⟩ := phase_bounds hi
  have st : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m,← align,mul_assoc,mul_left_comm (2^H),eq]
    unfold X
    ring
  have first := phase hi (by omega : 0<81*n) st
  rw [← align,← iterate_add_apply,← hit,len,Nat.add_comm r j,iterate_add_apply] at first
  let z := shortcutStep^[r] y
  have endpt : shortcutStep^[j] z+d i=3^(odds shortcutStep j z)*n := by
    unfold z
    rw [first,oj,show 7*l+k i+5=7*l+k i+1+4 by omega, pow_add (3:ℕ) _ 4,mul_assoc]
    rfl
  obtain ⟨D,pD,ys,last,odd⟩ := shadow pd endpt
  change odds shortcutStep j z=_ at oj
  rw [oj] at odd
  have bound := length_bound hi last
  rw [odd] at bound
  obtain ⟨b,jb⟩ := Nat.exists_eq_add_of_le (by omega : H ≤ j)
  subst j
  have lo : 7 ≤ b := by omega
  have cost' := cost (H+b) D
  rw [last,odd] at cost'
  have offset := offset_bound (e:=7*l+k i+1) (by omega) pn hd eq cost'
  have zval : z+D=2^b*(44486+3^13*q) := by
    rw [ys,pow_add,mul_right_comm,eq,mul_comm]
  obtain ⟨high,clock⟩ := rare_bound_m cap rfl small zval offset lo
  obtain ⟨_,pot⟩ := potential (L:=H+b) (D:=D) (by rw [last]; exact outside hi)
  rw [last,odd] at pot
  have pw := phase_w hi
  have wd : W D+16≤7*b := by omega
  have bd := range_m lo high wd
  have ub : D≤51200 := bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (by omega : b-7≤11)))
  have admit : validM b D=true := by
    rw [align] at last odd
    have temp := cut_ok (by omega) hi last odd
    simp only [cut,decide_eq_true_eq] at temp
    simp only [validM,decide_eq_true_eq]
    refine ⟨temp.1,temp.2.1,temp.2.2.1,temp.2.2.2.1,temp.2.2.2.2.1,?_⟩
    simp only [walk_eq]
    exact fun loop => by
      have hh := rare_loop (by omega) hi last odd
      simp only [walk_eq] at hh
      exact hh loop
  obtain ⟨use,cls⟩ := scan_m lo high pD bd admit clock cap (root_eq eq ys ub (by omega)) small
  exact ⟨by omega,fun _ => cls⟩

/-- The first endpoint obeys the corresponding strengthened bound. -/
theorem left_classify {H n q L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q)
    (small : y < t q) (hit : shortcutStep^[L] y=shortcutStep^[H+19] (t q)) :
    H+21 ≤ odds shortcutStep L y ∧ (odds shortcutStep L y=H+21 → q%81=74) := by
  have prev := left_barrier big pn eq small hit
  by_cases le : odds shortcutStep L y ≤ H+21
  case neg => omega
  obtain ⟨r,j,len,oj,total⟩ := split_at prev.le
  have cap : odds shortcutStep r y≤17 := by omega
  have start : shortcutStep^[19] (t q) + 1 = 2^H*(81*n) := by
    rw [start_t,mul_left_comm,eq]
    unfold X
    ring
  let z := shortcutStep^[r] y
  have endpt : shortcutStep^[j] z+1=3^(odds shortcutStep j z)*n := by
    unfold z
    rw [oj,← iterate_add_apply, Nat.add_comm j r,← len,hit,iterate_add_apply,
      show shortcutStep^[19] (t q) = 2^H*(81*n)-1 by omega,pow_add,mul_assoc]
    exact shortcutIterate_two_pow_mul_sub_one_add_one H (by omega : 0<81*n)
  obtain ⟨D,pD,ys,last,odd⟩ := shadow (by decide : 0<1) endpt
  change odds shortcutStep j z=_ at oj
  rw [oj] at odd
  have bound := odds_le F j D
  obtain ⟨b,jb⟩ := Nat.exists_eq_add_of_le (by omega : H ≤ j)
  subst j
  have lo : 4 ≤ b := by omega
  have cost' := cost (H+b) D
  rw [last,odd] at cost'
  have offset := offset_bound (e:=H) (by omega) pn (by decide : 1≤136) eq cost'
  have zval : z+D=2^b*(44486+3^13*q) := by
    rw [ys,pow_add,mul_right_comm,eq,mul_comm]
  obtain ⟨high,clock⟩ := rare_bound_t cap rfl small zval offset
  have bd : D≤2^(b-4) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0<2^(H+4))).mp
    rwa [← pow_add, show H+4+(b-4)=H+b by omega, ← Nat.mul_one (2^(H+b))]
  have ub : D≤512 := bd.trans (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (by omega : b-4≤9))
  have admit := cutT_ok big ub last odd
  obtain ⟨use,cls⟩ := scan_t lo high pD bd admit clock cap (root_eq eq ys (by omega) lo) small
  exact ⟨by omega,fun _ => cls⟩

#print axioms right_classify
#print axioms left_classify
end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open PairedInitialClocks PairedSuffix

/-- The first j parities, hence their sum, only depend on the residue modulo 2^j. -/
private theorem sharp_odds (j z b : ℕ) :
    odds shortcutStep j (2^j*z+b) = odds shortcutStep j b := by
  induction j generalizing z b with
  | zero => rfl
  | succ j ih =>
    have splitAt : 2^(j+1)*z+b = 2^1*(2^j*z)+b := by ring
    have step : shortcutStep (2^(j+1)*z+b) =
        2^j*(oddFactor 1 b*z)+shortcutStep b := by
      rw [splitAt]
      change shortcutStep^[1] (2^1*(2^j*z)+b) = _
      rw [affine, mul_left_comm (oddFactor 1 b)]
      rfl
    rw [odds, odds, step, ih, splitAt]
    omega

theorem sharp_t {q : ℕ} (hq : q%81=74) :
    ∃ y : ℕ, 0 < y ∧ y < PairedInitialClocks.t q ∧
      shortcutStep^[26] y = 2^4*(44486+3^13*q)-1 ∧ odds shortcutStep 26 y=17 := by
  refine ⟨981319199+1073741824*(q/81), by omega, by unfold t; omega, ?_⟩
  rw [show 981319199+1073741824*(q/81) = 2^26*(16*(q/81))+981319199 by norm_num; omega,
    affine, sharp_odds, show oddFactor 26 981319199 = 129140163 by rfl,
    show shortcutStep^[26] 981319199 = 1888390207 by rfl]
  exact ⟨by omega, rfl⟩

theorem sharp_m {q : ℕ} (hq : q%6561=6190) :
    ∃ y : ℕ, 0 < y ∧ y < PairedInitialClocks.m q ∧
      shortcutStep^[39] y = shortcutStep^[11] (PairedInitialClocks.m q) ∧
      odds shortcutStep 39 y=26 := by
  refine ⟨518671517695+549755813888*(q/6561), by omega, by unfold m; omega, ?_⟩
  have hit := start_m q
  unfold X at hit
  rw [show 518671517695+549755813888*(q/6561) = 2^39*(q/6561)+518671517695 by norm_num; omega,
    affine, sharp_odds, show oddFactor 39 518671517695 = 2541865828329 by decide +kernel,
    show shortcutStep^[39] 518671517695 = 2398143636967 by decide +kernel]
  exact ⟨by omega, by decide +kernel⟩

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks PairedSuffix

private theorem sharp_add (j r x : ℕ) :
    odds shortcutStep (j+r) x =
      odds shortcutStep j (shortcutStep^[r] x) + odds shortcutStep r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, odds, ih, iterate_succ_apply, odds, add_assoc]

private theorem sharp_streak (j : ℕ) {n : ℕ} (pn : 0 < n) :
    odds shortcutStep j (2^j*n-1)=j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    have pos : 0 < 2^j*n := by positivity
    have parity : (2^(j+1)*n-1)%2=1 := by rw [pow_succ, mul_right_comm]; omega
    have first : shortcutStep (2^(j+1)*n-1)=2^j*(3*n)-1 := by
      rw [shortcutStep_of_mod_two_eq_one parity, pow_succ, mul_right_comm (2^j) 2,
        mul_left_comm (2^j) 3]
      omega
    rw [odds, first, parity, ih (by positivity)]

private theorem sharp_slope (j x : ℕ) :
    oddFactor j x = 3^(odds shortcutStep j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [oddFactor, odds, ih, pow_add]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]

/-- Evaluating the phase formula at two adjacent multipliers recovers
the exact power of three in the slope. -/
private theorem sharp_phase {l i x U : ℕ} (hi : i<11) (pos : 0 < U)
    (start : x+41=3*2^(11*l+i)*U) :
    odds shortcutStep (11*l+i) x = 7*l+k i := by
  have a := phase hi pos start
  have b := phase (l:=l) (x:=2^(11*l+i)*3+x) hi (show 0 < U+1 by omega)
    (by rw [add_assoc, start]; ring)
  rw [affine, sharp_slope, mul_add (3^_) U 1, mul_one] at b
  rw [pow_succ] at a b
  apply (Nat.pow_right_inj (by decide : 1 < (3:ℕ))).mp
  omega

theorem attained_t {H n q : ℕ} (pn : 0 < n) (eq : 2^H*n=44486+3^13*q)
    (hq : q%81=74) :
    ∃ y L, 0 < y ∧ y < PairedInitialClocks.t q ∧
      shortcutStep^[L] y = shortcutStep^[H+19] (PairedInitialClocks.t q) ∧
      odds shortcutStep L y=H+21 := by
  obtain ⟨y,py,ty,meet,count⟩ := sharp_t hq
  rw [← eq, ← mul_assoc, ← pow_add, Nat.add_comm 4 H] at meet
  have a : shortcutStep^[19] (t q)+1 = 2^H*(81*n) := by
    rw [start_t, mul_left_comm, eq]
    unfold X
    ring
  refine ⟨y,(H+4)+26,py,ty,?_,?_⟩
  · rw [iterate_add_apply shortcutStep H 19, iterate_add_apply, meet,
      show shortcutStep^[19] (t q) = 2^H*(81*n)-1 by omega]
    apply Nat.add_right_cancel (m:=1)
    rw [shortcutIterate_two_pow_mul_sub_one_add_one _ pn,
      shortcutIterate_two_pow_mul_sub_one_add_one _ (by positivity), pow_add, mul_assoc]
    rfl
  · rw [sharp_add, meet, count, sharp_streak _ pn]

theorem attained_m {H n q l i : ℕ} (pn : 0 < n) (eq : 2^H*n=44486+3^13*q)
    (hi : i<11) (align : H=11*l+i) (hq : q%6561=6190) :
    ∃ y L, 0 < y ∧ y < PairedInitialClocks.m q ∧
      shortcutStep^[L] y = shortcutStep^[H+11] (PairedInitialClocks.m q) ∧
      odds shortcutStep L y=7*l+PairedSuffix.k i+26 := by
  obtain ⟨y,py,my,meet,count⟩ := sharp_m hq
  have start : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m, ← align, mul_assoc, mul_left_comm (2^H), eq]
    unfold X
    ring
  refine ⟨y,H+39,py,my,?_,?_⟩
  · rw [iterate_add_apply, meet, iterate_add_apply]
  · rw [sharp_add, meet, count, align, sharp_phase hi (by positivity) start]

end CollatzConjecture.NegBarrier


namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks PairedSuffix

private theorem special29 {q : ℕ} (hq : q%6561=1038) :
    ∃ y : ℕ, 0 < y ∧ y < m q ∧ shortcutStep^[29] y + 165 = 2^10*(44486+3^13*q) ∧
      odds shortcutStep 29 y=21 := by
  refine ⟨86977880575+549755813888*(q/6561), by omega, by unfold m; omega, ?_⟩
  rw [show 86977880575+549755813888*(q/6561) = 2^29*(1024*(q/6561))+86977880575
        by norm_num; omega, affine, sharp_odds,
    show oddFactor 29 86977880575 = 10460353203 by decide +kernel,
    show shortcutStep^[29] 86977880575 = 1694670602075 by decide +kernel]
  exact ⟨by omega, by decide +kernel⟩

/-- The offset −165 reaches −41 after 32 steps with 19 odd inputs. -/
private theorem special32 {x z : ℕ} (hx : x+165 = 2^32*z) :
    shortcutStep^[32] x + 41 = 3^19*z ∧ odds shortcutStep 32 x=19 := by
  norm_num at hx
  rw [show x = 2^32*(z-1)+4294967131 by norm_num; omega, affine, sharp_odds,
    show oddFactor 32 4294967131 = 1162261467 by decide +kernel,
    show shortcutStep^[32] 4294967131 = 1162261426 by decide +kernel]
  exact ⟨by omega, by decide +kernel⟩

theorem attained_m2 {H n q l i : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i) (hq : q%6561=1038) :
    ∃ y L, 0 < y ∧ y < PairedInitialClocks.m q ∧
      shortcutStep^[L] y=shortcutStep^[H+11] (PairedInitialClocks.m q) ∧
      odds shortcutStep L y=7*l+PairedSuffix.k i+26 := by
  obtain ⟨y,py,my,hit29,num29⟩ := special29 hq
  have start29 : shortcutStep^[29] y+165=2^32*(2^(11*(l-2)+i)*n) := by
    rw [hit29, ← eq, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
      show 10+H=32+(11*(l-2)+i) by omega]
  obtain ⟨hit32,num32⟩ := special32 start29
  have start61 : shortcutStep^[61] y+41 = 3*2^(11*(l-2)+i)*(3^18*n) := by
    rw [show 61=32+29 by rfl, iterate_add_apply, hit32]
    ring
  have start11 : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m, ← align, mul_assoc, mul_left_comm (2^H), eq]
    unfold X
    ring
  refine ⟨y,11*(l-2)+i+61,py,my,?_,?_⟩
  · rw [iterate_add_apply, iterate_add_apply shortcutStep H 11, align]
    apply Nat.add_right_cancel (m := d i)
    rw [phase hi (by positivity) start61, phase hi (by positivity) start11,
      show 7*l+k i+1=7*(l-2)+k i+1+14 by omega, pow_add (3:ℕ) _ 14]
    ring
  · rw [sharp_add, sharp_phase hi (by positivity) start61,
      show 61=32+29 by rfl, sharp_add, num32, num29]
    omega

end CollatzConjecture.NegBarrier

namespace CollatzConjecture.NegBarrier
open Function PairedInitialClocks PairedSuffix

def Cheapest (x clock amount : ℕ) : Prop :=
  ∃ y L : ℕ, 0 < y ∧ y < x ∧ shortcutStep^[L] y=shortcutStep^[clock] x ∧
    odds shortcutStep L y=amount

theorem first_iff {H n q : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) :
    Cheapest (t q) (H+19) (H+21) ↔ q%81=74 := by
  constructor
  · rintro ⟨y,L,_,small,hit,od⟩
    exact (left_classify big pn eq small hit).2 od
  · exact attained_t pn eq

theorem second_iff {H n q l i : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i) :
    Cheapest (m q) (H+11) (7*l+k i+26) ↔ q%6561=6190 ∨ q%6561=1038 := by
  constructor
  · rintro ⟨y,L,_,small,hit,od⟩
    exact (right_classify big pn eq hi align small hit).2 od
  · exact fun h => h.elim (attained_m pn eq hi align) (attained_m2 big pn eq hi align)

/-- The two separate lower bounds cannot both be attained at one input. -/
theorem joint_gap {H n q l i j b y z : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (yt : y < t q) (zm : z < m q)
    (one : shortcutStep^[j] y=shortcutStep^[H+19] (t q))
    (two : shortcutStep^[b] z=shortcutStep^[H+11] (m q)) :
    H+7*l+k i+48 ≤ odds shortcutStep j y + odds shortcutStep b z := by
  obtain ⟨low,tc⟩ := left_classify big pn eq yt one
  obtain ⟨high,mc⟩ := right_classify big pn eq hi align zm two
  omega

#print axioms first_iff
#print axioms second_iff
#print axioms joint_gap
end CollatzConjecture.NegBarrier
