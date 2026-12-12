import Collatz.Community.Ledger.MixedLateTernary
namespace CollatzConjecture.MixedLateMargins
open Function MixedBundleTrajectory
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall

private theorem ratio {c x y h n : ℕ} (xy : x ≤ y) (hn : h ≤ n)
    (base : c*x^h ≤ y^h) : c*x^n ≤ y^n := by
  obtain ⟨t,eq⟩:=Nat.exists_eq_add_of_le hn
  rw [eq,pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_left xy t)

theorem slow (k R : ℕ) (fit : 24*R+192 ≤ k) :
    2^(2*R+16)*2^(11*k) ≤ 3^(7*k) := by
  let p:=R+8
  have lift:=Nat.pow_le_pow_left (by decide +kernel : 4*2048^24 ≤ (2187:ℕ)^24) p
  rw [mul_pow,←pow_mul,←pow_mul] at lift
  have ext:=ratio (x:=2048) (y:=2187) (h:=24*p) (n:=k) (by decide)
    (by dsimp [p];omega) lift
  change 4^p*((2:ℕ)^11)^k ≤ ((3:ℕ)^7)^k at ext
  rw [←pow_mul,←pow_mul] at ext
  have coeff : (4:ℕ)^p=2^(2*R+16) := by
    change ((2:ℕ)^2)^p=_
    rw [←pow_mul];exact congrArg (fun i : ℕ=>2^i) (by dsimp [p];omega)
  rwa [coeff] at ext

theorem fast (d R : ℕ) (fit : 2*R+24 ≤ d) :
    2187*2^R*2^d < 3^d := by
  let p:=R+12
  have lift:=Nat.pow_le_pow_left (by decide : (2:ℕ)*(2^2)≤3^2) p
  rw [mul_pow,←pow_mul,←pow_mul] at lift
  have ext:=ratio (x:=2) (y:=3) (h:=2*p) (n:=d) (by decide) (by dsimp [p];omega) lift
  have cheap : 2187*2^R < (2:ℕ)^p := by
    dsimp only [p];rw [pow_add]
    have h:=Nat.mul_lt_mul_of_pos_right (by decide : 2187<2^12) (Nat.two_pow_pos R)
    simpa only [Nat.mul_comm] using h
  exact (Nat.mul_lt_mul_of_pos_right cheap (Nat.two_pow_pos d)).trans_le ext

theorem simple (x i : ℕ) : shortcutStep^[i] x+1 ≤ 2^i*(x+1) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have step : shortcutStep x+1 ≤ 2*(x+1) := by simp only [shortcutStep,Nat.even_iff];split <;> omega
    rw [iterate_succ_apply,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ step)

theorem exit (k : ℕ) :
    shortcutStep^[a k] (B k 1)=3^(11*k+5)-1 ∧
    shortcutStep^[a k] (9*B k 1-1)=3^(7*k+6)-17 := by
  simpa only [Nat.mul_one] using endpoints k 1 (by decide)

theorem high_small {k i q R : ℕ} (fit : 24*R+192 ≤ k) (qR : q ≤ R) (iq : i ≤ q+6) :
    shortcutStep^[i] (B k 1) < shortcutStep^[q] (3^(7*k+6)-17) := by
  let b:=B k 1
  let U:=(3:ℕ)^(7*k+6)-17
  have bp:=Nat.two_pow_pos (a k)
  have head : b+1 ≤ 2^(a k) := by dsimp [b,B];rw [Nat.mul_one];omega
  have bound:=Nat.mul_le_mul_left (2^q) ((simple b i).trans (Nat.mul_le_mul_left _ head))
  rw [←Nat.mul_assoc,←pow_add,←pow_add] at bound
  have power : (2:ℕ)^(q+i+a k) ≤ 2^(2*R+16)*2^(11*k) := by
    rw [←pow_add];apply Nat.pow_le_pow_right (by decide);dsimp [a];omega
  have cap : (3:ℕ)^(7*k) < U := by
    have pos:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=7*k)
    dsimp [U];rw [pow_add (3:ℕ) (7*k) 6];omega
  have gap:=bound.trans_lt ((power.trans (slow k R fit)).trans_lt (cap.trans_le (minimum U q)))
  exact (Nat.lt_succ_self _).trans (Nat.lt_of_mul_lt_mul_left gap)
#print axioms slow
#print axioms fast
#print axioms high_small
end CollatzConjecture.MixedLateMargins

namespace CollatzConjecture.MixedLateCrossing
open Function MixedBundleTrajectory MixedLateMargins
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private low from Collatz.Community.Ledger.MixedBundleTrajectory

def L (k : ℕ) := 3^(11*k+5)-1
def U (k : ℕ) := 3^(7*k+6)-17

private theorem spread (k s : ℕ) (sm : s+2 ≤ 4*k) : 3^s*(U k+1) < L k := by
  have hp:=Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 3 ≤ 7*k+6)
  have cap : U k+1 ≤ (3:ℕ)^(7*k+6) := by unfold U;omega
  have mid:=Nat.mul_le_mul_left ((3:ℕ)^s) cap
  rw [←pow_add] at mid
  have inc:=Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : s+(7*k+6) ≤ 11*k+4)
  have pos:=Nat.pow_pos (by decide : 0 < (3:ℕ)) (n:=11*k+4)
  have pw : (3:ℕ)^(11*k+5)=3^(11*k+4)*3 := pow_succ _ _
  unfold L;rw [pw];omega

/-- Excludes early lower versus post-exponent upper, using the ternary
valuation bound for large lower times and size for the complementary times. -/
theorem first (k R i q : ℕ) (fit : 24*R+192 ≤ k) (early : i ≤ a k) (late : q ≤ R) :
    shortcutStep^[i] (B k 1) ≠ shortcutStep^[q] (U k) := by
  by_cases small : i ≤ q+6
  · exact (high_small fit late small).ne
  have lo:=(low k 1 i (by decide) (by omega) early).1
  simp only [Nat.mul_one] at lo
  have prod : 0 < (3:ℕ)^(i-5)*(3*2^(a k-i)) := by positivity
  have pow : 3^(q+3) ∣ 3^((i-5)+1) := Nat.pow_dvd_pow 3 (by omega)
  have dvd : 3^(q+3) ∣ shortcutStep^[i] (B k 1)+1 := by
    rw [lo,Nat.sub_add_cancel prod,←Nat.mul_assoc,←pow_succ]
    exact dvd_mul_of_dvd_left pow _
  intro same
  rw [same] at dvd
  exact MixedLateTernary.upper_valuation (7*k+6) q (by omega) dvd

/-- Both clocks may independently continue past the exponent. -/
theorem both (k R p q : ℕ) (fit : R+2 ≤ 4*k) (lp : p ≤ R) (lq : q ≤ R) :
    shortcutStep^[q] (U k)+1 < shortcutStep^[p] (L k) := by
  have lo:=(minimum (L k) p).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lp))
  have extra:=Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (R-q)
  have hi : 2^R*(shortcutStep^[q] (U k)+1) ≤ 3^R*(U k+1) := by
    have a:=Nat.mul_le_mul extra (upper_bound (U k) q)
    simpa only [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel lq] using a
  exact Nat.lt_of_mul_lt_mul_left (hi.trans_lt ((spread k R fit).trans_le lo))

/-- Excludes every early upper versus post-exponent lower, including
different clocks which straddle the transition. -/
theorem second (k R p j : ℕ) (fit : 24*R+192 ≤ k) (lp : p ≤ R) (early : j ≤ a k) :
    shortcutStep^[j] (9*B k 1-1) < shortcutStep^[p] (L k) := by
  let d:=a k-j
  let z:=9*B k 1-1
  let Y:=shortcutStep^[j] z
  have time : d+j=a k := Nat.sub_add_cancel early
  have pos:=Nat.two_pow_pos (a k)
  have slowLo:=minimum (L k) p
  by_cases near : d ≤ k
  · have up:=minimum Y d
    have tail : shortcutStep^[d] Y=U k := by
      change shortcutStep^[d] (shortcutStep^[j] (9*B k 1-1))=_
      rw [←iterate_add_apply,time];exact (exit k).2
    rw [tail] at up
    have h:=Nat.mul_le_mul_left (2^p) up
    rw [←Nat.mul_assoc,←pow_add] at h
    have mul:=Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (p+d)
    have zsmall:=Nat.mul_le_mul mul (Nat.le_succ (U k))
    exact Nat.lt_of_mul_lt_mul_left (h.trans_lt (zsmall.trans_lt ((spread k (p+d) (by omega)).trans_le slowLo)))
  have large : 2*R+24 ≤ d-5 := by omega
  have f:=fast (d-5) R large
  have pR:=Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lp
  have room : 9*2^p*2^d < 3^(d-5) := by
    have eq : (2:ℕ)^d=2^(d-5)*32 := by rw [show d=(d-5)+5 by omega] <;> simp only [Nat.add_sub_cancel,pow_add] <;> rfl
    have sm : 9*2^p*32 ≤ 2187*2^R := by omega
    calc
      _ = (9*2^p*32)*2^(d-5) := by rw [eq];ring
      _ ≤ 2187*2^R*2^(d-5) := Nat.mul_le_mul_right _ sm
      _ < _ := f
  have hgap:=Nat.mul_lt_mul_of_pos_left room (Nat.pow_pos (by decide : 0 < (3:ℕ)) (n:=j))
  rw [←pow_add,show j+(d-5)=11*k+4 by dsimp only [d,a] at *;omega] at hgap
  have exp : (2:ℕ)^(a k)=2^j*2^d := by rw [←pow_add];exact congrArg (fun e : ℕ=>2^e) (by omega)
  have upper : z+1 ≤ 9*2^(a k) := by dsimp [z,B];rw [Nat.mul_one];omega
  have cap:=(upper_bound z j).trans (Nat.mul_le_mul_left _ upper)
  have step : 2^j*(2^p*(Y+1)) ≤ 2^j*(3^j*(9*2^p*2^d)) := by
    calc
      _ = 2^p*(2^j*(Y+1)) := by ring
      _ ≤ 2^p*(3^j*(9*2^(a k))) := Nat.mul_le_mul_left _ cap
      _ = _ := by rw [exp];ring
  have prior:=Nat.le_of_mul_le_mul_left step (Nat.two_pow_pos _)
  have final : 3^(11*k+4) ≤ L k := by
    have h:=Nat.pow_pos (by decide : 0 < (3:ℕ)) (n:=11*k+4)
    unfold L;rw [show (3:ℕ)^(11*k+5)=3^(11*k+4)*3 from pow_succ _ _];omega
  have lt:=Nat.lt_of_mul_lt_mul_left (prior.trans_lt (hgap.trans_le (final.trans slowLo)))
  exact (Nat.lt_succ_self Y).trans lt

#print axioms first
#print axioms both
#print axioms second
end CollatzConjecture.MixedLateCrossing

namespace CollatzConjecture.MixedLateSquare
open Function MixedLateCrossing MixedLateMargins MixedBundleTrajectory

def grade (t : ℕ) := 73+6*t
def exponent (t : ℕ) := a (grade t)
def source (t : ℕ) := B (grade t) 1

theorem origin (t : ℕ) : exponent t=CommonRankMixedCentre.a t ∧ source t=CommonRankMixedCentre.B t := by
  have ex : exponent t=CommonRankMixedCentre.a t := by unfold exponent a grade CommonRankMixedCentre.a;omega
  refine ⟨ex,?_⟩
  unfold source B CommonRankMixedCentre.B
  rw [Nat.mul_one];change 2^(exponent t)-12=_;rw [ex]

private theorem past {x y h j : ℕ} (endVal : shortcutStep^[h] x=y) (late : h ≤ j) :
    shortcutStep^[j] x=shortcutStep^[j-h] y := by
  conv_lhs => rw [show j=(j-h)+h by omega,iterate_add_apply,endVal]

/-- All four regions of the expanded independent-clock square. -/
theorem rectangle (t R i j : ℕ) (fit : 24*R+192 ≤ grade t)
    (li : i ≤ exponent t+R) (lj : j ≤ exponent t+R) :
    shortcutStep^[i] (source t) ≠ shortcutStep^[j] (9*source t-1) := by
  let k:=grade t
  have lo : shortcutStep^[exponent t] (source t)=L k := (exit k).1
  have hi : shortcutStep^[exponent t] (9*source t-1)=U k := (exit k).2
  by_cases ei : i ≤ exponent t
  · by_cases ej : j ≤ exponent t
    · obtain ⟨a,b⟩:=origin t
      rw [b];rw [a] at ei ej
      exact CommonRankIndependentWall.rectangle t i j ei ej
    rw [past hi (by omega : exponent t ≤ j)]
    exact first k R i (j-exponent t) fit ei (by omega)
  rw [past lo (by omega : exponent t ≤ i)]
  by_cases ej : j ≤ exponent t
  · exact (second k R (i-exponent t) j fit (by omega) ej).ne'
  rw [past hi (by omega : exponent t ≤ j)]
  have h:=both k R (i-exponent t) (j-exponent t) (by dsimp only [k];omega) (by omega) (by omega)
  omega

theorem floor (t R i : ℕ) (fit : 24*R+192 ≤ grade t) (clock : i ≤ exponent t+R) :
    source t ≤ 32*shortcutStep^[i] (source t) := by
  by_cases e : i ≤ exponent t
  · exact early_floor _ _ _ (by decide) e
  have ex : i-exponent t+2 ≤ 4*grade t := by omega
  have q:=(MixedBundleTrajectory.late (grade t) 1 (i-exponent t) (by decide) ex).1
  change source t ≤ shortcutStep^[exponent t+(i-exponent t)] (source t) at q
  rw [show exponent t+(i-exponent t)=i by omega] at q;omega

/-- The amount added to the bit-length clock can itself exceed every
fixed number; in this family it grows linearly with the input exponent. -/
theorem cofinal (N : ℕ) : ∃ t, N < source t ∧ 24*N+192 ≤ grade t ∧
    (∀ i ≤ exponent t+N, ∀ j ≤ exponent t+N,
       shortcutStep^[i] (source t) ≠ shortcutStep^[j] (9*source t-1)) := by
  let t:=4*N+20
  have fit : 24*N+192 ≤ grade t := by dsimp [t,grade];omega
  have h:=Nat.lt_two_pow_self (n:=exponent t)
  have wide : N < source t := by
    change N<2^(exponent t)*1-12
    rw [Nat.mul_one];dsimp [exponent,a,grade,t] at h ⊢;omega
  exact ⟨t,wide,fit,fun i li j lj => rectangle t N i j fit li lj⟩
#print axioms rectangle
#print axioms floor
#print axioms cofinal
end CollatzConjecture.MixedLateSquare
