import Collatz.Ledger.TriplingRationalFiveCycle
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.PhysicalBinaryRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-anchor replay to zero and the positive shortcut cycle

The signed prefix uses `shortcutRational_lift_numerator` from
TriplingRationalFiveCycle. The continuation permits either phase of the
positive cycle or the zero fixed point, at any odd denominator. Each arm
can retain its own prefix clock while using a common input precision.
-/

namespace CollatzConjecture.RationalCycleTowerPair

open Function

private theorem oddCount_add (M z : ℤ) (k l : ℕ) :
    shortcutRationalOddCount M (k+l) z = shortcutRationalOddCount M k z +
      shortcutRationalOddCount M l ((shortcutRationalNumeratorStep M)^[k] z) := by
  induction k generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ k ih =>
    rw [Nat.succ_add, shortcutRationalOddCount, shortcutRationalOddCount,
        iterate_succ_apply, ih]
    omega

private theorem oddCount_le (M z : ℤ) (k : ℕ) :
    shortcutRationalOddCount M k z ≤ k := by
  induction k generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ k ih =>
    rw [shortcutRationalOddCount]
    have h := ih (shortcutRationalNumeratorStep M z)
    split <;> omega

private theorem phase_steps {M : ℤ} (odd : M%2=1) :
    shortcutRationalNumeratorStep M 0 = 0 ∧
      shortcutRationalNumeratorStep M M = 2*M ∧
      shortcutRationalNumeratorStep M (2*M) = M := by
  unfold shortcutRationalNumeratorStep
  simp only [show (0:ℤ)%2=0 by decide, odd, show (1:ℤ) ≠ 0 by decide,
    show (2*M)%2=0 by omega, ite_true, ite_false, Int.zero_ediv]
  exact ⟨trivial, by omega, by omega⟩

/-- One positive lap uses one odd step, while a zero lap uses none. -/
def lapOdds (v h : ℕ) : ℕ := if v=0 then 0 else h

private theorem cycle_laps {M : ℤ} (odd : M%2=1) {v : ℕ} (phase : v≤2) (h : ℕ) :
    (shortcutRationalNumeratorStep M)^[2*h] (M*(v:ℤ)) = M*(v:ℤ) ∧
      shortcutRationalOddCount M (2*h) (M*(v:ℤ)) = lapOdds v h := by
  have s := phase_steps odd
  have even : (2*M)%2=0 := by omega
  have lap : (shortcutRationalNumeratorStep M)^[2] (M*(v:ℤ)) = M*(v:ℤ) ∧
      shortcutRationalOddCount M 2 (M*(v:ℤ)) = lapOdds v 1 := by
    have cases : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases cases with rfl | rfl | rfl
    · change shortcutRationalNumeratorStep M (shortcutRationalNumeratorStep M (M*0)) = M*0 ∧ _
      simp [s.1, shortcutRationalOddCount, lapOdds]
    · change shortcutRationalNumeratorStep M (shortcutRationalNumeratorStep M (M*1)) = M*1 ∧ _
      simp [s.2.1, s.2.2, shortcutRationalOddCount, lapOdds, odd, even]
    · change shortcutRationalNumeratorStep M (shortcutRationalNumeratorStep M (M*2)) = M*2 ∧ _
      simp [show M*2=2*M by ring, s.2.1, s.2.2, shortcutRationalOddCount, lapOdds, odd, even]
  induction h with
  | zero => simp [shortcutRationalOddCount, lapOdds]
  | succ h ih =>
    rw [show 2*(h+1)=2+2*h by omega]
    constructor
    · rw [iterate_add_apply, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, lap.1, ih.1]
    · rw [oddCount_add, lap.1, lap.2, ih.2]
      by_cases hz : v=0 <;> simp [lapOdds,hz,Nat.add_comm]

/-- A signed anchor landing at `v=0,1,2` gives the actual integer
endpoint. An input precision based on `D ≥ d` leaves exactly
`2^(D-d)` in this arm's final numerator. -/
theorem iterate_at {M x d D h a v : ℕ} {A : ℤ}
    (odd : (M:ℤ)%2=1) (le : d≤D) (phase : v≤2)
    (start : (M:ℤ)*(x:ℤ)=A+2^(D+2*h)*(a:ℤ))
    (land : (shortcutRationalNumeratorStep (M:ℤ))^[d] A = (M:ℤ)*(v:ℤ)) :
    M*shortcutStep^[d+2*h] x = M*v+2^(D-d)*
      (3^(shortcutRationalOddCount (M:ℤ) d A + lapOdds v h)*a) := by
  obtain ⟨ret,count⟩ := cycle_laps odd phase h
  have whole : (shortcutRationalNumeratorStep (M:ℤ))^[d+2*h] A = (M:ℤ)*(v:ℤ) := by
    rw [Nat.add_comm d (2*h), iterate_add_apply, land, ret]
  have odds : shortcutRationalOddCount (M:ℤ) (d+2*h) A =
      shortcutRationalOddCount (M:ℤ) d A + lapOdds v h := by
    rw [oddCount_add, land, count]
  rw [show D+2*h=d+2*h+(D-d) by omega] at start
  exact_mod_cast shortcutRational_lift_numerator odd start whole odds

/-- The shared input stride may use the maximum of two different prefix
clocks. The upper displacement is three times the lower. -/
theorem iterate_pair {M x y d e h a v w : ℕ} {A C : ℤ}
    (odd : (M:ℤ)%2=1) (pv : v≤2) (pw : w≤2)
    (left : (shortcutRationalNumeratorStep (M:ℤ))^[d] A = (M:ℤ)*(v:ℤ))
    (right : (shortcutRationalNumeratorStep (M:ℤ))^[e] C = (M:ℤ)*(w:ℤ))
    (sx : (M:ℤ)*(x:ℤ)=A+2^(max d e+2*h)*(a:ℤ))
    (sy : (M:ℤ)*(y:ℤ)=C+2^(max d e+2*h)*(3*(a:ℤ))) :
    M*shortcutStep^[d+2*h] x = M*v+2^(max d e-d)*
      (3^(shortcutRationalOddCount (M:ℤ) d A+lapOdds v h)*a) ∧
    M*shortcutStep^[e+2*h] y = M*w+2^(max d e-e)*
      (3^(shortcutRationalOddCount (M:ℤ) e C+lapOdds w h)*(3*a)) := by
  have sy' : (M:ℤ)*(y:ℤ)=C+2^(max d e+2*h)*((3*a:ℕ):ℤ) := by
    push_cast
    exact sy
  exact ⟨iterate_at odd (le_max_left d e) pv sx left,
    iterate_at odd (le_max_right d e) pw sy' right⟩

private theorem endpoint_price_of_formula {M x v D d h a q B : ℕ}
    (mp : 0<M) (ap : 0<a) (phase : v≤2) (dle : d≤D) (qle : q≤d+h)
    (eq : M*x=M*v+2^(D-d)*(3^q*a))
    (cap : 196609*(3*3^(D+h)*a)≤M*B) :
    0<x ∧ 196609*x≤B := by
  let z := 2^(D-d)*(3^q*a)
  have zp : 0<z := by dsimp only [z]; positivity
  change M*x=M*v+z at eq
  have xp : 0<x := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at eq; omega
  have dv : M ∣ z := by
    have vle : v≤x := Nat.le_of_mul_le_mul_left (by omega : M*v≤M*x) mp
    refine ⟨x-v, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have mz : M≤z := Nat.le_of_dvd zp dv
  have vbound : M*v≤2*M := (Nat.mul_le_mul_left M phase).trans_eq (by ring)
  have zmax : z≤3^(D+h)*a := by
    calc
      z ≤ 3^(D-d)*(3^(d+h)*a) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) qle))
      _ = 3^(D+h)*a := by
        rw [show D+h=(D-d)+(d+h) by omega, pow_add, mul_assoc]
        ring
  have bound : M*x≤3*z := by omega
  have paid : M*(196609*x)≤M*B := calc
    _ = 196609*(M*x) := by ring
    _ ≤ 196609*(3*z) := Nat.mul_le_mul_left _ bound
    _ ≤ 196609*(3*3^(D+h)*a) := by
      rw [mul_assoc 3]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ zmax)
    _ ≤ _ := cap
  exact ⟨xp, Nat.le_of_mul_le_mul_left paid mp⟩

/-- A uniform original-price budget for both endpoints, independent of the
signed anchors and their parity traces. -/
theorem pair_prices {M x y d e h a v w B : ℕ} {A C : ℤ}
    (odd : (M:ℤ)%2=1) (ap : 0<a) (pv : v≤2) (pw : w≤2)
    (left : (shortcutRationalNumeratorStep (M:ℤ))^[d] A = (M:ℤ)*(v:ℤ))
    (right : (shortcutRationalNumeratorStep (M:ℤ))^[e] C = (M:ℤ)*(w:ℤ))
    (sx : (M:ℤ)*(x:ℤ)=A+2^(max d e+2*h)*(a:ℤ))
    (sy : (M:ℤ)*(y:ℤ)=C+2^(max d e+2*h)*(3*(a:ℤ)))
    (cap : 196609*(9*3^(max d e+h)*a)≤M*B) :
    (0<shortcutStep^[d+2*h] x ∧ 196609*shortcutStep^[d+2*h] x≤B) ∧
      (0<shortcutStep^[e+2*h] y ∧ 196609*shortcutStep^[e+2*h] y≤B) := by
  obtain ⟨lo,hi⟩ := iterate_pair odd pv pw left right sx sy
  have mp : 0<M := by omega
  have lap_le (n : ℕ) : lapOdds n h≤h := by unfold lapOdds; split <;> omega
  have cL : 196609*(3*3^(max d e+h)*a)≤M*B := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)).trans cap
    exact Nat.mul_le_mul_right _ (by decide : 3≤9)
  have cR : 196609*(3*3^(max d e+h)*(3*a))≤M*B := by
    simpa only [show 3*3^(max d e+h)*(3*a)=9*3^(max d e+h)*a by ring] using cap
  exact ⟨endpoint_price_of_formula mp ap pv (le_max_left d e)
    (Nat.add_le_add (oddCount_le _ _ _) (lap_le _)) lo cL,
    endpoint_price_of_formula mp (by omega) pw (le_max_right d e)
      (Nat.add_le_add (oddCount_le _ _ _) (lap_le _)) hi cR⟩

private theorem geometric_budget {C offset base n h : ℕ}
    (initial : C*3^base≤2^offset*4^base) (deep : 2*n+base≤h) :
    C*3^(n+h)≤2^(n+offset)*4^h := by
  have first (n : ℕ) : C*3^(n+(2*n+base))≤2^(n+offset)*4^(2*n+base) := by
    induction n with
    | zero => simpa only [mul_zero,zero_add] using initial
    | succ n ih =>
      rw [show n+1+(2*(n+1)+base)=n+(2*n+base)+3 by omega,
          show 2*(n+1)+base=(2*n+base)+2 by omega,
          show n+1+offset=(n+offset)+1 by omega,pow_add 3,pow_succ 2,pow_add 4]
      calc
        _ = (C*3^(n+(2*n+base)))*27 := by ring
        _ ≤ (2^(n+offset)*4^(2*n+base))*32 := Nat.mul_le_mul ih (by decide)
        _ = _ := by ring
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le deep
  calc
    _ = (C*3^(n+(2*n+base)))*3^j := by rw [←Nat.add_assoc,pow_add]; ring
    _ ≤ (2^(n+offset)*4^(2*n+base))*4^j :=
      Nat.mul_le_mul (first n) (Nat.pow_le_pow_left (by decide) j)
    _ = _ := by rw [pow_add]; ring

/-- Every integral tower perturbation of a nonnegative rational crest
whose two signed anchors land in the specified phases fits the original
physical price once the lap depth reaches this uniform threshold. -/
theorem crest_prices {M A s w d e h a vL vR : ℕ}
    (odd : (M:ℤ)%2=1) (wp : 0<w) (ap : 0<a) (pv : vL≤2) (pw : vR≤2)
    (left : (shortcutRationalNumeratorStep (M:ℤ))^[d] ((A:ℤ)-M) = (M:ℤ)*(vL:ℤ))
    (right : (shortcutRationalNumeratorStep (M:ℤ))^[e] (3*(A:ℤ)-M) = (M:ℤ)*(vR:ℤ))
    (deep : 2*(max d e+s)+56≤h)
    (crest : M*(3^(s+2)*w)=A+2^(max d e+2*h)*a) :
    let x := shortcutStep^[d+2*h] (3^(s+2)*w-1)
    let y := shortcutStep^[e+2*h] (3^(s+3)*w-1)
    (0<x ∧ 196609*x≤2*(2^s*w)) ∧ (0<y ∧ 196609*y≤2*(2^s*w)) := by
  let D := max d e
  let c := 3^(s+2)*w
  have cp : 1≤c := Nat.succ_le_of_lt (show 0<c by dsimp only [c]; positivity)
  have cint : (M:ℤ)*(c:ℤ)=(A:ℤ)+2^(D+2*h)*(a:ℤ) := by
    exact_mod_cast crest
  have sx : (M:ℤ)*((c-1:ℕ):ℤ)=(A:ℤ)-M+2^(D+2*h)*(a:ℤ) := by
    rw [Nat.cast_sub cp,mul_sub,cint]
    ring
  have sy : (M:ℤ)*((3*c-1:ℕ):ℤ)=3*(A:ℤ)-M+2^(D+2*h)*(3*(a:ℤ)) := by
    rw [Nat.cast_sub (by omega : 1≤3*c)]
    push_cast
    rw [show (M:ℤ)*(3*(c:ℤ)-1)=3*((M:ℤ)*(c:ℤ))-M by ring,cint]
    ring
  have stride : (2:ℕ)^(D+2*h)=2^D*4^h := by rw [pow_add,pow_mul];rfl
  have disp : 2^(D+2*h)*a≤M*c := by
    change M*c=A+2^(D+2*h)*a at crest
    rw [crest]
    exact Nat.le_add_left ..
  have scale :
      196609*81*3^((D+s)+h)≤2^((D+s)+1)*4^h :=
    geometric_budget (base:=56) (by decide) deep
  have cap : 196609*(9*3^(D+h)*a)≤M*(2*(2^s*w)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0<(2:ℕ)^(D+2*h) by positivity)
    calc
      (2^(D+2*h))*(196609*(9*3^(D+h)*a)) =
          (196609*9*3^(D+h))*(2^(D+2*h)*a) := by ring
      _ ≤ (196609*9*3^(D+h))*(M*c) := Nat.mul_le_mul_left _ disp
      _ = M*((196609*81*3^((D+s)+h))*w) := by
        dsimp only [c]
        rw [pow_add 3 D h,pow_add 3 s 2,pow_add 3 (D+s) h,pow_add 3 D s]
        ring
      _ ≤ M*((2^((D+s)+1)*4^h)*w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ scale)
      _ = (2^(D+2*h))*(M*(2*(2^s*w))) := by
        rw [stride,pow_add 2 (D+s) 1,pow_add 2 D s]
        ring
  rw [show 3^(s+3)*w=3*c by
    dsimp only [c]; rw [show s+3=(s+2)+1 by omega,pow_succ];ring]
  exact pair_prices odd ap pv pw left right sx sy cap

#print axioms iterate_at
#print axioms iterate_pair
#print axioms pair_prices
#print axioms crest_prices

end CollatzConjecture.RationalCycleTowerPair

namespace CollatzConjecture.RationalNineTower

open Function
open RationalCycleTowerPair (iterate_at lapOdds)

private theorem two_power (h : ℕ) : (2:ℕ)^(5+2*h)=32*4^h := by
  rw [pow_add,pow_mul]
  rfl

/-- The rational crest (1/9) contributes one positive-cycle arm and
one zero arm. The actual integer endpoints use the same clock. -/
theorem endpoints {c h a : ℕ} (crest : 9*c=1+32*4^h*a) :
    shortcutStep^[5+2*h] (c-1)=1+3^h*a ∧
      shortcutStep^[5+2*h] (3*c-1)=a ∧ (c-1)%16=8 := by
  have cp : 1≤c := by omega
  have form : 9*c=1+2^(5+2*h)*a := by rw [two_power,crest]
  have form' : (9:ℤ)*(c:ℤ)=1+2^(5+2*h)*(a:ℤ) := by exact_mod_cast form
  have sx : (9:ℤ)*((c-1:ℕ):ℤ)=(-8)+2^(5+2*h)*(a:ℤ) := by
    rw [Nat.cast_sub cp]
    omega
  have sy : (9:ℤ)*((3*c-1:ℕ):ℤ)=(-6)+2^(5+2*h)*((3*a:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤3*c)]
    push_cast
    have e : (9:ℤ)*(3*(c:ℤ)-1)=3*((9:ℤ)*(c:ℤ))-9 := by ring
    rw [e,form']
    ring
  have lo := iterate_at (D:=5) (d:=5) (v:=1) (by decide : (9:ℤ)%2=1)
    le_rfl (by decide) sx (by decide)
  have hi := iterate_at (D:=5) (d:=5) (v:=0) (by decide : (9:ℤ)%2=1)
    le_rfl (by decide) sy (by decide)
  have lcount : shortcutRationalOddCount ((9:ℕ):ℤ) 5 (-8)=2 := by decide
  have hcount : shortcutRationalOddCount ((9:ℕ):ℤ) 5 (-6)=1 := by decide
  rw [lcount] at lo
  rw [hcount] at hi
  simp [lapOdds] at lo hi
  rw [pow_add 3 2 h] at lo
  have lose : 9*shortcutStep^[5+2*h] (c-1)=9*(1+3^h*a) := lo.trans (by ring)
  have hise : 9*shortcutStep^[5+2*h] (3*c-1)=9*a := hi.trans (by ring)
  have ratio : 9*c=1+32*(4^h*a) := by simpa only [mul_assoc] using crest
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide) lose,
    Nat.eq_of_mul_eq_mul_left (by decide) hise,by omega⟩

private theorem scale_at_depth (s h : ℕ) (deep : 2*s+46≤h) :
    196609*162*3^(s+h)≤2^(s+6)*4^h :=
  RationalCycleTowerPair.geometric_budget (base:=46) (by decide) deep

/-- The full denominator-nine branch pays both endpoints with the least
original sparse cap that could ask for this tower. -/
theorem endpoint_prices {s w h a : ℕ} (ap : 0<a) (deep : 2*s+46≤h)
    (crest : 9*(3^(s+2)*w)=1+32*4^h*a) :
    196609*(1+3^h*a)≤2*(2^s*w) ∧ 196609*a≤2*(2^s*w) := by
  have pos : 0<3^h*a := by positivity
  have bnd : 1+3^h*a≤2*(3^h*a) := by omega
  have phys : 196609*(1+3^h*a)≤2*(2^s*w) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0<32*4^h by positivity)
    calc
      (32*4^h)*(196609*(1+3^h*a)) ≤ (32*4^h)*(196609*(2*(3^h*a))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bnd)
      _ = (196609*2*3^h)*(32*4^h*a) := by ring
      _ ≤ (196609*2*3^h)*(9*(3^(s+2)*w)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (196609*162*3^(s+h))*w := by rw [pow_add 3 s 2,pow_add 3 s h]; ring
      _ ≤ (2^(s+6)*4^h)*w := Nat.mul_le_mul_right _ (scale_at_depth s h deep)
      _ = (32*4^h)*(2*(2^s*w)) := by rw [pow_add 2 s 6]; ring
  have le : a≤1+3^h*a := (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
  exact ⟨phys,(Nat.mul_le_mul_left _ le).trans phys⟩

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- A single dyadic valuation on the actual crest suffices on this branch.
The denominator-nine lift is evaluated at the original sparse rank. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w B : ℕ} (wp : 0<w) (live : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (cap : 2*(2^s*w)≤B)
    (deep : 2^(5+2*(2*s+46)) ∣ (9*(3^(s+2)*w)-1)) :
    PhysicalBinaryRank.Tower P s w := by
  let h := 2*s+46
  obtain ⟨a,ha⟩ := deep
  change 9*(3^(s+2)*w)-1=2^(5+2*h)*a at ha
  rw [two_power] at ha
  have strong : 9≤9*(3^(s+2)*w) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have ap : 0<a := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at ha; omega
  have crest : 9*(3^(s+2)*w)=1+32*4^h*a := by omega
  obtain ⟨l,r,_⟩ := endpoints crest
  obtain ⟨pl,pr⟩ := endpoint_prices ap le_rfl crest
  have ll := OneFamilyStepBridge.labels_of_sparse_below inv live below
    (x:=1+3^h*a) (by positivity) (pl.trans cap)
  have rr := OneFamilyStepBridge.labels_of_sparse_below inv live below ap (pr.trans cap)
  unfold PhysicalBinaryRank.Tower
  rw [show 3^(s+3)*w=3*(3^(s+2)*w) by rw [show s+3=(s+2)+1 by omega,pow_succ];ring]
  have ll' := label_iterate inv (5+2*h) (3^(s+2)*w-1)
  have rr' := label_iterate inv (5+2*h) (3*(3^(s+2)*w)-1)
  rw [l] at ll'
  rw [r] at rr'
  exact (ll'.trans ll).trans (rr'.trans rr).symm

#print axioms endpoints
#print axioms endpoint_prices
#print axioms paid

end CollatzConjecture.RationalNineTower
