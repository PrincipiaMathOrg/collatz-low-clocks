import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

-- BEGIN SUBMISSION BODY
/-! Exact natural contacts from a shared signed-cycle phase. Signed inputs are
represented by numerators over one odd denominator. The bound counts digits of
the parameter lock, so a power of two already in a slope reduces the cost. -/
namespace CollatzConjecture.SignedCycleAffineInvariant
open Function

set_option Elab.async false

def step (q x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3*x + q) / 2

def odds (q : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | j+1, x => (if x % 2 = 0 then 0 else 1) + odds q j (step q x)

private theorem step_shift (q x u : ℤ) :
    step q (x+2*u) = step q x + (if x%2=0 then 1 else 3)*u := by
  have same : (x+2*u)%2=0 ↔ x%2=0 := by omega
  simp only [step, same]
  split_ifs <;> omega

/-- Whole-cylinder transport, valid for positive and negative numerators. -/
theorem lift (q x t : ℤ) (n : ℕ) :
    (step q)^[n] (x+2^n*t) = (step q)^[n] x + 3^(odds q n x)*t := by
  induction n generalizing x t with
  | zero => simp [odds]
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ,
      show x+2^n*2*t=x+2*(2^n*t) by ring, step_shift,
      show (if x%2=0 then (1:ℤ) else 3)*(2^n*t)=
           2^n*((if x%2=0 then (1:ℤ) else 3)*t) by ring,
      ih, iterate_succ_apply, odds, pow_add]
    split_ifs <;> simp [mul_assoc, mul_comm]

private theorem halve_mul (q x : ℤ) (hx : x%2=0) :
    (q*x)/2=q*(x/2) := by
  have d : x=2*(x/2) := by omega
  have h : q*x=2*(q*(x/2)) := calc
    _ = q*(2*(x/2)) := congrArg (q*·) d
    _ = _ := by ring
  rw [h]
  omega

private theorem step_nat {q : ℤ} (hq : q%2=1) (x : ℕ) :
    step q (q*(x:ℤ)) = q*((shortcutStep x : ℕ):ℤ) := by
  have hp : (q*(x:ℤ))%2=(x:ℤ)%2 := by rw [Int.mul_emod, hq, one_mul, Int.emod_emod]
  change (if (q*(x:ℤ))%2=0 then (q*(x:ℤ))/2 else (3*(q*(x:ℤ))+q)/2) =
    q*((if Even x then x/2 else (3*x+1)/2 : ℕ):ℤ)
  rw [hp]
  by_cases h : Even x
  · have e : (x:ℤ)%2=0 := by have := Nat.even_iff.mp h; omega
    rw [ite_eq_left e, ite_eq_left h, halve_mul _ _ e]
    congr 1
  · have hn : x%2≠0 := fun z => h (Nat.even_iff.mpr z)
    have e : (x:ℤ)%2≠0 := by omega
    have eo : (3*(x:ℤ)+1)%2=0 := by omega
    rw [ite_eq_right e, ite_eq_right h, show 3*(q*(x:ℤ))+q=q*(3*(x:ℤ)+1) by ring,
      halve_mul _ _ eo]
    congr 1

theorem iterate_nat {q : ℤ} (hq : q%2=1) (x n : ℕ) :
    (step q)^[n] (q*(x:ℤ)) = q*((shortcutStep^[n] x:ℕ):ℤ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, step_nat hq, ih, iterate_succ_apply]

theorem odds_add (q x : ℤ) (a b : ℕ) :
    odds q (a+b) x = odds q a x + odds q b ((step q)^[a] x) := by
  induction a generalizing x with
  | zero => simp [odds]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega, odds, ih, iterate_succ_apply, odds]
    omega

/-- Extend a verified visit to a chosen phase by `r` full laps. -/
theorem laps {q x p : ℤ} {L j O : ℕ} (hit : (step q)^[j] x=p)
    (period : (step q)^[L] p=p) (count : odds q L p=O) (r : ℕ) :
    (step q)^[j+L*r] x=p ∧ odds q (j+L*r) x=odds q j x+O*r := by
  induction r with
  | zero => simpa using hit
  | succ r ih =>
    rw [show j+L*(r+1)=(j+L*r)+L by ring]
    constructor
    · rw [Nat.add_comm (j+L*r) L, iterate_add_apply, ih.1, period]
    · rw [odds_add, ih.1, ih.2, count]
      ring

/-- Use signed subtraction even when `j < e`. -/
def invariant (L O j e a : ℕ) : ℤ := (L:ℤ)*a-(O:ℤ)*((j:ℤ)-e)

theorem invariant_laps (L O j e a r : ℕ) :
    invariant L O (j+L*r) e (a+O*r)=invariant L O j e a := by
  simp only [invariant, Nat.cast_add, Nat.cast_mul]
  ring

theorem depth_necessary {j1 j2 n1 n2 e1 e2 H : ℕ}
    (lo1 : j1≤n1) (lo2 : j2≤n2) (hi1 : n1≤e1+H) (hi2 : n2≤e2+H) :
    max (j1-e1) (j2-e2)≤H := max_le (by omega) (by omega)

private theorem align_forward {L O j1 j2 e1 e2 a1 a2 : ℕ}
    (co : Nat.Coprime L O) (lp : 0<L) (order : j1+e2≤j2+e1)
    (inv : invariant L O j1 e1 a1 = invariant L O j2 e2 a2) :
    ∃ r : ℕ, j1+L*r+e2=j2+e1 ∧ a1+O*r=a2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le order
  have hz : (j2:ℤ)+e1=(j1:ℤ)+e2+d := by exact_mod_cast hd
  have he : (L:ℤ)*a2=(L:ℤ)*a1+(O:ℤ)*d := calc
    _ = (L:ℤ)*a1+(O:ℤ)*(((j2:ℤ)+e1)-((j1:ℤ)+e2)) := by
      unfold invariant at inv
      linear_combination -inv
    _ = _ := by rw [hz]; ring
  have hn : L*a2=L*a1+O*d := by exact_mod_cast he
  have dv : L∣O*d := (Nat.dvd_add_iff_right (dvd_mul_right L a1)).mpr (hn ▸ dvd_mul_right L a2)
  obtain ⟨r,hr⟩ := co.dvd_of_dvd_mul_left dv
  refine ⟨r, by omega, ?_⟩
  rw [hr,show L*a1+O*(L*r)=L*(a1+O*r) by ring] at hn
  exact (Nat.eq_of_mul_eq_mul_left lp hn).symm

/-- The least necessary depth for equal adjusted clocks at or beyond the
specified entries. The witnesses here leave one clock unchanged. -/
theorem align {L O j1 j2 e1 e2 a1 a2 H : ℕ} (co : Nat.Coprime L O) (lp : 0<L)
    (depth : max (j1-e1) (j2-e2) ≤ H)
    (inv : invariant L O j1 e1 a1 = invariant L O j2 e2 a2) :
    ∃ r1 r2 : ℕ,
      (r1=0 ∨ r2=0) ∧ j1+L*r1+e2=j2+L*r2+e1 ∧
      a1+O*r1=a2+O*r2 ∧ j1+L*r1≤e1+H ∧ j2+L*r2≤e2+H := by
  have h1 : j1-e1≤H := (le_max_left ..).trans depth
  have h2 : j2-e2≤H := (le_max_right ..).trans depth
  rcases le_total (j1+e2) (j2+e1) with order|order
  · obtain ⟨r,cl,ov⟩ := align_forward co lp order inv
    exact ⟨r,0,Or.inr rfl,by simpa using cl,by simpa using ov,by omega,by omega⟩
  · obtain ⟨r,cl,ov⟩ := align_forward co lp order inv.symm
    exact ⟨0,r,Or.inl rfl,by simpa using cl.symm,by simpa using ov.symm,by omega,by omega⟩

/-- Numerator of the signed control of `a + 2^e * 3^k * x` at `x=r/q`. -/
def control (q r a : ℤ) (e k : ℕ) : ℤ := q*a+2^e*3^k*r

/-- One physical endpoint with a separate adjusted-clock guard. -/
theorem endpoint {q r x t a : ℤ} {H e k n u : ℕ} (hq : q%2=1)
    (lock : q*x=r+2^H*t) (label : (u:ℤ)=a+2^e*3^k*x) (clock : n≤e+H) :
    q*((shortcutStep^[n] u:ℕ):ℤ) = (step q)^[n] (control q r a e k) +
      2^(e+H-n)*3^(k+odds q n (control q r a e k))*t := by
  have hh : e+H=n+(e+H-n) := by omega
  have pm : (2:ℤ)^(e+H)=2^n*2^(e+H-n) :=
    (congrArg (fun j : ℕ => (2:ℤ)^j) hh).trans (pow_add _ _ _)
  have hs : q*(u:ℤ)=control q r a e k+2^n*(2^(e+H-n)*3^k*t) := calc
    _ = q*a+2^e*3^k*(q*x) := by rw [label]; ring
    _ = control q r a e k+2^(e+H)*3^k*t := by rw [lock,control,pow_add]; ring
    _ = _ := by rw [pm]; ring
  rw [←iterate_nat hq, hs, lift, pow_add]
  ring

/-- The common signed anchor and invariant produce a contact for every integer
in the stated parameter lock whose two affine labels are natural. The two
clocks are chosen by extending whole laps, independently of the lift `t`. -/
theorem contact {q r a1 a2 p : ℤ} {e1 e2 k1 k2 j1 j2 L O H : ℕ}
    (hq : q%2=1) (lp : 0<L) (co : Nat.Coprime L O)
    (depth : max (j1-e1) (j2-e2) ≤ H)
    (hit1 : (step q)^[j1] (control q r a1 e1 k1)=p)
    (hit2 : (step q)^[j2] (control q r a2 e2 k2)=p)
    (period : (step q)^[L] p=p) (count : odds q L p=O)
    (inv : invariant L O j1 e1 (k1+odds q j1 (control q r a1 e1 k1)) =
      invariant L O j2 e2 (k2+odds q j2 (control q r a2 e2 k2))) :
    ∃ r1 r2 : ℕ,
      (r1=0 ∨ r2=0) ∧ j1+L*r1+e2=j2+L*r2+e1 ∧ j1+L*r1≤e1+H ∧ j2+L*r2≤e2+H ∧
      ∀ (x t : ℤ) (u1 u2 : ℕ), q*x=r+2^H*t →
        (u1:ℤ)=a1+2^e1*3^k1*x → (u2:ℤ)=a2+2^e2*3^k2*x →
        shortcutStep^[j1+L*r1] u1=shortcutStep^[j2+L*r2] u2 := by
  obtain ⟨r1,r2,z,cl,oc,d1,d2⟩ := align co lp depth inv
  refine ⟨r1,r2,z,cl,d1,d2,?_⟩
  intro x t u1 u2 lock a b
  obtain ⟨v1,c1⟩ := laps hit1 period count r1
  obtain ⟨v2,c2⟩ := laps hit2 period count r2
  have m1 := endpoint hq lock a d1
  have m2 := endpoint hq lock b d2
  rw [v1,c1] at m1
  rw [v2,c2] at m2
  have d : e1+H-(j1+L*r1)=e2+H-(j2+L*r2) := by omega
  have o : k1+(odds q j1 (control q r a1 e1 k1)+O*r1) =
      k2+(odds q j2 (control q r a2 e2 k2)+O*r2) := by simpa only [Nat.add_assoc] using oc
  rw [d,o] at m1
  exact Int.ofNat.inj (mul_left_cancel₀ (by omega : q≠0) (m1.trans m2.symm))

/-- Odd denominator and strictly negative adjusted clocks. A lap at the
negative fixed point gives the natural equality at clocks 2 and 0. -/
example (x : ℤ) (u v : ℕ) (uEq : (u:ℤ) = -10+24*x) (vEq : (v:ℤ) = -7+18*x) :
    shortcutStep^[2] u = v := by
  obtain ⟨r1,r2,zero,cl,_,_,join⟩ := contact (q:=3) (r:=1) (p:=-3)
    (a1:=-10) (a2:=-7) (e1:=3) (e2:=1) (k1:=1) (k2:=2)
    (j1:=1) (j2:=0) (L:=1) (O:=1) (H:=0)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rr2 : r2=0 := zero.resolve_left (by omega)
  have rr1 : r1=1 := by omega
  have meet := join x (3*x-1) u v (by ring) (by linear_combination uEq) (by linear_combination vEq)
  simpa [rr1,rr2] using meet

/-- One full two-letter lap is needed to align the certified entries. The
case has two different starting labels and a nontrivial 3-bit lock. -/
example (x t : ℤ) (u v : ℕ) (lock : 3*x=1+8*t) (uEq : (u:ℤ)=x)
    (vEq : (v:ℤ)=3+6*x) : shortcutStep^[3] u=shortcutStep^[4] v := by
  obtain ⟨r1,r2,_,cl,_,d2,join⟩ := contact (q:=3) (r:=1) (p:=3)
    (a1:=0) (a2:=3) (e1:=0) (e2:=1) (k1:=0) (k2:=1)
    (j1:=1) (j2:=4) (L:=2) (O:=1) (H:=3)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rr2 : r2=0 := by omega
  have rr1 : r1=1 := by omega
  have meet := join x t u v (by exact lock) (by linear_combination uEq) (by linear_combination vEq)
  simpa [rr1,rr2] using meet

#print axioms invariant_laps
#print axioms depth_necessary
#print axioms lift
#print axioms iterate_nat
#print axioms align
#print axioms endpoint
#print axioms contact
end CollatzConjecture.SignedCycleAffineInvariant
-- END
