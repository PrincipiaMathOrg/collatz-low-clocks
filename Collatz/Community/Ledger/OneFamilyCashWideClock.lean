import Mathlib.Tactic
import Collatz.Community.Ledger.OneFamilyCashResetPrecision

/-! Port of the Lean source in note n-6a56a5b29a (kelvinleung,
"Linear near-one precision through the full elementary integer-entry
cutoff"). Changes from the original: `#print axioms` lines removed;
the `OneFamilyCashResetPrecision` import and the final bridge added.
The 15 note declarations (fractional-only cutoff impossibility,
cycle/off-cycle half counts in both bands, wide_of_old_low,
gap-parametrized AbovePrecision growth/above_clock, tail_linear_bound,
the four precision bounds tau<66*total / tau<33*total / tau<13*total /
tau<14*total, dyadic_precision) are verbatim. Remaining links: deriving
the suffix bounds (cycle `j1<=2h+beta`, off-cycle `9*j1+17<=17R`) and
the tail identity from actual FractionPrefix receiver traces, and
constructing the AbovePrecision chains by the literal fractional steps. -/

namespace CollatzConjecture.OneFamilyCashWideClock

/-- The incoming cash price and the larger normalized-clock range are
inconsistent with a receiver that finishes before its integer entry. -/
theorem fractional_only_impossible {b a₀ tau H j : ℕ}
    (normalize : b=a₀+tau) (wide : 5*tau≤3*b)
    (halves : a₀≤H) (fractional : j≤tau)
    (cash : 200*H+3917<117*j) : False := by omega

theorem cycle_half_count {b a₀ tau H R j f h j₁ beta : ℕ}
    (normalize : b=a₀+tau) (halves : H=a₀+R) (margin : R+20≤tau)
    (wide : 5*tau≤3*b) (total : R=f+h) (clock : j+f=tau+j₁)
    (suffix : j₁≤2*h+beta) (bonus : beta≤2) (cash : 200*H+3917<117*j) :
    19*f<tau := by omega

theorem off_cycle_half_count {b a₀ tau H R j f j₁ : ℕ}
    (normalize : b=a₀+tau) (halves : H=a₀+R) (margin : R+20≤tau)
    (wide : 5*tau≤3*b) (clock : j+f=tau+j₁)
    (suffix : 9*j₁+17≤17*R) (cash : 200*H+3917<117*j) :
    25*f<tau := by omega

/-- This bound reaches the exact elementary cash cutoff for a word whose
normalized odd count is still at most its fractional clock. -/
theorem fractional_only_cutoff {b a₀ tau H j : ℕ}
    (normalize : b=a₀+tau) (wide : 317*tau≤200*b+3917)
    (halves : a₀≤H) (fractional : j≤tau)
    (cash : 200*H+3917<117*j) : False := by omega

theorem cycle_cutoff_half_count {b a₀ tau H R j f h j₁ beta : ℕ}
    (normalize : b=a₀+tau) (halves : H=a₀+R) (margin : R+20≤tau)
    (wide : 317*tau≤200*b+3917) (total : R=f+h) (clock : j+f=tau+j₁)
    (suffix : j₁≤2*h+beta) (bonus : beta≤2) (cash : 200*H+3917<117*j) :
    10*f<tau := by omega

theorem off_cycle_cutoff_half_count {b a₀ tau H R j f j₁ : ℕ}
    (normalize : b=a₀+tau) (halves : H=a₀+R) (margin : R+20≤tau)
    (wide : 317*tau≤200*b+3917) (clock : j+f=tau+j₁)
    (suffix : 9*j₁+17≤17*R) (cash : 200*H+3917<117*j) :
    11*f<2*tau := by omega

/-- A previous low-clock receiver of a long clock lies in the new band. -/
theorem wide_of_old_low {b tau : ℕ} (large : 2048≤tau) (old : 3042*tau≤1800*b+42075) :
    5*tau≤3*b := by omega

/-- Reverse dynamics on the positive displacement above one. A half with
precision charge `q` has output at least `2^(-(gap+q))`. -/
inductive AbovePrecision (gap : ℕ) : ℕ → ℕ → ℕ → ℚ → ℚ → Prop where
  | nil (x : ℚ) : AbovePrecision gap 0 0 0 x x
  | odd {j h total : ℕ} {x z : ℚ} :
      AbovePrecision gap j h total ((3 / 2) * x) z → AbovePrecision gap (j+1) h total x z
  | half {j h total q : ℕ} {x z : ℚ} :
      (1 : ℚ) / (2^gap * 2^q) ≤ (x-1)/2 →
      AbovePrecision gap j h total ((x-1)/2) z → AbovePrecision gap j (h+1) (total+q) x z

private theorem half_scale {x : ℚ} {gap q : ℕ}
    (lower : (1 : ℚ) / (2^gap * 2^q) ≤ (x-1)/2) :
    x ≤ (2+2^gap : ℚ) * 2^q * ((x-1)/2) := by
  let y := (x-1)/2
  have pos : 0 < (2 : ℚ)^gap * 2^q := by positivity
  have one : (1 : ℚ) ≤ y * (2^gap * 2^q) := (div_le_iff₀ pos).mp lower
  have nonnegative : 0 ≤ y := (show 0 ≤ (1 : ℚ) / (2^gap*2^q) by positivity).trans lower
  have power : (1 : ℚ) ≤ 2^q := one_le_pow₀ (by norm_num) (n := q)
  have double : y ≤ 2^q*y := by simpa using mul_le_mul_of_nonneg_right power nonnegative
  calc
    x = 2*y+1 := by dsimp [y]; ring
    _ ≤ 2*(2^q*y)+y*(2^gap*2^q) :=
      add_le_add (mul_le_mul_of_nonneg_left double (by norm_num)) one
    _ = (2+2^gap)*2^q*((x-1)/2) := by dsimp [y]; ring

theorem growth {gap j h total : ℕ} {x z : ℚ} (trace : AbovePrecision gap j h total x z) :
    x*(3/2 : ℚ)^j ≤ z*(2+2^gap)^h*2^total := by
  induction trace with
  | nil x => simp
  | @odd j h total x z _ ih =>
    rw [pow_succ]
    calc
      x*((3/2 : ℚ)^j*(3/2)) = ((3/2)*x)*(3/2)^j := by ring
      _ ≤ z*(2+2^gap)^h*2^total := ih
  | @half j h total q x z lower _ ih =>
    have nonnegative : 0 ≤ (2+2^gap : ℚ)*2^q := by positivity
    calc
      x*(3/2 : ℚ)^j ≤ ((2+2^gap)*2^q*((x-1)/2))*(3/2)^j :=
        mul_le_mul_of_nonneg_right (half_scale lower) (by positivity)
      _ = ((2+2^gap)*2^q)*(((x-1)/2)*(3/2)^j) := by ring
      _ ≤ ((2+2^gap)*2^q)*(z*(2+2^gap)^h*2^total) := mul_le_mul_of_nonneg_left ih nonnegative
      _ = z*(2+2^gap)^(h+1)*2^(total+q) := by rw [pow_succ,pow_add]; ring

theorem above_clock {gap coefficient j h total : ℕ} {x z : ℚ}
    (trace : AbovePrecision gap j h total x z) (start : 1≤x) (finish : z<1)
    (comparison : (2+2^gap : ℚ)^3 ≤ (3/2 : ℚ)^coefficient) :
    3*j < coefficient*h+6*total := by
  let scale : ℚ := 2+2^gap
  have bound : (3/2 : ℚ)^j < scale^h*2^total := by
    calc
      (3/2 : ℚ)^j = 1*(3/2)^j := by simp
      _ ≤ x*(3/2)^j := mul_le_mul_of_nonneg_right start (by positivity)
      _ ≤ z*scale^h*2^total := growth trace
      _ < scale^h*2^total := by
        have positive : 0 < scale^h := by dsimp [scale]; positivity
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right finish positive) (by positivity : 0 < (2 : ℚ)^total)
  have dbase : (2 : ℚ)^3 ≤ (3/2 : ℚ)^6 := by norm_num
  have cmp : (3/2 : ℚ)^(3*j) < (3/2 : ℚ)^(coefficient*h+6*total) := by
    calc
      (3/2 : ℚ)^(3*j) = ((3/2)^j)^3 := by rw [Nat.mul_comm 3 j,pow_mul]
      _ < (scale^h*2^total)^3 := pow_lt_pow_left₀ bound (by positivity) (by decide)
      _ = (scale^3)^h*((2 : ℚ)^3)^total := by
        rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm h 3,Nat.mul_comm total 3]
      _ ≤ ((3/2 : ℚ)^coefficient)^h*((3/2 : ℚ)^6)^total := by
        have nonnegative : 0 ≤ scale^3 := by dsimp [scale]; positivity
        exact mul_le_mul (pow_le_pow_left₀ nonnegative comparison _)
          (pow_le_pow_left₀ (by positivity) dbase _) (by positivity) (by positivity)
      _ = (3/2 : ℚ)^(coefficient*h+6*total) := by rw [pow_add,pow_mul,pow_mul]
  exact (pow_lt_pow_iff_right₀ (a := (3/2 : ℚ)) (by norm_num)).mp cmp

private theorem tail_growth (k : ℕ) : 243*(9+k) ≤ 2*3^(8+k) := by
  induction k with
  | zero => decide
  | succ k ih => rw [show 8+(k+1)=8+k+1 by omega,pow_succ]; omega

theorem tail_linear_bound {tau r e n : ℕ} (large : 2048≤tau) (n_pos : 0<n)
    (time : tau=2*n+2*e) (tail : 3^(r-1) ∣ n) : 243*r≤tau := by
  by_cases small : r<9
  · omega
  · have scaled := tail_growth (r-9)
    rw [show 9+(r-9)=r by omega,show 8+(r-9)=r-1 by omega] at scaled
    have nBound : 3^(r-1)≤n := Nat.le_of_dvd n_pos tail
    omega

theorem cycle_precision {tau j f r h e total : ℕ} {x z : ℚ}
    (trace : AbovePrecision 10 j h total x z) (start : 1≤x) (finish : z<1)
    (time : tau=j+f+r) (halves : f=h+1+e) (halfCount : 19*f<tau) (tail : 243*r≤tau) :
    tau<66*total := by
  have odds := above_clock (coefficient := 52) trace start finish (by norm_num)
  omega

theorem off_cycle_precision {tau j f r h e total : ℕ} {x z : ℚ}
    (trace : AbovePrecision 13 j h total x z) (start : 1≤x) (finish : z<1)
    (time : tau=j+f+r) (halves : f=h+1+e) (halfCount : 25*f<tau) (tail : 243*r≤tau) :
    tau<33*total := by
  have odds := above_clock (coefficient := 67) trace start finish (by norm_num)
  omega

theorem cycle_cutoff_precision {tau j f r h e total : ℕ} {x z : ℚ}
    (trace : AbovePrecision 4 j h total x z) (start : 1≤x) (finish : z<1)
    (time : tau=j+f+r) (halves : f=h+1+e) (halfCount : 10*f<tau) (tail : 243*r≤tau) :
    tau<13*total := by
  have odds := above_clock (coefficient := 22) trace start finish (by norm_num)
  omega

theorem off_cycle_cutoff_precision {tau j f r h e total : ℕ} {x z : ℚ}
    (trace : AbovePrecision 1 j h total x z) (start : 1≤x) (finish : z<1)
    (time : tau=j+f+r) (halves : f=h+1+e) (halfCount : 11*f<2*tau) (tail : 243*r≤tau) :
    tau<14*total := by
  have odds := above_clock (coefficient := 11) trace start finish (by norm_num)
  omega

/-- Minimal precision charges exist at the actual depth of any positive
fractional displacement. The preceding exponent supplies the strict bound. -/
theorem dyadic_precision {gap numerator depth : ℕ} (positive : 0<numerator) :
    ∃ p≤depth-gap,
      (1 : ℚ)/(2^gap*2^p) ≤ (numerator : ℚ)/2^depth ∧
        (0<p → (numerator : ℚ)/2^depth < (1 : ℚ)/(2^gap*2^(p-1))) := by
  let fits (p : ℕ) := (1 : ℚ)/(2^gap*2^p) ≤ (numerator : ℚ)/2^depth
  have atDepth : fits (depth-gap) := by
    dsimp [fits]
    have power : 0 < (2 : ℚ)^depth := by positivity
    have lower : (1 : ℚ) ≤ (numerator : ℚ) := by exact_mod_cast positive
    calc
      (1 : ℚ)/(2^gap*2^(depth-gap)) ≤ (1 : ℚ)/2^depth := by
        apply div_le_div_of_nonneg_left (by norm_num) power
        rw [←pow_add]
        exact (pow_le_pow_iff_right₀ (a := (2 : ℚ)) (by norm_num)).mpr (by omega)
      _ ≤ (numerator : ℚ)/2^depth := div_le_div_of_nonneg_right lower power.le
  have some : ∃ p, fits p := ⟨depth-gap,atDepth⟩
  refine ⟨Nat.find some,Nat.find_min' some atDepth,Nat.find_spec some,?_⟩
  intro pos
  have smaller : Nat.find some-1 < Nat.find some := by omega
  exact lt_of_not_ge (Nat.find_min some smaller)


/-- Integration bridge: a gap-15 `AbovePrecision` chain here is a landed
`OneFamilyCashResetPrecision.AbovePrecision` chain, since `2^15 = 32768`. -/
theorem abovePrecision15_to_resetPrecision {j h total : ℕ} {x z : ℚ}
    (trace : AbovePrecision 15 j h total x z) :
    CollatzConjecture.OneFamilyCashResetPrecision.AbovePrecision j h total x z := by
  induction trace with
  | nil x => exact .nil x
  | odd _ ih => exact .odd ih
  | half lower _ ih =>
    refine CollatzConjecture.OneFamilyCashResetPrecision.AbovePrecision.half ?_ ih
    have h2 : (2 : ℚ)^15 = 32768 := by norm_num
    rwa [h2] at lower


/-- Zero total precision at gap 15 is impossible at clock at least 2048
under the unchanged price and tail identities, via the landed
`paid_precision` bound. -/
theorem false_of_wide15_zero_precision {tau j f r h e beta n : ℕ} {x z : ℚ}
    (trace : AbovePrecision 15 j h 0 x z) (start : 1 ≤ x) (finish : z < 1)
    (clock : tau = j + f + r) (halfCount : f = h + 1 + e)
    (price : 27*f < tau + 6 + 9*beta) (bonus : beta ≤ 2)
    (n_pos : 0 < n) (tailClock : tau = 2*n + 2*e) (tail : 3^(r-1) ∣ n)
    (large : 2048 ≤ tau) : False := by
  have hlt := CollatzConjecture.OneFamilyCashResetPrecision.paid_precision
    (abovePrecision15_to_resetPrecision trace) start finish
    clock halfCount price bonus n_pos tailClock tail large
  omega

end CollatzConjecture.OneFamilyCashWideClock
