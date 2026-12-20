import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
import Collatz.Community.Ledger.OneFamilyCashIntegerTail

/-! Port of `OneFamilyCashNearOne.lean` from note n-2d08621d91
(SHA-256 b8929ebc41209c45237d6242945540b2e5077e46e36791c8e60a60f6858f2072)
by kelvinleung. Changes from the original: `#print axioms` lines removed. -/

namespace CollatzConjecture.OneFamilyCashNearOne

/-- Displacements above one for reversed inverse moves. The `half` bound
applies at the state after the half. Counts are odd moves and halves. -/
inductive AboveChain : ℕ → ℕ → ℚ → ℚ → Prop where
  | nil (x : ℚ) : AboveChain 0 0 x x
  | odd {j h : ℕ} {x z : ℚ} : AboveChain j h ((3 / 2) * x) z → AboveChain (j + 1) h x z
  | half {j h : ℕ} {x z : ℚ} : (1 / 32768 : ℚ) ≤ (x - 1) / 2 →
      AboveChain j h ((x - 1) / 2) z → AboveChain j (h + 1) x z

theorem growth {j h : ℕ} {x z : ℚ} (chain : AboveChain j h x z) :
    x * (3 / 2 : ℚ)^j ≤ z * 32770^h := by
  induction chain with
  | nil x => simp
  | @odd j h x z _ ih =>
    rw [pow_succ]
    calc
      x * ((3 / 2 : ℚ)^j * (3 / 2)) = ((3 / 2) * x) * (3 / 2)^j := by ring
      _ ≤ z * 32770^h := ih
  | @half j h x z gap _ ih =>
    have step : x ≤ 32770 * ((x - 1) / 2) := by linarith
    have ratio : 0 ≤ (3 / 2 : ℚ)^j := by positivity
    calc
      x * (3 / 2 : ℚ)^j ≤ (32770 * ((x - 1) / 2)) * (3 / 2)^j :=
        mul_le_mul_of_nonneg_right step ratio
      _ = 32770 * (((x - 1) / 2) * (3 / 2)^j) := by ring
      _ ≤ 32770 * (z * 32770^h) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = z * 32770^(h+1) := by rw [pow_succ]; ring

theorem above_clock {j h : ℕ} {x z : ℚ} (chain : AboveChain j h x z)
    (start : 1 ≤ x) (finish : z < 1) : 3*j < 77*h := by
  have hw : (3 / 2 : ℚ)^j < (32770 : ℚ)^h := by
    calc
      (3 / 2 : ℚ)^j = 1 * (3 / 2)^j := by simp
      _ ≤ x * (3 / 2)^j := mul_le_mul_of_nonneg_right start (by positivity)
      _ ≤ z * 32770^h := growth chain
      _ < 1 * 32770^h := mul_lt_mul_of_pos_right finish (by positivity)
      _ = 32770^h := by simp
  have base : (32770 : ℚ)^3 ≤ (3 / 2 : ℚ)^77 := by norm_num
  have compare : (3 / 2 : ℚ)^(3*j) < (3 / 2 : ℚ)^(77*h) := by
    calc
      (3 / 2 : ℚ)^(3*j) = ((3 / 2)^j)^3 := by rw [Nat.mul_comm 3 j, pow_mul]
      _ < ((32770 : ℚ)^h)^3 := pow_lt_pow_left₀ hw (by positivity) (by decide)
      _ = ((32770 : ℚ)^3)^h := by rw [← pow_mul, ← pow_mul, Nat.mul_comm h 3]
      _ ≤ ((3 / 2 : ℚ)^77)^h := pow_le_pow_left₀ (by positivity) base _
      _ = (3 / 2 : ℚ)^(77*h) := (pow_mul ..).symm
  exact (pow_lt_pow_iff_right₀ (a := (3 / 2 : ℚ)) (by norm_num)).mp compare

theorem tail_divisor {r n : ℕ} (hn : n ≠ 0) (div : 3^r ∣ 4^n - 1) : 3^(r-1) ∣ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have val : multiplicity (3 : ℕ) (4^n - 1) = 1 + multiplicity (3 : ℕ) n := by
    simpa using Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
      (by decide : Odd 3) (by decide) (by decide) (by decide) hn
  have gt : 1 < 4^n := by
    have hbase : 1 < (4 : ℕ) := by decide
    simpa using (pow_lt_pow_iff_right₀ hbase).2 (Nat.pos_of_ne_zero hn)
  have hr : r ≤ multiplicity (3 : ℕ) (4^n - 1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt gt)).1 div
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hn).2 (by omega)

theorem cash_clock {tau j f r h e beta : ℕ}
    (time : tau = j+f+r) (halves : f = h+1+e) (odds : 3*j < 77*h)
    (price : 27*f < tau+6+9*beta) (bonus : beta ≤ 2) :
    tau+159+2079*e < 81*r := by omega

private theorem large_tail (k : ℕ) : 81*(6+k) ≤ 2*3^(5+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 5+(k+1)=5+k+1 by omega, pow_succ]
    omega

/-- The only clocks left by the no-reset inequalities and exact tail
divisibility. The finite arithmetic test can focus on six clocks. -/
theorem remaining_clocks {tau r e n : ℕ} (odds : 0 < r) (n_pos : 0 < n)
    (time : tau = 2*n+2*e) (tail : 3^(r-1) ∣ n)
    (cash : tau+159+2079*e < 81*r) :
    tau=18 ∨ tau=36 ∨ tau=54 ∨ tau=72 ∨ tau=108 ∨ tau=162 := by
  obtain ⟨q,hq⟩ := tail
  have lower : 3^(r-1) ≤ n := Nat.le_of_dvd n_pos ⟨q,hq⟩
  have small : r < 6 := by
    by_contra! high
    have scale := large_tail (r-6)
    rw [show 6+(r-6)=r by omega,show 5+(r-6)=r-1 by omega] at scale
    omega
  have e_zero : e=0 := by omega
  subst e
  interval_cases r <;> norm_num at * <;> omega

/-- A forward fractional prefix at numerator `a` and displayed depth `d`,
with at most `f` remaining doubles before the integer target. -/
inductive PrefixCan (target : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (f : ℕ) : PrefixCan target 0 target f
  | step {d a f : ℕ} : PrefixCan target d a f → PrefixCan target (d+1) a (f+1)
  | odd {d a f z : ℕ} : 3*z = a+2^d → PrefixCan target d z f → PrefixCan target (d+1) a f

theorem PrefixCan.weaken {target d a f F : ℕ} (path : PrefixCan target d a f) (le : f≤F) :
    PrefixCan target d a F := by
  induction path generalizing F with
  | nil _ => exact .nil _
  | @step d a f _ ih =>
    obtain ⟨g,rfl⟩ : ∃ g, F=g+1 := ⟨F-1,by omega⟩
    exact .step (ih (by omega))
  | odd eq _ ih => exact .odd eq (ih le)

theorem PrefixCan.size {target d a f : ℕ} (path : PrefixCan target d a f) :
    target*2^d ≤ max a (2^d)*2^f := by
  induction path with
  | nil f =>
    rw [pow_zero,Nat.mul_one]
    exact (le_max_left target 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f))
  | @step d a f _ ih =>
    have increase : max a (2^d) ≤ max a (2^(d+1)) :=
      max_le_max le_rfl (by rw [pow_succ]; omega)
    calc
      target*2^(d+1) = (target*2^d)*2 := by rw [pow_succ]; ring
      _ ≤ (max a (2^d)*2^f)*2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (max a (2^(d+1))*2^f)*2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ increase)
      _ = max a (2^(d+1))*2^(f+1) := by rw [pow_succ]; ring
  | @odd d a f z eq _ ih =>
    have decrease : 2*max z (2^d) ≤ max a (2^(d+1)) := by rw [pow_succ]; omega
    calc
      target*2^(d+1) = (target*2^d)*2 := by rw [pow_succ]; ring
      _ ≤ (max z (2^d)*2^f)*2 := Nat.mul_le_mul_right 2 ih
      _ = (2*max z (2^d))*2^f := by ring
      _ ≤ max a (2^(d+1))*2^f := Nat.mul_le_mul_right _ decrease

def scan (target : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => decide (a=target)
  | d+1, a, f =>
    if max a (2^(d+1))*2^f < target*2^(d+1) then false
    else (decide ((a+2^d)%3=0) && scan target d ((a+2^d)/3) f) ||
      (match f with | 0 => false | f+1 => scan target d a f)

theorem PrefixCan.scan_true {target d a f : ℕ} (h : PrefixCan target d a f) :
    scan target d a f = true := by
  induction h with
  | nil f => simp [scan]
  | step path ih =>
    simp [scan, not_lt_of_ge (PrefixCan.step path).size, ih]
  | @odd d a f z eq path ih =>
    have div : (a+2^d)/3=z := by omega
    have rem : (a+2^d)%3=0 := by omega
    cases f with
    | zero =>
      have bound := (PrefixCan.odd eq path).size
      simp only [scan, ite_eq_right (not_lt_of_ge bound), div, rem, decide_true, Bool.true_and,
        ih, Bool.true_or]
    | succ f => simp [scan, not_lt_of_ge (PrefixCan.odd eq path).size, div, rem, ih]

private theorem six_clock_check (tau target : ℕ)
    (clock : tau ∈ [18,36,54,72,108,162]) (entry : target ∈ [5,7,10]) :
    scan target (tau-1) ((1+2^(tau-1))/3) ((tau+23)/27) = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at clock entry
  rcases clock with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases entry with rfl|rfl|rfl <;> decide +kernel

theorem no_six_clock_prefix {tau target a f : ℕ}
    (clock : tau ∈ [18,36,54,72,108,162]) (entry : target ∈ [5,7,10])
    (first : 3*a=1+2^(tau-1)) (cost : 27*f<tau+24) :
    ¬ PrefixCan target (tau-1) a f := by
  intro path
  have cap : f≤(tau+23)/27 := by omega
  have hit := (path.weaken cap).scan_true
  have eq : (1+2^(tau-1))/3=a := by omega
  have off := six_clock_check tau target clock entry
  rw [eq,hit] at off
  cases off

theorem forced_reset_gap {tau j f r h e n target a beta : ℕ}
    {x z : ℚ} (chain : AboveChain j h x z) (start : 1≤x) (finish : z<1)
    (time : tau=j+f+r) (halves : f=h+1+e) (tail_time : tau=2*n+2*e)
    (odds : 0<r) (n_pos : 0<n) (tail : 3^r∣4^n-1)
    (entry : target ∈ [5,7,10]) (bonus : beta≤2) (price : 27*f<tau+6+9*beta)
    (first : 3*a=1+2^(tau-1)) (path : PrefixCan target (tau-1) a f) : False := by
  have hclock := remaining_clocks odds n_pos tail_time (tail_divisor n_pos.ne' tail)
    (cash_clock time halves (above_clock chain start finish) price bonus)
  have clock : tau ∈ [18,36,54,72,108,162] := by simpa using hclock
  exact no_six_clock_prefix clock entry first (by omega) path

theorem reset_depth {a d : ℕ} (above : 2^d < a) (gap : 32768*(a-2^d) < 2^d) : 16≤d := by
  by_contra! small
  have bounded : 2^d≤2^15 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at bounded
  omega

/-! ## Integration with the landed `OneFamilyCashIntegerTail.FractionPrefix`

`FractionPrefix f j d a z` (landed) and `PrefixCan z d a f` above have the
same constructors, with `j = d - f` implicit on the `PrefixCan` side
(`FractionPrefix.prefix_length`). The conversion is by induction. -/

theorem prefixCan_of_fractionPrefix {f j d a z : ℕ}
    (trail : CollatzConjecture.OneFamilyCashIntegerTail.FractionPrefix f j d a z) :
    PrefixCan z d a f := by
  induction trail with
  | nil a => exact PrefixCan.nil 0
  | double _ ih => exact PrefixCan.step ih
  | odd move _ ih => exact PrefixCan.odd move ih

/-- Odd numerators propagate through a positive-depth inverse odd move:
if `3 * next = a + 2^d` with `d >= 1` and `a` odd, then `next` is odd. -/
theorem fractionPrefix_next_odd {d a next : ℕ}
    (move : 3 * next = a + 2 ^ d) (hd : 0 < d) (ha : a % 2 = 1) : next % 2 = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [pow_succ] at move
  omega

/-- Integrated form: a normalized `FractionPrefix` from `1 / 2^tau` to
`target ∈ {5, 7, 10}` whose first inverse odd move has numerator `a`
(`3 * a = 1 + 2^(tau-1)`), under the price bound, admits no above-one
reversed trace avoiding a near-one half (an `AboveChain` whose halves all
land at displacement at least `1 / 32768`) together with the below-one tail
identities. The remaining links to discharge from the constructors are:
constructing that `AboveChain` by splitting the reversed trace at the
first crossing below one under the no-near-one assumption, and deriving
the tail identities `tau = 2 * n + 2 * e` and `3^r ∣ 4^n - 1` (with
`e ∈ {0, 1}`) from the below-one segment. -/
theorem fractionPrefix_false_of_no_reset {tau f j j₀ h r e n target a beta : ℕ} {x z : ℚ}
    (inner : CollatzConjecture.OneFamilyCashIntegerTail.FractionPrefix f j₀ (tau - 1) a target)
    (first : 3 * a = 1 + 2 ^ (tau - 1))
    (entry : target ∈ [5, 7, 10])
    (bonus : beta ≤ 2)
    (price : 27 * f < tau + 6 + 9 * beta)
    (chain : AboveChain j h x z) (start : 1 ≤ x) (finish : z < 1)
    (time : tau = j + f + r) (halves : f = h + 1 + e)
    (tail_time : tau = 2 * n + 2 * e)
    (odds : 0 < r) (n_pos : 0 < n) (tail : 3 ^ r ∣ 4 ^ n - 1) : False :=
  forced_reset_gap chain start finish time halves tail_time odds n_pos tail entry bonus
    price first (prefixCan_of_fractionPrefix inner)


end CollatzConjecture.OneFamilyCashNearOne
