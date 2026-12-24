import Mathlib.Tactic
import Collatz.Community.Ledger.OneFamilyCashNearOne

/-! Port of the Lean source in note n-a83a033415 (kelvinleung,
"Every long low-clock cash receiver needs linear total binary precision
near one"). Changes from the original: `#print axioms` lines removed;
the `OneFamilyCashNearOne` import and the final bridge added. The nine
note declarations (AbovePrecision growth/above_clock, price_precision,
large_clock_precision, paid_precision giving `tau < 243*total`,
dyadic_precision, some_large_charge, some_large_reset,
odd_wait_after_reset) are verbatim. Remaining links: building the
AbovePrecision chain by the literal fractional steps from an actual
FractionPrefix receiver trace (with `total` the sum of the least
precision exponents `p(y)`), deriving the tail identity
`3^(r-1) ∣ (tau-2e)/2`, and preserving strict original `Below(V,B)`. -/

namespace CollatzConjecture.OneFamilyCashResetPrecision

/-- Reversed moves on the displacement above one. Each half records an exponent
of extra binary precision that bounds its positive output from below. -/
inductive AbovePrecision : ℕ → ℕ → ℕ → ℚ → ℚ → Prop where
  | nil (x : ℚ) : AbovePrecision 0 0 0 x x
  | odd {j h total : ℕ} {x z : ℚ} :
      AbovePrecision j h total ((3 / 2) * x) z → AbovePrecision (j+1) h total x z
  | half {j h total extra : ℕ} {x z : ℚ} :
      (1 : ℚ) / (32768 * 2^extra) ≤ (x-1)/2 →
      AbovePrecision j h total ((x-1)/2) z → AbovePrecision j (h+1) (total+extra) x z

private theorem half_scale {x : ℚ} {extra : ℕ}
    (gap : (1 : ℚ) / (32768 * 2^extra) ≤ (x-1)/2) :
    x ≤ (32770 : ℚ) * 2^extra * ((x-1)/2) := by
  let y := (x-1)/2
  have positive : 0 < (32768 : ℚ) * 2^extra := by positivity
  have one : (1 : ℚ) ≤ y * (32768 * 2^extra) := (div_le_iff₀ positive).mp gap
  have nonnegative : 0 ≤ y := by
    exact (show 0 ≤ (1 : ℚ) / (32768 * 2^extra) by positivity).trans gap
  have power : (1 : ℚ) ≤ 2^extra := by
    exact one_le_pow₀ (by norm_num) (n := extra)
  have double : y ≤ 2^extra*y := by
    simpa using mul_le_mul_of_nonneg_right power nonnegative
  calc
    x = 2*y+1 := by dsimp [y]; ring
    _ ≤ 2*(2^extra*y)+y*(32768*2^extra) :=
      add_le_add (mul_le_mul_of_nonneg_left double (by norm_num)) one
    _ = 32770*2^extra*((x-1)/2) := by dsimp [y]; ring

theorem growth {j h total : ℕ} {x z : ℚ} (chain : AbovePrecision j h total x z) :
    x*(3/2 : ℚ)^j ≤ z*32770^h*2^total := by
  induction chain with
  | nil x => simp
  | @odd j h total x z _ ih =>
    rw [pow_succ]
    calc
      x*((3/2 : ℚ)^j*(3/2)) = ((3/2)*x)*(3/2)^j := by ring
      _ ≤ z*32770^h*2^total := ih
  | @half j h total extra x z gap _ ih =>
    have nonnegative : 0 ≤ (32770 : ℚ)*2^extra := by positivity
    calc
      x*(3/2 : ℚ)^j ≤ (32770*2^extra*((x-1)/2))*(3/2)^j :=
        mul_le_mul_of_nonneg_right (half_scale gap) (by positivity)
      _ = (32770*2^extra)*(((x-1)/2)*(3/2)^j) := by ring
      _ ≤ (32770*2^extra)*(z*32770^h*2^total) := mul_le_mul_of_nonneg_left ih nonnegative
      _ = z*32770^(h+1)*2^(total+extra) := by rw [pow_succ, pow_add]; ring

theorem above_clock {j h total : ℕ} {x z : ℚ} (chain : AbovePrecision j h total x z)
    (start : 1 ≤ x) (finish : z < 1) : 3*j < 77*h+6*total := by
  have bound : (3/2 : ℚ)^j < (32770 : ℚ)^h*2^total := by
    calc
      (3/2 : ℚ)^j = 1*(3/2)^j := by simp
      _ ≤ x*(3/2)^j := mul_le_mul_of_nonneg_right start (by positivity)
      _ ≤ z*32770^h*2^total := growth chain
      _ < (32770 : ℚ)^h*2^total := by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right finish (by positivity : 0 < (32770 : ℚ)^h))
            (by positivity : 0 < (2 : ℚ)^total)
  have hbase : (32770 : ℚ)^3 ≤ (3/2 : ℚ)^77 := by norm_num
  have dbase : (2 : ℚ)^3 ≤ (3/2 : ℚ)^6 := by norm_num
  have compare : (3/2 : ℚ)^(3*j) < (3/2 : ℚ)^(77*h+6*total) := by
    calc
      (3/2 : ℚ)^(3*j) = ((3/2)^j)^3 := by rw [Nat.mul_comm 3 j, pow_mul]
      _ < ((32770 : ℚ)^h*2^total)^3 := pow_lt_pow_left₀ bound (by positivity) (by decide)
      _ = ((32770 : ℚ)^3)^h*((2 : ℚ)^3)^total := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [Nat.mul_comm h 3, Nat.mul_comm total 3]
      _ ≤ ((3/2 : ℚ)^77)^h*((3/2 : ℚ)^6)^total :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_left₀ (by positivity) dbase _)
          (by positivity) (by positivity)
      _ = (3/2 : ℚ)^(77*h+6*total) := by rw [pow_add, pow_mul, pow_mul]
  exact (pow_lt_pow_iff_right₀ (a := (3/2 : ℚ)) (by norm_num)).mp compare

theorem price_precision {tau j f r h e beta total : ℕ}
    (time : tau=j+f+r) (halves : f=h+1+e) (oddBound : 3*j<77*h+6*total)
    (price : 27*f<tau+6+9*beta) (bonus : beta≤2) :
    tau+159+2079*e < 81*r+162*total := by omega

private theorem tail_growth (k : ℕ) : 243*(9+k) ≤ 2*3^(8+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8+(k+1)=8+k+1 by omega, pow_succ]
    omega

theorem large_clock_precision {tau r e n total : ℕ} (large : 2048≤tau)
    (n_pos : 0<n) (time : tau=2*n+2*e) (tail : 3^(r-1) ∣ n)
    (price : tau+159+2079*e < 81*r+162*total) : tau < 243*total := by
  have tailBound : 243*r ≤ tau := by
    by_cases small : r<9
    · omega
    · have scaled := tail_growth (r-9)
      rw [show 9+(r-9)=r by omega, show 8+(r-9)=r-1 by omega] at scaled
      have nBound : 3^(r-1)≤n := Nat.le_of_dvd n_pos tail
      omega
  omega

/-- Above-one growth, the unchanged cash inequality and the exact below-one
3-adic tail condition impose a linear total precision requirement. -/
theorem paid_precision {tau j f r h e beta n total : ℕ} {x z : ℚ}
    (chain : AbovePrecision j h total x z) (start : 1≤x) (finish : z<1)
    (clock : tau=j+f+r) (halfCount : f=h+1+e)
    (price : 27*f<tau+6+9*beta) (bonus : beta≤2)
    (n_pos : 0<n) (tailClock : tau=2*n+2*e) (tail : 3^(r-1) ∣ n)
    (large : 2048≤tau) : tau < 243*total :=
  large_clock_precision large n_pos tailClock tail
    (price_precision clock halfCount (above_clock chain start finish) price bonus)

/-- Choose the smallest precision exponent that certifies a positive dyadic
output. A positive minimal exponent also gives a strict upper bound. -/
theorem dyadic_precision {numerator depth : ℕ} (positive : 0<numerator) :
    ∃ extra ≤ depth-15,
      (1 : ℚ)/(32768*2^extra) ≤ (numerator : ℚ)/2^depth ∧
        (0<extra → (numerator : ℚ)/2^depth < (1 : ℚ)/(32768*2^(extra-1))) := by
  let fits (extra : ℕ) := (1 : ℚ)/(32768*2^extra) ≤ (numerator : ℚ)/2^depth
  have atDepth : fits (depth-15) := by
    dsimp [fits]
    have power : 0 < (2 : ℚ)^depth := by positivity
    have lower : (1 : ℚ) ≤ (numerator : ℚ) := by exact_mod_cast positive
    calc
      (1 : ℚ)/(32768*2^(depth-15)) ≤ (1 : ℚ)/2^depth := by
        apply div_le_div_of_nonneg_left (by norm_num) power
        rw [show (32768 : ℚ) = 2^15 by norm_num, ← pow_add]
        exact (pow_le_pow_iff_right₀ (a := (2 : ℚ)) (by norm_num)).mpr (by omega)
      _ ≤ (numerator : ℚ)/2^depth := div_le_div_of_nonneg_right lower power.le
  have some : ∃ extra, fits extra := ⟨depth-15,atDepth⟩
  refine ⟨Nat.find some,Nat.find_min' some atDepth,Nat.find_spec some,?_⟩
  intro greater
  have smaller : Nat.find some-1 < Nat.find some := by omega
  exact lt_of_not_ge (Nat.find_min some smaller)

private theorem sum_bound (values : List ℕ) (bound : ℕ) (each : ∀ p ∈ values, p≤bound) :
    values.sum ≤ values.length*bound := by
  induction values with
  | nil => simp
  | cons first rest ih =>
    have one := each first (by simp)
    have later := ih (fun p hp => each p (by simp [hp]))
    rw [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

/-- A global precision bound forces some actual half with high precision,
unless the number of charged halves grows with the clock. -/
theorem some_large_charge {tau : ℕ} {charges : List ℕ} {bound : ℕ}
    (budget : tau<243*charges.sum) (limited : 243*(charges.length*bound)≤tau) :
    ∃ p ∈ charges, bound<p := by
  by_contra! each
  have sm := sum_bound charges bound each
  exact (Nat.not_le_of_lt budget) ((Nat.mul_le_mul_left 243 sm).trans limited)

private theorem positive_sum (charges : List ℕ) :
    (charges.filter (fun p => decide (0<p))).sum = charges.sum := by
  induction charges with
  | nil => rfl
  | cons p rest ih =>
    by_cases positive : 0<p
    · simp [positive, ih]
    · have zero : p=0 := by omega
      simp [zero, ih]

theorem some_large_reset {tau : ℕ} {charges : List ℕ} {bound : ℕ}
    (budget : tau<243*charges.sum)
    (limited : 243*((charges.filter (fun p => decide (0<p))).length*bound)≤tau) :
    ∃ p ∈ charges, bound<p := by
  have filtered := some_large_charge (by rwa [positive_sum]) limited
  obtain ⟨p,member,large⟩ := filtered
  exact ⟨p,List.mem_of_mem_filter member,large⟩

/-- A half that stays above one after a charged half needs a block of odd
reverse moves whose length grows with the precision of the charged half. -/
theorem odd_wait_after_reset {extra odds : ℕ} {y : ℚ}
    (tiny : y < 1/(2 : ℚ)^(14+extra)) (next : 1 < y*(3/2 : ℚ)^odds) :
    5*(14+extra) < 3*odds := by
  have p : 0 < (2 : ℚ)^(14+extra) := by positivity
  have q : 0 < (3/2 : ℚ)^odds := by positivity
  have larger : (2 : ℚ)^(14+extra) < (3/2 : ℚ)^odds := by
    have upper : y*(3/2 : ℚ)^odds < (1/(2 : ℚ)^(14+extra))*(3/2)^odds :=
      mul_lt_mul_of_pos_right tiny q
    have cross := (lt_div_iff₀ p).mp (show (1 : ℚ) < (3/2 : ℚ)^odds/(2 : ℚ)^(14+extra) by
      simpa only [one_div_mul_eq_div] using next.trans upper)
    simpa using cross
  have compare : (2 : ℚ)^(5*(14+extra)) < (2 : ℚ)^(3*odds) := by
    calc
      (2 : ℚ)^(5*(14+extra)) = ((2 : ℚ)^(14+extra))^5 := by
        rw [Nat.mul_comm 5 (14+extra),pow_mul]
      _ < ((3/2 : ℚ)^odds)^5 := pow_lt_pow_left₀ larger (by positivity) (by decide)
      _ = ((3/2 : ℚ)^5)^odds := by rw [← pow_mul, Nat.mul_comm odds 5, pow_mul]
      _ ≤ ((2 : ℚ)^3)^odds := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (2 : ℚ)^(3*odds) := (pow_mul ..).symm
  exact (pow_lt_pow_iff_right₀ (a := (2 : ℚ)) (by norm_num)).mp compare


/-- Integration bridge: a landed `OneFamilyCashNearOne.AboveChain` (every
half lands at displacement at least `1/32768`, i.e. precision exponent
zero) is an `AbovePrecision` chain of total precision zero. -/
theorem aboveChain_to_abovePrecision {j h : ℕ} {x z : ℚ}
    (chain : CollatzConjecture.OneFamilyCashNearOne.AboveChain j h x z) :
    AbovePrecision j h 0 x z := by
  induction chain with
  | nil x => exact .nil x
  | odd _ ih => exact .odd ih
  | half gap _ ih =>
    refine AbovePrecision.half (extra := 0) ?_ ih
    simpa using gap

/-- Zero total precision is impossible at clock at least 2048: the
precision bound `tau < 243*0` is contradictory, so a payable receiver
must have a near-one half of positive precision. -/
theorem false_of_aboveChain_precision {tau j f r h e beta n : ℕ} {x z : ℚ}
    (chain : CollatzConjecture.OneFamilyCashNearOne.AboveChain j h x z)
    (start : 1 ≤ x) (finish : z < 1)
    (clock : tau = j + f + r) (halfCount : f = h + 1 + e)
    (price : 27*f < tau + 6 + 9*beta) (bonus : beta ≤ 2)
    (n_pos : 0 < n) (tailClock : tau = 2*n + 2*e) (tail : 3^(r-1) ∣ n)
    (large : 2048 ≤ tau) : False := by
  have hlt := paid_precision (aboveChain_to_abovePrecision chain) start finish
    clock halfCount price bonus n_pos tailClock tail large
  omega

end CollatzConjecture.OneFamilyCashResetPrecision
