import Mathlib

namespace CollatzConjecture.TriplingRationalLandingSign

/-- A shortcut orbit keeps its original odd denominator. The numerator and
the affine data evolve together without rational normalization. -/
structure Prefix where
  numerator : ℤ
  odds : ℕ
  bias : ℕ

def next (q : ℤ) (n : ℕ) (p : Prefix) : Prefix :=
  if p.numerator % 2 = 0 then
    ⟨p.numerator / 2, p.odds, p.bias⟩
  else
    ⟨(3 * p.numerator + q) / 2, p.odds + 1, 3 * p.bias + 2 ^ n⟩

def trace (q x : ℤ) : ℕ → Prefix
  | 0 => ⟨x, 0, 0⟩
  | n + 1 => next q n (trace q x n)

theorem power_three_odd (ell : ℕ) : (3 : ℤ)^ell % 2 = 1 := by
  obtain ⟨u, hu⟩ : Odd ((3 : ℤ)^ell) := (by decide : Odd (3 : ℤ)).pow
  rw [hu]
  omega

theorem affine_prefix (q x : ℤ) (hq : q % 2 = 1) (n : ℕ) :
    (2 : ℤ) ^ n * (trace q x n).numerator =
      3 ^ (trace q x n).odds * x + q * (trace q x n).bias ∧
    (trace q x n).odds ≤ n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
      let p := trace q x n
      have ih_affine : (2 : ℤ)^n * p.numerator = 3^p.odds * x + q * p.bias := ih.1
      have ih_count : p.odds ≤ n := ih.2
      change (2 : ℤ)^(n + 1) * (next q n p).numerator =
        3^(next q n p).odds * x + q * (next q n p).bias ∧ (next q n p).odds ≤ n + 1
      by_cases hp : p.numerator % 2 = 0
      · simp only [next, hp, ite_eq_left]
        constructor
        · have half : 2 * (p.numerator / 2) = p.numerator := by omega
          rw [pow_succ, mul_assoc, half, ih_affine]
        · exact Nat.le_succ_of_le ih_count
      · simp only [next, hp, ite_false]
        constructor
        · have half : 2 * ((3 * p.numerator + q) / 2) = 3 * p.numerator + q := by omega
          rw [pow_succ, mul_assoc, half, pow_succ]
          push_cast
          calc
            (2 : ℤ)^n * (3 * p.numerator + q) = 3 * (2^n * p.numerator) + q * 2^n := by ring
            _ = _ := by rw [ih_affine]; ring
        · exact Nat.succ_le_succ ih_count

/-- Once a nonzero rational lies above −1/3, all subsequent nonzero values
stay above −1/3, including any integer landing. -/
private theorem safe_next (q : ℤ) (hq : q % 2 = 1) (qpos : 0 < q) (n : ℕ) (p : Prefix)
    (safe : -q < 3 * p.numerator) (hne : p.numerator ≠ 0) :
    -q < 3 * (next q n p).numerator ∧ (next q n p).numerator ≠ 0 := by
  by_cases hp : p.numerator % 2 = 0
  · simp only [next, hp, ite_eq_left]
    omega
  · simp only [next, hp, ite_false]
    omega

theorem safe_later (q x : ℤ) (hq : q % 2 = 1) (qpos : 0 < q) (n m : ℕ)
    (safe : -q < 3 * (trace q x n).numerator) (hne : (trace q x n).numerator ≠ 0) :
    -q < 3 * (trace q x (n + m)).numerator ∧ (trace q x (n + m)).numerator ≠ 0 := by
  induction m with
  | zero => exact ⟨safe, hne⟩
  | succ m ih => exact safe_next q hq qpos (n + m) (trace q x (n + m)) ih.1 ih.2

theorem not_integral_before_precision (B ell n : ℕ) (h : n < ell) (M : ℤ) :
    (trace ((3 : ℤ)^ell) (1 - (B : ℤ) * 3^ell) n).numerator ≠ 3^ell * M := by
  let q : ℤ := 3^ell
  let x : ℤ := 1 - (B : ℤ) * q
  let p := trace q x n
  have qodd : q % 2 = 1 := power_three_odd ell
  obtain ⟨aff, count⟩ := affine_prefix q x qodd n
  change (2 : ℤ)^n * p.numerator = 3^p.odds * x + q * p.bias at aff
  change p.odds ≤ n at count
  intro eq
  change p.numerator = q * M at eq
  rw [eq] at aff
  have expanded : 3^p.odds * x + q * (p.bias : ℤ) =
      3^p.odds + q * ((p.bias : ℤ) - 3^p.odds * (B : ℤ)) := by dsimp [x]; ring
  rw [expanded] at aff
  have divide : q ∣ (3 : ℤ)^p.odds := by
    refine ⟨2^n * M - ((p.bias : ℤ) - 3^p.odds * (B : ℤ)), ?_⟩
    calc
      (3 : ℤ)^p.odds = ((2 : ℤ)^n * (q * M)) - q * ((p.bias : ℤ) - 3^p.odds * (B : ℤ)) := by rw [aff]; ring
      _ = _ := by ring
  have hl : (3 : ℤ)^p.odds < q := pow_lt_pow_right₀ (by norm_num) (lt_of_le_of_lt count h)
  exact (not_le_of_gt hl) (Int.le_of_dvd (by positivity) divide)

/-- The finite slope obstruction holds for every integral landing at or
after the recorded parity trace, in particular for the first landing. -/
theorem nonpositive_requires_weight (B ell N m : ℕ) (precision : N < ell) (M : ℤ)
    (land : (trace ((3 : ℤ)^ell) (1 - (B : ℤ) * 3^ell) (N + m)).numerator = 3^ell * M)
    (nonpos : M ≤ 0) :
    2^N < 3 * B * 3^(trace ((3 : ℤ)^ell) (1 - (B : ℤ) * 3^ell) N).odds := by
  let q : ℤ := 3^ell
  let x : ℤ := 1 - (B : ℤ) * q
  let p := trace q x N
  have qpos : 0 < q := by dsimp [q]; positivity
  have qodd : q % 2 = 1 := power_three_odd ell
  have nz : p.numerator ≠ 0 := by
    intro zero
    apply not_integral_before_precision B ell N precision 0
    simpa [q, p, x] using zero
  have aff := (affine_prefix q x qodd N).1
  change (2 : ℤ)^N * p.numerator = 3^p.odds * x + q * p.bias at aff
  change 2^N < 3 * B * 3^p.odds
  by_contra! small
  have small' : (3 : ℤ) * (B : ℤ) * 3^p.odds ≤ 2^N := by exact_mod_cast small
  have paid : -q < 3 * p.numerator := by
    have hmul : 0 ≤ q * (2^N - 3 * (B : ℤ) * 3^p.odds) :=
      mul_nonneg (le_of_lt qpos) (sub_nonneg.mpr small')
    have hbias : 0 ≤ 3 * q * (p.bias : ℤ) := by positivity
    have hpow : 0 < (3 : ℤ)^p.odds := by positivity
    dsimp only [x] at aff
    have hidentity : (2 : ℤ)^N * (3 * p.numerator + q) =
        q * (2^N - 3 * (B : ℤ) * 3^p.odds) + 3 * q * (p.bias : ℤ) + 3 * 3^p.odds := by
      calc
        _ = 3 * ((2 : ℤ)^N * p.numerator) + q * 2^N := by ring
        _ = _ := by rw [aff]; ring
    have hstrict : 0 < (2 : ℤ)^N * (3 * p.numerator + q) := by rw [hidentity]; linarith
    have hpstrict : 0 < 3 * p.numerator + q := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2 : ℤ)^N) h)) hstrict
    omega
  have later := (safe_later q x qodd qpos N m paid nz).1
  change (trace q x (N + m)).numerator = q * M at land
  rw [land] at later
  have neq : M ≠ 0 := by
    intro hM0
    have hnz := (safe_later q x qodd qpos N m paid nz).2
    apply hnz
    simp [land, hM0]
  have hminus : M ≤ -1 := by omega
  have hmprice := mul_le_mul_of_nonneg_left hminus qpos.le
  linarith


end CollatzConjecture.TriplingRationalLandingSign

namespace CollatzConjecture.TriplingRationalLandingSign

/-- The newest parity bit appears first. Reversal does not change its weight. -/
def word (q x : ℤ) : (n : ℕ) → Fin n → Bool
  | 0 => Fin.elim0
  | n + 1 => Fin.cons (decide ((trace q x n).numerator % 2 ≠ 0)) (word q x n)

theorem word_weight (q x : ℤ) (n : ℕ) :
    (Finset.univ.filter (fun i => word q x n i = true)).card = (trace q x n).odds := by
  induction n with
  | zero => simp [word, trace]
  | succ n ih =>
      rw [Fin.card_filter_univ_succ]
      by_cases even : (trace q x n).numerator % 2 = 0
      · simpa [word, trace, next, even] using ih
      · simpa [word, trace, next, even] using congrArg (fun j : ℕ => j + 1) ih

theorem trace_data_of_word_eq (q x r y : ℤ) (n : ℕ) (h : word q x n = word r y n) :
    (trace q x n).odds = (trace r y n).odds ∧ (trace q x n).bias = (trace r y n).bias := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have initial : word q x n = word r y n := by
        funext i
        simpa [word] using congrFun h i.succ
      obtain ⟨odds, bias⟩ := ih initial
      have last := congrFun h (0 : Fin (n+1))
      by_cases even : (trace q x n).numerator % 2 = 0 <;>
        by_cases other : (trace r y n).numerator % 2 = 0 <;>
        simp_all [word, trace, next]

def exponentWord (B N ell : ℕ) : Fin N → Bool :=
  word ((3 : ℤ)^ell) (1 - (B : ℤ)*3^ell) N

/-- Identical parity words force congruent powers of three. The proof uses
the cross-difference of the two rational starts with odd denominators. -/
theorem exponent_difference_dvd {B N ell ell' : ℕ}
    (same : exponentWord B N ell = exponentWord B N ell') :
    (2 : ℤ)^N ∣ (3 : ℤ)^ell' - (3 : ℤ)^ell := by
  let q : ℤ := 3^ell
  let r : ℤ := 3^ell'
  let x := 1 - (B : ℤ)*q
  let y := 1 - (B : ℤ)*r
  let p := trace q x N
  let p' := trace r y N
  obtain ⟨ho, hb⟩ := trace_data_of_word_eq q x r y N same
  have aff : (2 : ℤ)^N * p.numerator = 3^p.odds*x + q*p.bias :=
    (affine_prefix q x (power_three_odd ell) N).1
  have aff' : (2 : ℤ)^N * p'.numerator = 3^p.odds*y + r*p.bias := by
    have h := (affine_prefix r y (power_three_odd ell') N).1
    rw [←ho, ←hb] at h
    exact h
  have cop : IsCoprime ((2 : ℤ)^N) ((3 : ℤ)^p.odds) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  apply cop.dvd_of_dvd_mul_left
  refine ⟨p.numerator*r - p'.numerator*q, ?_⟩
  change (3 : ℤ)^p.odds * (r - q) = _
  calc
    _ = (3^p.odds*x + q*p.bias)*r - (3^p.odds*y + r*p.bias)*q := by dsimp [x, y]; ring
    _ = _ := by rw [←aff, ←aff']; ring


end CollatzConjecture.TriplingRationalLandingSign

namespace CollatzConjecture.TriplingRationalLandingSign

/-- A perturbation divisible by the full dyadic precision preserves the
recorded parity data, and its size picks up one factor of three per odd step. -/
theorem trace_shift (q x : ℤ) (n : ℕ) (d : ℤ) :
    let p := trace q x n
    let p' := trace q (x + 2^n*d) n
    p'.numerator = p.numerator + 3^p.odds*d ∧ p'.odds = p.odds ∧ p'.bias = p.bias := by
  induction n generalizing d with
  | zero => simp [trace]
  | succ n ih =>
      let p := trace q x n
      let p' := trace q (x + 2^n*(2*d)) n
      let delta := (3 : ℤ)^p.odds*d
      have start : x + (2 : ℤ)^(n+1)*d = x + 2^n*(2*d) := by rw [pow_succ]; ring
      obtain ⟨hn, ho, hb⟩ : p'.numerator = p.numerator + 3^p.odds*(2*d) ∧
          p'.odds = p.odds ∧ p'.bias = p.bias := ih (2*d)
      have hnum : p'.numerator = p.numerator + 2*delta := by rw [hn]; dsimp [delta]; ring
      have parity : p'.numerator % 2 = p.numerator % 2 := by rw [hnum]; omega
      dsimp only
      rw [start]
      change (next q n p').numerator = (next q n p).numerator + 3^(next q n p).odds*d ∧
        (next q n p').odds = (next q n p).odds ∧ (next q n p').bias = (next q n p).bias
      by_cases even : p.numerator%2 = 0
      · simp only [next, parity, even, ite_true]
        refine ⟨?_, ho, hb⟩
        change p'.numerator/2 = p.numerator/2 + delta
        rw [hnum]
        omega
      · simp only [next, parity, even, ite_false]
        refine ⟨?_, by rw [ho], by rw [hb]⟩
        rw [hnum, pow_succ]
        have gain : (3 : ℤ)^p.odds * 3 * d = 3*delta := by dsimp [delta]; ring
        rw [gain]
        omega

private theorem next_neg_seven (q : ℤ) (odd : q%2 = 1) (n : ℕ) (p : Prefix)
    (h : p.numerator = -7*q) :
    (next q n p).numerator = -10*q ∧ (next q n p).odds = p.odds+1 := by
  have phase : (-7*q)%2 ≠ 0 := by omega
  constructor
  · simp only [next, h, phase, ite_false]
    omega
  · simp only [next, h, phase, ite_false]

private theorem next_neg_ten (q : ℤ) (n : ℕ) (p : Prefix)
    (h : p.numerator = -10*q) :
    (next q n p).numerator = -5*q ∧ (next q n p).odds = p.odds := by
  have phase : (-10*q)%2 = 0 := by omega
  constructor
  · simp only [next, h, phase, ite_true]
    omega
  · simp only [next, h, phase, ite_true]

private theorem next_neg_five (q : ℤ) (odd : q%2 = 1) (n : ℕ) (p : Prefix)
    (h : p.numerator = -5*q) :
    (next q n p).numerator = -7*q ∧ (next q n p).odds = p.odds+1 := by
  have phase : (-5*q)%2 ≠ 0 := by omega
  constructor
  · simp only [next, h, phase, ite_false]
    omega
  · simp only [next, h, phase, ite_false]

theorem native_cycle (q : ℤ) (odd : q%2 = 1) (j : ℕ) :
    (trace q (-7*q) (3*j)).numerator = -7*q ∧ (trace q (-7*q) (3*j)).odds = 2*j := by
  induction j with
  | zero => simp [trace]
  | succ j ih =>
      let p := trace q (-7*q) (3*j)
      let p1 := next q (3*j) p
      let p2 := next q (3*j+1) p1
      have h1 := next_neg_seven q odd (3*j) p ih.1
      have h2 := next_neg_ten q (3*j+1) p1 h1.1
      have h3 := next_neg_five q odd (3*j+1+1) p2 h2.1
      rw [show 3*(j+1) = 3*j+1+1+1 by omega]
      change (next q (3*j+1+1) p2).numerator = -7*q ∧
        (next q (3*j+1+1) p2).odds = 2*(j+1)
      exact ⟨h3.1, by rw [h3.2, h2.2, h1.2, ih.2]; omega⟩

private theorem native_table (q : ℤ) (odd : q%2 = 1) (j r : ℕ) (hr : r<3) :
    let ell := j + if r=2 then 1 else 0
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    let p := trace q (-7*q) (3*j+r)
    p.numerator = -(B : ℤ)*q ∧ p.odds = (3*j+r)-ell := by
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  have base := native_cycle q odd j
  let p := trace q (-7*q) (3*j)
  let p1 := next q (3*j) p
  have h1 := next_neg_seven q odd (3*j) p base.1
  have h2 := next_neg_ten q (3*j+1) p1 h1.1
  rcases cases with rfl|rfl|rfl
  · change p.numerator = -7*q ∧ p.odds = 3*j-j
    exact ⟨base.1, by rw [base.2]; omega⟩
  · change p1.numerator = -10*q ∧ p1.odds = 3*j+1-j
    exact ⟨h1.1, by rw [h1.2, base.2]; omega⟩
  · change (next q (3*j+1) p1).numerator = -5*q ∧
      (next q (3*j+1) p1).odds = 3*j+2-(j+1)
    exact ⟨h2.1, by rw [h2.2, h1.2, base.2]; omega⟩

theorem native_numerator (j r : ℕ) (hr : r<3) :
    let a := 3*j+r
    let ell := j + if r=2 then 1 else 0
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    (trace ((3 : ℤ)^a) (2^a-7*3^a) a).numerator =
      3^(a-ell) * (1-(B : ℤ)*3^ell) := by
  let a := 3*j+r
  let ell := j + if r=2 then 1 else 0
  let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
  let q : ℤ := 3^a
  have hell : ell ≤ a := by dsimp [ell, a]; split <;> omega
  have powq : q = 3^(a-ell) * 3^ell := by
    dsimp only [q]
    rw [←pow_add, Nat.sub_add_cancel hell]
  obtain ⟨state, odds⟩ := native_table q (power_three_odd a) j r hr
  have shifted := (trace_shift q (-7*q) a 1).1
  change (trace q (2^a-7*3^a) a).numerator = 3^(a-ell) * (1-(B : ℤ)*3^ell)
  rw [show (2 : ℤ)^a-7*3^a = -7*q+2^a*1 by dsimp [q]; ring, shifted]
  change (trace q (-7*q) a).numerator = -(B : ℤ)*q at state
  change (trace q (-7*q) a).odds = a-ell at odds
  rw [state, odds, powq]
  ring

private def numeratorStep (q x : ℤ) : ℤ :=
  if x % 2 = 0 then x/2 else (3*x+q)/2

private theorem numerator_next (q : ℤ) (n : ℕ) (p : Prefix) :
    (next q n p).numerator = numeratorStep q p.numerator := by
  unfold next numeratorStep
  split <;> rfl

theorem numerator_append (q x : ℤ) (first later : ℕ) :
    (trace q x (first+later)).numerator = (trace q (trace q x first).numerator later).numerator := by
  induction later with
  | zero => rfl
  | succ later ih => rw [Nat.add_succ, trace, trace, numerator_next, numerator_next, ih]

private theorem numeratorStep_scale (w q x : ℤ) (hw : w%2=1) (hq : q%2=1) :
    numeratorStep (w*q) (w*x) = w*numeratorStep q x := by
  have parity : (w*x)%2 = x%2 := by rw [Int.mul_emod, hw, one_mul, Int.emod_emod]
  have denom : (w*q)%2 = 1 := by rw [Int.mul_emod, hw, hq]; decide
  by_cases even : x%2=0
  · have scaledEven : (w*x)%2=0 := parity.trans even
    simp only [numeratorStep, scaledEven, even, ite_true]
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    have half : 2*(x/2)=x := by omega
    calc
      _ = w*x := by omega
      _ = w*(2*(x/2)) := by rw [half]
      _ = _ := by ring
  · have scaledOdd : (w*x)%2≠0 := fun hz => even (parity.symm.trans hz)
    simp only [numeratorStep, scaledOdd, even, ite_false]
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    have half : 2*((3*x+q)/2)=3*x+q := by omega
    calc
      _ = 3*(w*x)+w*q := by omega
      _ = w*(3*x+q) := by ring
      _ = w*(2*((3*x+q)/2)) := by rw [half]
      _ = _ := by ring

theorem numerator_scale (w q x : ℤ) (hw : w%2=1) (hq : q%2=1) (n : ℕ) :
    (trace (w*q) (w*x) n).numerator = w*(trace q x n).numerator := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace, trace, numerator_next, numerator_next, ih, numeratorStep_scale _ _ _ hw hq]

/-- Any integral landing of the original rational after a native phase with
positive remaining denominator exponent is also a landing of its normalized
post-native rational. There can be no integral landing before that phase. -/
theorem native_landing_transfer (j r n : ℕ) (hr : r < 3) (M : ℤ)
    (land : (trace ((3 : ℤ)^(3*j+r)) (2^(3*j+r)-7*3^(3*j+r)) n).numerator = 3^(3*j+r)*M) :
    let ell := j + if r=2 then 1 else 0
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    0 < ell → ∃ m : ℕ, (trace ((3 : ℤ)^ell) (1-(B : ℤ)*3^ell) m).numerator = 3^ell*M := by
  let a := 3*j+r
  let ell := j + if r=2 then 1 else 0
  let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
  let q : ℤ := 3^a
  let q' : ℤ := 3^ell
  let w : ℤ := 3^(a-ell)
  let x : ℤ := 2^a-7*q
  let y : ℤ := 1-(B : ℤ)*q'
  change 0 < ell → ∃ m : ℕ, (trace q' y m).numerator = q'*M
  intro hell0
  have hell : ell ≤ a := by dsimp [ell, a]; split <;> omega
  have qeq : q = w*q' := by dsimp only [q, w, q']; rw [←pow_add, Nat.sub_add_cancel hell]
  have native : (trace q x a).numerator = w*y := native_numerator j r hr
  have wo : w%2=1 := power_three_odd (a-ell)
  have qo : q%2=1 := power_three_odd a
  have q'o : q'%2=1 := power_three_odd ell
  have wn : w ≠ 0 := by dsimp [w]; positivity
  change (trace q x n).numerator = q*M at land
  have after : a ≤ n := by
    by_contra! early
    have stepAfter : (trace q x a).numerator = q*(trace 1 M (a-n)).numerator := calc
      _ = (trace q x (n+(a-n))).numerator := by rw [Nat.add_sub_of_le early.le]
      _ = (trace q (q*M) (a-n)).numerator := by rw [numerator_append, land]
      _ = _ := by
        simpa only [mul_one] using numerator_scale q 1 M qo (by decide) (a-n)
    rw [native] at stepAfter
    have equality : w*y = w*(q'*(trace 1 M (a-n)).numerator) := by
      calc
        _ = _ := stepAfter
        _ = _ := by rw [qeq, mul_assoc]
    have integral := mul_left_cancel₀ wn equality
    exact not_integral_before_precision B ell 0 hell0 _ integral
  refine ⟨n-a, mul_left_cancel₀ wn ?_⟩
  calc
    w*(trace q' y (n-a)).numerator = (trace (w*q') (w*y) (n-a)).numerator :=
      (numerator_scale w q' y wo q'o (n-a)).symm
    _ = (trace q x (a+(n-a))).numerator := by
      rw [←qeq, ←native]
      exact (numerator_append q x a (n-a)).symm
    _ = q*M := by rw [Nat.add_sub_of_le after, land]
    _ = _ := by rw [qeq, mul_assoc]


end CollatzConjecture.TriplingRationalLandingSign

namespace G4PowerOrder

private theorem even_of_pow_three_mod_four {d : ℕ} (h : 1 ≡ 3^d [MOD 4]) : Even d := by
  rcases Nat.even_or_odd d with he | ho
  · exact he
  obtain ⟨t, ht⟩ := ho
  have hdt : d = 2*t+1 := by omega
  rw [hdt] at h
  have hsq : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
  have hone : (3:ℕ)^(2*t+1) ≡ 3 [MOD 4] := by
    rw [pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using (hsq.pow t).mul_right 3
  exact False.elim ((by decide : ¬ (1:ℕ) ≡ 3 [MOD 4]) (h.trans hone))

/-- The order factor needed for injectivity, including the small case `N = 2`. -/
theorem pow_three_period_dvd {N d : ℕ} (hN : 2 ≤ N) (h : 1 ≡ 3^d [MOD 2^N]) :
    2^(N-2) ∣ d := by
  by_cases hd : d = 0
  · simp [hd]
  have heven := even_of_pow_three_mod_four (h.of_dvd (Nat.pow_dvd_pow 2 hN))
  have hnonzero : 3^d - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd (by decide : 1 < 3))
  have hdvd : 2^N ∣ 3^d - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow d 3 (by decide))).mp h
  have hv := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hnonzero).mp hdvd
  have hval := Nat.multiplicity_pow_two_sub_one (x := 3) (by decide) (by decide) hd heven
  have h4 : multiplicity (2:ℕ) 4 = 2 := multiplicity_pow_self_of_prime Nat.prime_two.prime 2
  have h2 : multiplicity (2:ℕ) 2 = 1 := Nat.multiplicity_self (by decide)
  norm_num only [show (3:ℕ) + 1 = 4 by decide, show (3:ℕ) - 1 = 2 by decide, h4, h2] at hval
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hd).mpr (by omega)

theorem exponents_eq_of_modEq_of_sub_lt {N a b : ℕ} (hN : 2 ≤ N) (hab : a ≤ b)
    (hd : b-a < 2^(N-2)) (h : (3:ℕ)^a ≡ 3^b [MOD 2^N]) : a = b := by
  have hmul : (3:ℕ)^a*1 ≡ 3^a*3^(b-a) [MOD 2^N] := by
    rw [Nat.mul_one, ← pow_add, Nat.add_sub_of_le hab]
    exact h
  have hc : Nat.Coprime (2^N) (3^a) := Nat.Coprime.pow N a (by decide : Nat.Coprime 2 3)
  have hred := Nat.ModEq.cancel_left_of_coprime hc hmul
  have hdiv := pow_three_period_dvd hN hred
  by_contra hne
  have hbpos : 0 < b-a := by omega
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hbpos hdiv)) hd

theorem pow_three_interval_injective {N start width a b : ℕ} (hN : 2 ≤ N)
    (hwidth : width ≤ 2^(N-2))
    (ha₀ : start ≤ a) (ha₁ : a < start+width)
    (hb₀ : start ≤ b) (hb₁ : b < start+width)
    (h : (3:ℕ)^a ≡ 3^b [MOD 2^N]) : a = b := by
  rcases le_total a b with hab | hba
  · exact exponents_eq_of_modEq_of_sub_lt hN hab (by omega) h
  · exact (exponents_eq_of_modEq_of_sub_lt hN hba (by omega) h.symm).symm

theorem pow_three_interval_injective_of_int_dvd {N start width a b : ℕ} (hN : 2 ≤ N)
    (hwidth : width ≤ 2^(N-2))
    (ha₀ : start ≤ a) (ha₁ : a < start+width)
    (hb₀ : start ≤ b) (hb₁ : b < start+width)
    (h : (2:ℤ)^N ∣ (3:ℤ)^b - 3^a) : a = b := by
  apply pow_three_interval_injective hN hwidth ha₀ ha₁ hb₀ hb₁
  exact Nat.modEq_iff_dvd.mpr (by simpa using h)

end G4PowerOrder

open scoped BigOperators

namespace G4ParityCount

def oddSupport {N : ℕ} (word : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => word i = true)

theorem oddSupport_injective (N : ℕ) : Function.Injective (@oddSupport N) := by
  intro x y h
  funext i
  have hi : (i ∈ oddSupport x) ↔ (i ∈ oddSupport y) := by rw [h]
  have hb : (x i = true) ↔ (y i = true) := by simpa [oddSupport] using hi
  cases hx : x i <;> cases hy : y i <;> simp_all

def weightLayer (N o : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard o

def testWords (N : ℕ) (test : ℕ → Prop) [DecidablePred test] :
    Finset (Finset (Fin N)) :=
  ((Finset.range (N+1)).filter test).biUnion (weightLayer N)

theorem card_testWords (N : ℕ) (test : ℕ → Prop) [DecidablePred test] :
    (testWords N test).card =
      ∑ o ∈ (Finset.range (N+1)).filter test, N.choose o := by
  have disjoint : (((Finset.range (N+1)).filter test : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (weightLayer N) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro w ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans
      (Finset.mem_powersetCard.mp hb).2)
  unfold testWords
  rw [Finset.card_biUnion disjoint]
  simp [weightLayer]

/-- The disjoint weight-layer union contains exactly the words satisfying the test. -/
theorem mem_testWords {N : ℕ} {test : ℕ → Prop} [DecidablePred test]
    {word : Finset (Fin N)} : word ∈ testWords N test ↔ test word.card := by
  constructor
  · intro h
    obtain ⟨o, ho, hw⟩ := Finset.mem_biUnion.mp h
    rw [(Finset.mem_powersetCard.mp hw).2]
    exact (Finset.mem_filter.mp ho).2
  · intro h
    apply Finset.mem_biUnion.mpr
    refine ⟨word.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩, ?_⟩
    · exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ word)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩

/-- Identify a Boolean word with the set of its odd positions. An injective family of
words satisfying a weight test is bounded by the sum of the corresponding layers. -/
theorem card_le_choose_sum {α : Type*} {N : ℕ} (ids : Finset α)
    (word : α → Finset (Fin N)) (test : ℕ → Prop) [DecidablePred test]
    (injective : Set.InjOn word ids) (bad : ∀ ix ∈ ids, test (word ix).card) :
    ids.card ≤ ∑ o ∈ (Finset.range (N+1)).filter test, N.choose o := by
  have maps : Set.MapsTo word ids (testWords N test) := by
    intro ix hi
    exact mem_testWords.mpr (bad ix hi)
  rw [← card_testWords]
  exact Finset.card_le_card_of_injOn word maps injective

theorem card_le_badSlope_sum {α : Type*} {N C : ℕ} (ids : Finset α)
    (word : α → Finset (Fin N))
    (injective : Set.InjOn word ids)
    (bad : ∀ ix ∈ ids, 2^N < C*3^(word ix).card) :
    ids.card ≤ ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < C*3^o),
      N.choose o :=
  card_le_choose_sum ids word (fun o => 2^N < C*3^o) injective bad

theorem card_le_badSlope_bool_sum {α : Type*} {N C : ℕ} (ids : Finset α)
    (word : α → Fin N → Bool)
    (injective : Set.InjOn word ids)
    (bad : ∀ ix ∈ ids, 2^N < C*3^(oddSupport (word ix)).card) :
    ids.card ≤ ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < C*3^o),
      N.choose o := by
  apply card_le_badSlope_sum ids (fun ix => oddSupport (word ix)) _ bad
  intro x hx y hy h
  exact injective hx hy (oddSupport_injective N h)

end G4ParityCount

open scoped BigOperators

namespace CollatzConjecture.TriplingRationalLandingSign

/-- A short shifted interval contains at most one exponent for each eligible
length-`N` parity word. A nonpositive integral landing can occur only after
that prefix and only at weight above the stated threshold. -/
theorem card_nonpositive_exponents (B N start width : ℕ)
    (hN : 2 ≤ N) (hwidth : width ≤ 2^(N-2)) (ids : Finset ℕ)
    (range : ∀ ell ∈ ids, start ≤ ell ∧ ell < start + width)
    (precision : ∀ ell ∈ ids, N < ell)
    (witness : ∀ ell ∈ ids, ∃ n : ℕ, ∃ M : ℤ, M ≤ 0 ∧
      (trace ((3 : ℤ)^ell) (1 - (B : ℤ) * 3^ell) n).numerator = 3^ell * M) :
    ids.card ≤ ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o := by
  apply G4ParityCount.card_le_badSlope_bool_sum ids (exponentWord B N)
  · intro ell hell ell' hell' same
    exact G4PowerOrder.pow_three_interval_injective_of_int_dvd hN hwidth
      (range ell hell).1 (range ell hell).2 (range ell' hell').1 (range ell' hell').2
      (exponent_difference_dvd same)
  · intro ell hell
    obtain ⟨n, M, nonpos, land⟩ := witness ell hell
    have after : N ≤ n := by
      by_contra! earlier
      exact not_integral_before_precision B ell n (lt_trans earlier (precision ell hell)) M land
    have bound := nonpositive_requires_weight B ell N (n-N) (precision ell hell) M
      (by simpa only [Nat.add_sub_of_le after] using land) nonpos
    change 2^N < 3*B*3^((Finset.univ.filter
      (fun i : Fin N => word ((3 : ℤ)^ell) (1 - (B : ℤ)*3^ell) N i = true)).card)
    rw [word_weight ((3 : ℤ)^ell) (1 - (B : ℤ)*3^ell) N]
    exact bound

#print axioms card_nonpositive_exponents

/-- Finite form for the original rational starts `(2/3)^a - 7`: each
element of `ids` corresponds to one exponent in a fixed class modulo three. -/
theorem card_nonpositive_native_exponents (r N start width : ℕ) (hr : r < 3)
    (hN : 2 ≤ N) (hwidth : width ≤ 2^(N-2)) (ids : Finset ℕ)
    (range : ∀ ell ∈ ids, start ≤ ell ∧ ell < start + width)
    (precision : ∀ ell ∈ ids, N < ell)
    (witness : ∀ ell ∈ ids, ∃ j n : ℕ, ∃ M : ℤ,
      ell = j + (if r=2 then 1 else 0) ∧ M ≤ 0 ∧
      (trace ((3 : ℤ)^(3*j+r)) (2^(3*j+r)-7*3^(3*j+r)) n).numerator = 3^(3*j+r)*M) :
    let B : ℕ := if r=0 then 7 else if r=1 then 10 else 5
    ids.card ≤ ∑ o ∈ (Finset.range (N+1)).filter (fun o => 2^N < 3*B*3^o), N.choose o := by
  dsimp only
  apply card_nonpositive_exponents _ N start width hN hwidth ids range precision
  intro ell hell
  obtain ⟨j, n, M, he, hM, land⟩ := witness ell hell
  have positive : 0 < j + (if r=2 then 1 else 0) := by rw [←he]; exact Nat.zero_lt_of_lt (precision ell hell)
  obtain ⟨m, eq⟩ := native_landing_transfer j r n hr M land positive
  exact ⟨m, M, hM, by simpa only [←he] using eq⟩

#print axioms card_nonpositive_native_exponents

end CollatzConjecture.TriplingRationalLandingSign
