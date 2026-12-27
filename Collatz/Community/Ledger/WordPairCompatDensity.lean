/-! Word-pair compat congruence and density bound arithmetic
(lean-b7026a6961f7), after think-e17b377f52a3 / n-70e159a502,
building on tcejvan19's sparse gates.

Plain significance: verification/formalization of the rigorous
density bound for the general-bridge sparse-gate shape, not a new
mechanism. The gate DP invariant k_DP = (C_g - 2^n*89) + 89*3^o
is proved by induction on the gate word; the compat congruence
ta = Z0 (mod 3^(10-o)) is equivalent, given O = o+o' >= 11, to
3^o*C_b + 2^m*C_g = 2^(n+m)*89 (mod 3^10), equivalently to the
cross-multiplied k_DP form. The DP/enumeration counts themselves
(wordbound sum m=17..249, exact small-m sum, tail sums) enter as
explicit scaled-integer hypotheses; the arithmetic combining them
into total density <= 0.13 << 2/3 is proved. No callback
discharged: density does not give pointwise helper existence, and
splice inputs oor/S/PairSmall-or-cash/Qc remain per class. -/

namespace WordPairCompatDensity

theorem pow_add_int (a : Int) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have e : m + (n + 1) = (m + n) + 1 := by omega
      rw [e, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem mul_pow_int (a b : Int) (m : Nat) :
    (a * b) ^ m = a ^ m * b ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]; ac_rfl

theorem pow_three_ne_zero (o : Nat) : (3 : Int) ^ o ≠ 0 := by
  induction o with
  | zero => decide
  | succ o ih =>
      rw [Int.pow_succ]
      exact Int.mul_ne_zero ih (by decide)

/-- Run a gate word (false = even step, true = odd step) from an
accumulator state `(n, o, C, k)`: even append sends
`k -> k - 2^n*89`; odd append sends `C -> 3*C + 2^n` and
`k -> 3*k + 90*2^n` (n-70e159a502). -/
def run : List Bool -> Nat -> Nat -> Int -> Int -> Nat × Nat × Int × Int
  | [], n, o, C, k => (n, o, C, k)
  | false :: w, n, o, C, k => run w (n + 1) o C (k - (2 : Int) ^ n * 89)
  | true :: w, n, o, C, k =>
      run w (n + 1) (o + 1) (3 * C + (2 : Int) ^ n)
        (3 * k + 90 * (2 : Int) ^ n)

/-- Gate invariant: if `k = (C - 2^n*89) + 89*3^o` initially, it
holds for the final state, and the length grows by the word length.
From `(0,0,0,0)` this gives `k_DP = (C_g - 2^n*89) + 89*3^o`. -/
theorem run_invariant :
    ∀ (w : List Bool) (n o : Nat) (C k : Int),
      k = (C - (2 : Int) ^ n * 89) + 89 * (3 : Int) ^ o ->
      let s := run w n o C k
      s.2.2.2 = (s.2.2.1 - (2 : Int) ^ s.1 * 89) + 89 * (3 : Int) ^ s.2.1 ∧
        s.1 = n + w.length := by
  intro w
  induction w with
  | nil =>
      intro n o C k hk
      exact ⟨hk, rfl⟩
  | cons b w ih =>
      intro n o C k hk
      cases b with
      | false =>
          have h := ih (n + 1) o C (k - (2 : Int) ^ n * 89) (by
            rw [Int.pow_succ]
            omega)
          refine ⟨h.1, ?_⟩
          simp [run, List.length_cons]
          omega
      | true =>
          have h := ih (n + 1) (o + 1) (3 * C + (2 : Int) ^ n)
            (3 * k + 90 * (2 : Int) ^ n) (by
              rw [Int.pow_succ, Int.pow_succ]
              omega)
          refine ⟨h.1, ?_⟩
          simp [run, List.length_cons]
          omega

/-- The invariant from the empty word: `k_DP` as in n-70e159a502. -/
theorem gate_invariant (w : List Bool) :
    let s := run w 0 0 0 0
    s.2.2.2 = (s.2.2.1 - (2 : Int) ^ s.1 * 89) + 89 * (3 : Int) ^ s.2.1 ∧
      s.1 = w.length := by
  have h := run_invariant w 0 0 0 0 (by decide)
  simpa using h

/-- `1 + 59049` to any power is `1` modulo `59049`, with witness. -/
theorem pow_one_add (m : Nat) :
    ∃ t : Int, (1 + 59049 : Int) ^ m = 1 + 59049 * t := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1 + 59049 * t, ?_⟩
      rw [Int.pow_succ, ht]
      simp [Int.mul_add, Int.add_mul]
      omega

/-- Cancelling a power of two modulo `3^10 = 59049`
(2 * 29525 = 59049 + 1). -/
theorem dvd_of_dvd_pow_two_mul {m : Nat} {X : Int}
    (h : (3 : Int) ^ 10 ∣ (2 : Int) ^ m * X) : (3 : Int) ^ 10 ∣ X := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨t, ht⟩ := pow_one_add m
  have h59049 : (3 : Int) ^ 10 = 59049 := by decide
  have hinv : (29525 : Int) ^ m * (2 : Int) ^ m = 1 + 59049 * t := by
    have e : (29525 : Int) ^ m * (2 : Int) ^ m
        = (29525 * 2 : Int) ^ m := by rw [mul_pow_int]
    rw [e]
    have : (29525 * 2 : Int) = 1 + 59049 := by decide
    rw [this, ht]
  refine ⟨(29525 : Int) ^ m * q - t * X, ?_⟩
  rw [h59049] at hq ⊢
  have key : (29525 : Int) ^ m * ((2 : Int) ^ m * X)
      = X + 59049 * (t * X) := by
    have e : (29525 : Int) ^ m * ((2 : Int) ^ m * X)
        = ((29525 : Int) ^ m * (2 : Int) ^ m) * X := by ac_rfl
    rw [e, hinv]
    simp [Int.add_mul, Int.mul_assoc]
  rw [hq] at key
  have e2 : (59049 : Int) * ((29525 : Int) ^ m * q)
      = (29525 : Int) ^ m * (59049 * q) := by ac_rfl
  simp only [Int.mul_sub]
  omega

/-- Compat congruence equivalence (n-70e159a502, (*)):
with `2^m * ta = 3^o' * a + C_b`, `3^o * Z0 = 2^n * 89 - C_g`,
`o <= 10` and `O = o + o' >= 11`,
`ta = Z0 (mod 3^(10-o))` iff
`3^o*C_b + 2^m*C_g = 2^(n+m)*89 (mod 3^10)`. -/
theorem compat_iff {m n o op : Nat} {a ta Z0 Cb Cg : Int}
    (hta : (2 : Int) ^ m * ta = (3 : Int) ^ op * a + Cb)
    (hZ : (3 : Int) ^ o * Z0 = (2 : Int) ^ n * 89 - Cg)
    (ho : o ≤ 10) (hO : 11 ≤ o + op) :
    (3 : Int) ^ (10 - o) ∣ ta - Z0 ↔
      (3 : Int) ^ 10 ∣ (3 : Int) ^ o * Cb + (2 : Int) ^ m * Cg
        - (2 : Int) ^ (n + m) * 89 := by
  -- Key identity: 2^m * 3^o * (ta - Z0) = 3^(o+op) * a + bracket.
  have h1 : (3 : Int) ^ o * ((2 : Int) ^ m * ta)
      = (3 : Int) ^ o * ((3 : Int) ^ op * a + Cb) := by rw [hta]
  have h2 : (2 : Int) ^ m * ((3 : Int) ^ o * Z0)
      = (2 : Int) ^ m * ((2 : Int) ^ n * 89 - Cg) := by rw [hZ]
  have key : (2 : Int) ^ m * ((3 : Int) ^ o * (ta - Z0))
      = (3 : Int) ^ (o + op) * a
        + ((3 : Int) ^ o * Cb + (2 : Int) ^ m * Cg
          - (2 : Int) ^ (n + m) * 89) := by
    rw [pow_add_int, pow_add_int]
    simp only [Int.mul_add, Int.mul_sub] at h1 h2 ⊢
    have ea : (3 : Int) ^ o * ((3 : Int) ^ op * a)
        = ((3 : Int) ^ o * (3 : Int) ^ op) * a := by ac_rfl
    have eb : (2 : Int) ^ m * ((2 : Int) ^ n * 89)
        = ((2 : Int) ^ n * (2 : Int) ^ m) * 89 := by ac_rfl
    have ec : (3 : Int) ^ o * ((2 : Int) ^ m * ta)
        = (2 : Int) ^ m * ((3 : Int) ^ o * ta) := by ac_rfl
    omega
  have hbig : (3 : Int) ^ 10 ∣ (3 : Int) ^ (o + op) * a := by
    obtain ⟨r, hr⟩ : ∃ r, o + op = 10 + r := ⟨o + op - 10, by omega⟩
    rw [hr, pow_add_int]
    exact ⟨(3 : Int) ^ r * a, by ac_rfl⟩
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h
    have hdvd : (3 : Int) ^ 10 ∣ (2 : Int) ^ m * ((3 : Int) ^ o * (ta - Z0)) := by
      refine ⟨(2 : Int) ^ m * q, ?_⟩
      have e : (3 : Int) ^ 10 = (3 : Int) ^ o * (3 : Int) ^ (10 - o) := by
        rw [← pow_add_int]
        congr 1
        omega
      rw [e, hq]
      ac_rfl
    rw [key] at hdvd
    obtain ⟨q1, hq1⟩ := hdvd
    obtain ⟨q2, hq2⟩ := hbig
    exact ⟨q1 - q2, by omega⟩
  · intro h
    have hdvd : (3 : Int) ^ 10 ∣ (2 : Int) ^ m * ((3 : Int) ^ o * (ta - Z0)) := by
      rw [key]
      obtain ⟨q1, hq1⟩ := h
      obtain ⟨q2, hq2⟩ := hbig
      exact ⟨q2 + q1, by omega⟩
    have hdvd' : (3 : Int) ^ 10 ∣ (3 : Int) ^ o * (ta - Z0) :=
      dvd_of_dvd_pow_two_mul hdvd
    have e : (3 : Int) ^ 10 = (3 : Int) ^ o * (3 : Int) ^ (10 - o) := by
      rw [← pow_add_int]
      congr 1
      omega
    rw [e] at hdvd'
    exact Int.dvd_of_mul_dvd_mul_left
      (pow_three_ne_zero o) hdvd'

/-- Cross-multiplied `k_DP` form (**): with the gate invariant
`k = (C_g - 2^n*89) + 89*3^o`, the bracket in (*) equals
`2^m*k + 3^o*C_b - 89*3^o*2^m` exactly, so the two congruences
mod `3^10` are equivalent. -/
theorem compat_kDP_iff {m n o : Nat} {Cb Cg k : Int}
    (hk : k = (Cg - (2 : Int) ^ n * 89) + 89 * (3 : Int) ^ o) :
    (3 : Int) ^ 10 ∣ (3 : Int) ^ o * Cb + (2 : Int) ^ m * Cg
        - (2 : Int) ^ (n + m) * 89 ↔
      (3 : Int) ^ 10 ∣ (2 : Int) ^ m * k + (3 : Int) ^ o * Cb
        - 89 * (3 : Int) ^ o * (2 : Int) ^ m := by
  have e : (3 : Int) ^ o * Cb + (2 : Int) ^ m * Cg
        - (2 : Int) ^ (n + m) * 89
      = (2 : Int) ^ m * k + (3 : Int) ^ o * Cb
        - 89 * (3 : Int) ^ o * (2 : Int) ^ m := by
    rw [hk, pow_add_int]
    simp only [Int.mul_add, Int.mul_sub]
    have eb : (2 : Int) ^ m * ((2 : Int) ^ n * 89)
        = ((2 : Int) ^ n * (2 : Int) ^ m) * 89 := by ac_rfl
    have ec : (2 : Int) ^ m * (89 * (3 : Int) ^ o)
        = 89 * (3 : Int) ^ o * (2 : Int) ^ m := by ac_rfl
    omega
  rw [e]

/-- Total density bound arithmetic, scaled by `10^6`.
Enumeration inputs (n-70e159a502) as explicit hypotheses:
small `m <= 16` sum `2950/129140163 <= 23/10^6`;
wordbound sum `m=17..249` inflated by 1.001 `<= 2636/10^6`;
tail `m=250..800` `<= 117900/10^6`; analytic tail `m>800`
`<= 2000/10^6`. Total `<= 122559/10^6 <= 0.13`, and the complement
within the exact H=6 class (density 2/3) is at least 0.53:
cross-multiplied, `2*100 - 13*3 = 161 >= 53*3 = 159`. -/
theorem total_bound_arithmetic :
    23 + 2636 + 117900 + 2000 ≤ 130000 ∧
      53 * 3 ≤ 2 * 100 - 13 * 3 := by
  constructor <;> decide

/-- Small-m exact sum bound: `2950/129140163 <= 23/10^6`,
cross-multiplied. -/
theorem small_sum_bound : 2950 * 1000000 ≤ 23 * 129140163 := by decide

/-- Packaging: from the four scaled enumeration bounds, the total
scaled density sum is at most `130000/10^6 = 0.13`. -/
theorem census_of_enumeration {small wordbound tail analytic : Nat}
    (hsmall : small ≤ 23) (hword : wordbound ≤ 2636)
    (htail : tail ≤ 117900) (hanalytic : analytic ≤ 2000) :
    small + wordbound + tail + analytic ≤ 130000 := by omega

end WordPairCompatDensity
