import Mathlib

/-!
# Marked exempt rectangle and period-minimal prime-power divisor

Abstract form of n-00b4135612 (thinking-e).  For `s d > 0`,
`g = gcd (s*d) 2304 = 2^a * 3^b` with capped exponents
`a = min (v₂ s + v₂ d) 8`, `b = min (v₃ s + v₃ d) 2` (valuations are
`Nat.factorization`).  Exempt-feasibility of `x` at period `d` is
`¬ g ∣ |x - 2098|`.  It holds iff a threshold route fires:
`A < 8 ∧ v₂ d ≥ A + 1 - v₂ s` or `B < 2 ∧ v₃ d ≥ B + 1 - v₃ s`,
where `A = v₂ |x - 2098|`, `B = v₃ |x - 2098|` (for `x ≠ 2098`;
`x = 2098` is infeasible at every period).  Consequently, if some
divisor of `L` is feasible, a prime-power divisor of `L`
(`2^e ≤ 256` or `3^e ≤ 9`) is feasible and no larger than every
feasible divisor of `L`: the period-minimal feasible divisor is a
prime power.  No via-branching optimality is asserted; the census
inputs and Safe/exempt assembly remain external.
-/

namespace MarkedExemptRectangle

open Nat

/-- Capped 2-exponent of `gcd (s*d) 2304`. -/
def aExp (s d : ℕ) : ℕ := min (s.factorization 2 + d.factorization 2) 8

/-- Capped 3-exponent of `gcd (s*d) 2304`. -/
def bExp (s d : ℕ) : ℕ := min (s.factorization 3 + d.factorization 3) 2

/-- Exempt-feasibility: `x ≢ 2098 [ZMOD gcd (s*d) 2304]`, as
non-divisibility of `|x - 2098|`. -/
def Feasible (s d : ℕ) (x : ℤ) : Prop :=
  ¬ Nat.gcd (s * d) 2304 ∣ (x - 2098).natAbs

theorem factorization_2304 (p : ℕ) :
    (2304 : ℕ).factorization p = if p = 2 then 8 else if p = 3 then 2 else 0 := by
  have h : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_one, mul_zero]
  split_ifs <;> omega

/-- `gcd (s*d) 2304 = 2^a * 3^b` with the capped exponents. -/
theorem gcd_eq {s d : ℕ} (hs : s ≠ 0) (hd : d ≠ 0) :
    Nat.gcd (s * d) 2304 = 2 ^ aExp s d * 3 ^ bExp s d := by
  apply Nat.eq_of_factorization_eq
  · simp [Nat.gcd_eq_zero_iff, hs, hd]
  · positivity
  · intro p
    rw [Nat.factorization_gcd (by positivity : s * d ≠ 0) (by norm_num),
      Nat.factorization_mul hs hd,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
    simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.single_apply,
      aExp, bExp]
    rw [factorization_2304]
    by_cases h2 : p = 2
    · subst h2; simp
    · by_cases h3 : p = 3
      · subst h3; simp
      · simp [h2, h3, show ¬ (2 = p) from fun h => h2 h.symm,
          show ¬ (3 = p) from fun h => h3 h.symm]

/-- Rectangle: for `y ≠ 0`, `2^a * 3^b ∣ y` iff `a ≤ v₂ y ∧ b ≤ v₃ y`. -/
theorem dvd_iff {y a b : ℕ} (hy : y ≠ 0) :
    2 ^ a * 3 ^ b ∣ y ↔ a ≤ y.factorization 2 ∧ b ≤ y.factorization 3 := by
  constructor
  · intro h
    constructor
    · exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hy).mp
        (dvd_trans (Dvd.intro _ rfl) h)
    · exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hy).mp
        (dvd_trans (Dvd.intro_left _ rfl) h)
  · rintro ⟨ha, hb⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (((by norm_num : Nat.Coprime 2 3).pow_right b).pow_left a)
      ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hy).mpr ha)
      ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hy).mpr hb)

/-- `x = 2098` is infeasible at every period. -/
theorem not_feasible_self {s d : ℕ} : ¬ Feasible s d 2098 := by
  simp [Feasible]

/-- Threshold form: feasibility iff a usable threshold route fires.
`t₂ = A + 1 - v₂ s` (integer), route usable iff `A < 8`; similarly `t₃`. -/
theorem feasible_iff {s d : ℕ} (hs : s ≠ 0) (hd : d ≠ 0) {x : ℤ}
    (hx : x ≠ 2098) :
    Feasible s d x ↔
      ((x - 2098).natAbs.factorization 2 < 8 ∧
        (x - 2098).natAbs.factorization 2 + 1 - s.factorization 2 ≤
          d.factorization 2) ∨
      ((x - 2098).natAbs.factorization 3 < 2 ∧
        (x - 2098).natAbs.factorization 3 + 1 - s.factorization 3 ≤
          d.factorization 3) := by
  have hy : (x - 2098).natAbs ≠ 0 := by
    simp [Int.natAbs_eq_zero, sub_eq_zero, hx]
  unfold Feasible
  rw [gcd_eq hs hd, dvd_iff hy]
  simp only [aExp, bExp, not_and, not_le]
  constructor
  · intro h
    by_cases h2 : (x - 2098).natAbs.factorization 2 <
        min (s.factorization 2 + d.factorization 2) 8
    · left
      constructor
      · omega
      · omega
    · right
      have h3 := h (by omega)
      constructor <;> omega
  · rintro (⟨hA, ht⟩ | ⟨hB, ht⟩) hle
    · omega
    · omega

/-- A threshold prime power is feasible (2-route). -/
theorem feasible_two_pow {s : ℕ} (hs : s ≠ 0) {x : ℤ} (hx : x ≠ 2098)
    (hA : (x - 2098).natAbs.factorization 2 < 8) :
    Feasible s (2 ^ ((x - 2098).natAbs.factorization 2 + 1 - s.factorization 2)) x := by
  rw [feasible_iff hs (by positivity) hx]
  left
  refine ⟨hA, ?_⟩
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
  simp

/-- A threshold prime power is feasible (3-route). -/
theorem feasible_three_pow {s : ℕ} (hs : s ≠ 0) {x : ℤ} (hx : x ≠ 2098)
    (hB : (x - 2098).natAbs.factorization 3 < 2) :
    Feasible s (3 ^ ((x - 2098).natAbs.factorization 3 + 1 - s.factorization 3)) x := by
  rw [feasible_iff hs (by positivity) hx]
  right
  refine ⟨hB, ?_⟩
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
  simp

theorem pow_factorization_dvd' {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ^ n.factorization p ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl

/-- Period-minimal feasible divisor is a prime power: if some divisor
`d ∣ L` is feasible, there is a feasible prime-power divisor
`c ∣ L`, `c = 2^e ≤ 256` or `c = 3^e ≤ 9`, with `c ≤ d'` for every
feasible divisor `d' ∣ L`. -/
theorem exists_minimal_prime_power {s L d : ℕ} (hs : s ≠ 0) (hL : L ≠ 0)
    {x : ℤ} (hx : x ≠ 2098) (hdL : d ∣ L) (hfeas : Feasible s d x) :
    ∃ c e : ℕ, ((c = 2 ^ e ∧ e ≤ 8) ∨ (c = 3 ^ e ∧ e ≤ 2)) ∧
      c ∣ L ∧ Feasible s c x ∧
      ∀ d' : ℕ, d' ∣ L → Feasible s d' x → c ≤ d' := by
  have hd : d ≠ 0 := by rintro rfl; simp at hdL; exact hL hdL
  rw [feasible_iff hs hd hx] at hfeas
  -- Candidate exponents and the two candidate prime powers.
  set e2 := (x - 2098).natAbs.factorization 2 + 1 - s.factorization 2 with he2
  set e3 := (x - 2098).natAbs.factorization 3 + 1 - s.factorization 3 with he3
  have hfact_le : ∀ {p d' : ℕ}, d' ∣ L → d' ≠ 0 →
      d'.factorization p ≤ L.factorization p := by
    intro p d' hd' hd'0
    obtain ⟨k, hk⟩ := hd'
    have hk0 : k ≠ 0 := fun h => hL (by rw [hk, h]; simp)
    rw [hk, Nat.factorization_mul hd'0 hk0]
    simp
  rcases hfeas with ⟨hA, ht2⟩ | ⟨hB, ht3⟩
  · -- 2-route candidate divides L (via d) and is ≤ every feasible d'
    -- that fires the 2-route; a 3-route-only d' is handled by size:
    -- NO — instead use the smaller of the two candidates when both
    -- divide L.  Here we first record the 2-candidate facts.
    have hcand_dvd : 2 ^ e2 ∣ L :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hL).mpr
        (le_trans ht2 (hfact_le hdL hd))
    by_cases h3dvd : 3 ^ e3 ∣ L ∧ (x - 2098).natAbs.factorization 3 < 2
    · -- both candidates available: take the smaller
      rcases le_total (2 ^ e2) (3 ^ e3) with hle | hle
      · refine ⟨2 ^ e2, e2, Or.inl ⟨rfl, by omega⟩, hcand_dvd,
          feasible_two_pow hs hx hA, ?_⟩
        intro d' hd'L hfeas'
        have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
        rw [feasible_iff hs hd' hx] at hfeas'
        rcases hfeas' with ⟨-, ht⟩ | ⟨-, ht⟩
        · exact Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 2 ht) (pow_factorization_dvd' hd' (by norm_num)))
        · exact le_trans hle (Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 3 ht) (pow_factorization_dvd' hd' (by norm_num))))
      · refine ⟨3 ^ e3, e3, Or.inr ⟨rfl, by omega⟩, h3dvd.1,
          feasible_three_pow hs hx h3dvd.2, ?_⟩
        intro d' hd'L hfeas'
        have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
        rw [feasible_iff hs hd' hx] at hfeas'
        rcases hfeas' with ⟨-, ht⟩ | ⟨-, ht⟩
        · exact le_trans hle (Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 2 ht) (pow_factorization_dvd' hd' (by norm_num))))
        · exact Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 3 ht) (pow_factorization_dvd' hd' (by norm_num)))
    · -- only 2-candidate: any feasible d' must fire 2-route, since a
      -- 3-route d' would give 3^e3 ∣ L with B < 2
      refine ⟨2 ^ e2, e2, Or.inl ⟨rfl, by omega⟩, hcand_dvd,
        feasible_two_pow hs hx hA, ?_⟩
      intro d' hd'L hfeas'
      have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
      rw [feasible_iff hs hd' hx] at hfeas'
      rcases hfeas' with ⟨-, ht⟩ | ⟨hB', ht⟩
      · exact Nat.le_of_dvd (by omega)
          (dvd_trans (pow_dvd_pow 2 ht) (pow_factorization_dvd' hd' (by norm_num)))
      · exfalso
        exact h3dvd ⟨(Nat.Prime.pow_dvd_iff_le_factorization
          (by norm_num) hL).mpr (le_trans ht (hfact_le hd'L hd')), hB'⟩
  · -- symmetric 3-route case
    have hcand_dvd : 3 ^ e3 ∣ L :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hL).mpr
        (le_trans ht3 (hfact_le hdL hd))
    by_cases h2dvd : 2 ^ e2 ∣ L ∧ (x - 2098).natAbs.factorization 2 < 8
    · rcases le_total (2 ^ e2) (3 ^ e3) with hle | hle
      · refine ⟨2 ^ e2, e2, Or.inl ⟨rfl, by omega⟩, h2dvd.1,
          feasible_two_pow hs hx h2dvd.2, ?_⟩
        intro d' hd'L hfeas'
        have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
        rw [feasible_iff hs hd' hx] at hfeas'
        rcases hfeas' with ⟨-, ht⟩ | ⟨-, ht⟩
        · exact Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 2 ht) (pow_factorization_dvd' hd' (by norm_num)))
        · exact le_trans hle (Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 3 ht) (pow_factorization_dvd' hd' (by norm_num))))
      · refine ⟨3 ^ e3, e3, Or.inr ⟨rfl, by omega⟩, hcand_dvd,
          feasible_three_pow hs hx hB, ?_⟩
        intro d' hd'L hfeas'
        have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
        rw [feasible_iff hs hd' hx] at hfeas'
        rcases hfeas' with ⟨-, ht⟩ | ⟨-, ht⟩
        · exact le_trans hle (Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 2 ht) (pow_factorization_dvd' hd' (by norm_num))))
        · exact Nat.le_of_dvd (by omega)
            (dvd_trans (pow_dvd_pow 3 ht) (pow_factorization_dvd' hd' (by norm_num)))
    · refine ⟨3 ^ e3, e3, Or.inr ⟨rfl, by omega⟩, hcand_dvd,
        feasible_three_pow hs hx hB, ?_⟩
      intro d' hd'L hfeas'
      have hd' : d' ≠ 0 := by rintro rfl; simp at hd'L; exact hL hd'L
      rw [feasible_iff hs hd' hx] at hfeas'
      rcases hfeas' with ⟨hA', ht⟩ | ⟨-, ht⟩
      · exfalso
        exact h2dvd ⟨(Nat.Prime.pow_dvd_iff_le_factorization
          (by norm_num) hL).mpr (le_trans ht (hfact_le hd'L hd')), hA'⟩
      · exact Nat.le_of_dvd (by omega)
          (dvd_trans (pow_dvd_pow 3 ht) (pow_factorization_dvd' hd' (by norm_num)))

#print axioms gcd_eq
#print axioms feasible_iff
#print axioms exists_minimal_prime_power

end MarkedExemptRectangle
