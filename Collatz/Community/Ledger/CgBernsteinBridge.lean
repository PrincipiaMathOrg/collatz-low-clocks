import Mathlib
import Collatz.Community.Ledger.CgEnumeration

/-!
# Bernstein bridge for the `c_g` concrete enumeration (lean-b lane;
`lean-5307cbdbf72e`, stage 1)

`CgEnumeration.lean` reduced `cg g <= cond` for a concrete key to the
degree-5 polynomial inequalities `F_t(p) >= 0` (`t = 2, 3`) and
`F_inf(p) >= 0`, where `p = log_3 2` is only known through the exact
rational interval `15601/24727 <= p <= 31867/50508` (width
`1/1248911316`).  The exact enumeration script
`audit/verify_lean_c_cg_enumeration.py` checks these inequalities for
the 2138 distinct count tuples via integer Bernstein coefficients on
that interval.  This file is the soundness bridge that makes those
integer checks usable in Lean:

* `bernCoeff` / `bernstein_identity` / `poly_nonneg_of_bernstein`:
  generic degree-5 Bernstein soundness.  With
  `a_j` the Taylor coefficients of `F(lo + w t)` and `bernCoeff a i`
  the `60`-scaled Bernstein coefficients, `60 * F(lo + w t)` is the
  Bernstein sum, hence nonnegative on `t in [0,1]` when every
  `bernCoeff a i >= 0`.
* `bernInt` / `poly_nonneg_of_bernInt`: the integer form matching the
  script exactly.  For integer coefficients `F k`, `L`, `D` with
  `L <= D * p <= L + 1` (script values `L = 787975308`,
  `D = 1248911316`), nonnegativity of the six integers
  `bernInt F L D i` (a `decide`-able check for concrete `F`) implies
  `sum_k F k * p^k >= 0`.  No floating point, no weakened constant.
* `massCoeffInt` / `momentCoeffInt` / `endpointCoeffInt` /
  `infCoeffInt`: the integer coefficients of `F_t` and `F_inf` built
  from concrete `tot`/`good` counts and the unchanged numerator
  `cgnum` (`cg g = cgnum / 10^6`), with `mass_eq_sum` /
  `moment_eq_sum` / `endpoint_eq_poly` / `inf_eq_poly` identifying
  them with the landed `CgEnumeration.mass` / `moment`.
* `cg_le_cond_of_bernInt_compact` / `cg_le_cond_of_bernInt_ray`:
  the consumer form via landed `CgEnumeration.cg_le_cond_of_counts`.

Stage 1 only: the concrete distinct-tuple shards and key completeness
remain open on `lean-5307cbdbf72e`; nothing here asserts them.

Connection: `c_g` is the proved-form half of kernel persistence
`cond_g >= c_g (1 - tau_g)` feeding uniform `F'`/`Lambda > 0` and
iterable `rho < 1` toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, neither open
step is proved and Collatz is not proved.
-/

namespace CgBernsteinBridge

open CgEnumeration CgMobius CgCertificateBridge

/-- `60`-scaled degree-5 Bernstein coefficients of `sum_j a j * t^j`:
`bernCoeff a i = sum_{j<=i} C(i,j) * (60 / C(5,j)) * a j`. -/
def bernCoeff (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 60 * a 0
  else if i = 1 then 60 * a 0 + 12 * a 1
  else if i = 2 then 60 * a 0 + 24 * a 1 + 6 * a 2
  else if i = 3 then 60 * a 0 + 36 * a 1 + 18 * a 2 + 6 * a 3
  else if i = 4 then 60 * a 0 + 48 * a 1 + 36 * a 2 + 24 * a 3 + 12 * a 4
  else if i = 5 then 60 * (a 0 + a 1 + a 2 + a 3 + a 4 + a 5)
  else 0

/-- Taylor coefficients of `F(lo + w t)` where `F(x) = sum_k f k * x^k`. -/
def aCoeff (f : ℕ → ℝ) (lo w : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 6, f k * (Nat.choose k j : ℝ) * lo ^ (k - j) * w ^ j

theorem bernstein_identity (a : ℕ → ℝ) (t : ℝ) :
    60 * ∑ j ∈ Finset.range 6, a j * t ^ j
      = ∑ i ∈ Finset.range 6,
          (Nat.choose 5 i : ℝ) * bernCoeff a i * t ^ i * (1 - t) ^ (5 - i) := by
  norm_num [Finset.sum_range_succ, bernCoeff, show Nat.choose 0 0 = 1 from by decide, show Nat.choose 0 1 = 0 from by decide, show Nat.choose 0 2 = 0 from by decide, show Nat.choose 0 3 = 0 from by decide, show Nat.choose 0 4 = 0 from by decide, show Nat.choose 0 5 = 0 from by decide, show Nat.choose 0 6 = 0 from by decide, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide, show Nat.choose 1 2 = 0 from by decide, show Nat.choose 1 3 = 0 from by decide, show Nat.choose 1 4 = 0 from by decide, show Nat.choose 1 5 = 0 from by decide, show Nat.choose 1 6 = 0 from by decide, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide, show Nat.choose 2 3 = 0 from by decide, show Nat.choose 2 4 = 0 from by decide, show Nat.choose 2 5 = 0 from by decide, show Nat.choose 2 6 = 0 from by decide, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide, show Nat.choose 3 4 = 0 from by decide, show Nat.choose 3 5 = 0 from by decide, show Nat.choose 3 6 = 0 from by decide, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide, show Nat.choose 4 5 = 0 from by decide, show Nat.choose 4 6 = 0 from by decide, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide, show Nat.choose 5 6 = 0 from by decide]
  push_cast
  ring

theorem poly_eq_aCoeff (f : ℕ → ℝ) (lo w t : ℝ) :
    ∑ k ∈ Finset.range 6, f k * (lo + w * t) ^ k
      = ∑ j ∈ Finset.range 6, aCoeff f lo w j * t ^ j := by
  norm_num [Finset.sum_range_succ, aCoeff, show Nat.choose 0 0 = 1 from by decide, show Nat.choose 0 1 = 0 from by decide, show Nat.choose 0 2 = 0 from by decide, show Nat.choose 0 3 = 0 from by decide, show Nat.choose 0 4 = 0 from by decide, show Nat.choose 0 5 = 0 from by decide, show Nat.choose 0 6 = 0 from by decide, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide, show Nat.choose 1 2 = 0 from by decide, show Nat.choose 1 3 = 0 from by decide, show Nat.choose 1 4 = 0 from by decide, show Nat.choose 1 5 = 0 from by decide, show Nat.choose 1 6 = 0 from by decide, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide, show Nat.choose 2 3 = 0 from by decide, show Nat.choose 2 4 = 0 from by decide, show Nat.choose 2 5 = 0 from by decide, show Nat.choose 2 6 = 0 from by decide, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide, show Nat.choose 3 4 = 0 from by decide, show Nat.choose 3 5 = 0 from by decide, show Nat.choose 3 6 = 0 from by decide, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide, show Nat.choose 4 5 = 0 from by decide, show Nat.choose 4 6 = 0 from by decide, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide, show Nat.choose 5 6 = 0 from by decide]
  push_cast
  ring

/-- Generic degree-5 Bernstein soundness on `t in [0,1]`. -/
theorem poly_nonneg_of_bernstein {f : ℕ → ℝ} {lo w t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernCoeff (aCoeff f lo w) i) :
    0 ≤ ∑ k ∈ Finset.range 6, f k * (lo + w * t) ^ k := by
  rw [poly_eq_aCoeff]
  have hid := bernstein_identity (aCoeff f lo w) t
  have hsum : 0 ≤ ∑ i ∈ Finset.range 6,
      (Nat.choose 5 i : ℝ) * bernCoeff (aCoeff f lo w) i * t ^ i
        * (1 - t) ^ (5 - i) := by
    apply Finset.sum_nonneg
    intro i hi
    simp only [Finset.mem_range] at hi
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i (by omega)))
        (pow_nonneg ht0 i))
      (pow_nonneg (by linarith) _)
  linarith

/-- Integer `60`-scaled Bernstein coefficients. -/
def bernCoeffInt (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 60 * a 0
  else if i = 1 then 60 * a 0 + 12 * a 1
  else if i = 2 then 60 * a 0 + 24 * a 1 + 6 * a 2
  else if i = 3 then 60 * a 0 + 36 * a 1 + 18 * a 2 + 6 * a 3
  else if i = 4 then 60 * a 0 + 48 * a 1 + 36 * a 2 + 24 * a 3 + 12 * a 4
  else if i = 5 then 60 * (a 0 + a 1 + a 2 + a 3 + a 4 + a 5)
  else 0

/-- Integer Taylor coefficients matching the enumeration script:
`a_j = sum_k F k * D^(5-k) * C(k,j) * L^(k-j)`, so that
`sum_j a_j t^j = D^5 * sum_k F k * ((L+t)/D)^k`. -/
def aCoeffInt (F : ℕ → ℤ) (L D : ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 6, F k * D ^ (5 - k) * (Nat.choose k j : ℤ) * L ^ (k - j)

/-- The six integers the script checks, per concrete coefficient list. -/
def bernInt (F : ℕ → ℤ) (L D : ℤ) (i : ℕ) : ℤ :=
  bernCoeffInt (aCoeffInt F L D) i

theorem bernInt_cast (F : ℕ → ℤ) (L D : ℤ) (i : ℕ) (hi : i ≤ 5) :
    (bernInt F L D i : ℝ)
      = bernCoeff (aCoeff (fun k => (F k : ℝ) * (D : ℝ) ^ (5 - k)) (L : ℝ) 1) i := by
  interval_cases i <;>
    simp only [bernInt, bernCoeffInt, bernCoeff, aCoeffInt, aCoeff,
      Finset.sum_range_succ] <;>
    push_cast <;> ring

/-- Integer Bernstein soundness: six integer inequalities (decide-able
for concrete `F`) give the real polynomial inequality on
`L / D <= p <= (L + 1) / D`. -/
theorem poly_nonneg_of_bernInt {F : ℕ → ℤ} {L D : ℤ} {p : ℝ}
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernInt F L D i) :
    0 ≤ ∑ k ∈ Finset.range 6, (F k : ℝ) * p ^ k := by
  set t : ℝ := D * p - L with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  have hLp : (L : ℝ) + 1 * t = D * p := by rw [ht]; ring
  have h := poly_nonneg_of_bernstein
    (f := fun k => (F k : ℝ) * (D : ℝ) ^ (5 - k)) (lo := (L : ℝ)) (w := 1)
    (t := t) ht0 ht1
    (by
      intro i hi
      rw [← bernInt_cast F L D i hi]
      exact_mod_cast hB i hi)
  have heq : (D : ℝ) ^ 5 * ∑ k ∈ Finset.range 6, (F k : ℝ) * p ^ k
      = ∑ k ∈ Finset.range 6,
          (F k : ℝ) * (D : ℝ) ^ (5 - k) * ((L : ℝ) + 1 * t) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hk0 : 0 ≤ k := Nat.zero_le k
    interval_cases k <;> simp only [hLp] <;> ring
  rw [← heq] at h
  exact (mul_nonneg_iff_of_pos_left (pow_pos hD 5)).mp h

/-- Integer coefficient of `p^i` in the Bernstein basis monomial
`p^k (1-p)^(4-k)`. -/
def basisCoeffInt (k i : ℕ) : ℤ :=
  if k ≤ i ∧ i ≤ 4 then (-1 : ℤ) ^ (i - k) * (Nat.choose (4 - k) (i - k) : ℤ)
  else 0

/-- Integer coefficients of `CgEnumeration.mass cnt p`. -/
def massCoeffInt (cnt : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
    (cnt k oa : ℤ) * basisCoeffInt k i

/-- Integer coefficients of `CgEnumeration.moment cnt p` (degree 5). -/
def momentCoeffInt (cnt : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
    (cnt k oa : ℤ)
      * ((oa : ℤ) * basisCoeffInt k i
        - 4 * (if i = 0 then 0 else basisCoeffInt k (i - 1)))

theorem mass_eq_sum (cnt : ℕ → ℕ → ℕ) (p : ℝ) :
    mass cnt p = ∑ i ∈ Finset.range 6, (massCoeffInt cnt i : ℝ) * p ^ i := by
  norm_num [mass, basis, massCoeffInt, basisCoeffInt, Finset.sum_range_succ, show Nat.choose 0 0 = 1 from by decide, show Nat.choose 0 1 = 0 from by decide, show Nat.choose 0 2 = 0 from by decide, show Nat.choose 0 3 = 0 from by decide, show Nat.choose 0 4 = 0 from by decide, show Nat.choose 0 5 = 0 from by decide, show Nat.choose 0 6 = 0 from by decide, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide, show Nat.choose 1 2 = 0 from by decide, show Nat.choose 1 3 = 0 from by decide, show Nat.choose 1 4 = 0 from by decide, show Nat.choose 1 5 = 0 from by decide, show Nat.choose 1 6 = 0 from by decide, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide, show Nat.choose 2 3 = 0 from by decide, show Nat.choose 2 4 = 0 from by decide, show Nat.choose 2 5 = 0 from by decide, show Nat.choose 2 6 = 0 from by decide, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide, show Nat.choose 3 4 = 0 from by decide, show Nat.choose 3 5 = 0 from by decide, show Nat.choose 3 6 = 0 from by decide, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide, show Nat.choose 4 5 = 0 from by decide, show Nat.choose 4 6 = 0 from by decide, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide, show Nat.choose 5 6 = 0 from by decide]
  push_cast
  ring

theorem moment_eq_sum (cnt : ℕ → ℕ → ℕ) (p : ℝ) :
    moment cnt p = ∑ i ∈ Finset.range 6, (momentCoeffInt cnt i : ℝ) * p ^ i := by
  norm_num [moment, basis, momentCoeffInt, basisCoeffInt, Finset.sum_range_succ, show Nat.choose 0 0 = 1 from by decide, show Nat.choose 0 1 = 0 from by decide, show Nat.choose 0 2 = 0 from by decide, show Nat.choose 0 3 = 0 from by decide, show Nat.choose 0 4 = 0 from by decide, show Nat.choose 0 5 = 0 from by decide, show Nat.choose 0 6 = 0 from by decide, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide, show Nat.choose 1 2 = 0 from by decide, show Nat.choose 1 3 = 0 from by decide, show Nat.choose 1 4 = 0 from by decide, show Nat.choose 1 5 = 0 from by decide, show Nat.choose 1 6 = 0 from by decide, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide, show Nat.choose 2 3 = 0 from by decide, show Nat.choose 2 4 = 0 from by decide, show Nat.choose 2 5 = 0 from by decide, show Nat.choose 2 6 = 0 from by decide, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide, show Nat.choose 3 4 = 0 from by decide, show Nat.choose 3 5 = 0 from by decide, show Nat.choose 3 6 = 0 from by decide, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide, show Nat.choose 4 5 = 0 from by decide, show Nat.choose 4 6 = 0 from by decide, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide, show Nat.choose 5 6 = 0 from by decide]
  push_cast
  ring

/-- Integer coefficients of `10^6 * F_t(p)`, `t = 2` or `3`, with the
unchanged `cg` numerator `cgnum`. -/
def endpointCoeffInt (cgnum : ℤ) (good tot : ℕ → ℕ → ℕ) (t : ℤ) (i : ℕ) : ℤ :=
  1000000 * (t * massCoeffInt good i
      + (if i = 0 then 0 else massCoeffInt good (i - 1))
      + momentCoeffInt good i)
    - cgnum * (t * massCoeffInt tot i
      + (if i = 0 then 0 else massCoeffInt tot (i - 1))
      + momentCoeffInt tot i)

/-- Integer coefficients of `10^6 * F_inf(p)`. -/
def infCoeffInt (cgnum : ℤ) (good tot : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  1000000 * massCoeffInt good i - cgnum * massCoeffInt tot i

/-- Degree-4 mass has no `p^5` coefficient (kills the `p^6` term in
`endpoint_eq_poly`). -/
theorem massCoeffInt_five (cnt : ℕ → ℕ → ℕ) : massCoeffInt cnt 5 = 0 := by
  norm_num [massCoeffInt, basisCoeffInt, Finset.sum_range_succ]

theorem endpoint_eq_poly (cgnum : ℤ) (good tot : ℕ → ℕ → ℕ) (t : ℤ) (p : ℝ) :
    mass good p * ((t : ℝ) + p) + moment good p
        - (cgnum : ℝ) / 1000000
          * (mass tot p * ((t : ℝ) + p) + moment tot p)
      = (1 / 1000000)
          * ∑ i ∈ Finset.range 6, (endpointCoeffInt cgnum good tot t i : ℝ) * p ^ i := by
  rw [mass_eq_sum, mass_eq_sum, moment_eq_sum, moment_eq_sum]
  simp only [Finset.sum_range_succ, endpointCoeffInt]
  norm_num [massCoeffInt_five]
  push_cast
  ring

theorem inf_eq_poly (cgnum : ℤ) (good tot : ℕ → ℕ → ℕ) (p : ℝ) :
    mass good p - (cgnum : ℝ) / 1000000 * mass tot p
      = (1 / 1000000)
          * ∑ i ∈ Finset.range 6, (infCoeffInt cgnum good tot i : ℝ) * p ^ i := by
  rw [mass_eq_sum, mass_eq_sum]
  norm_num [infCoeffInt, Finset.sum_range_succ]
  push_cast
  ring

theorem endpoint_nonneg_of_bernInt {cgnum : ℤ} {good tot : ℕ → ℕ → ℕ}
    {t L D : ℤ} {p : ℝ}
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernInt (endpointCoeffInt cgnum good tot t) L D i) :
    0 ≤ mass good p * ((t : ℝ) + p) + moment good p
      - (cgnum : ℝ) / 1000000
        * (mass tot p * ((t : ℝ) + p) + moment tot p) := by
  rw [endpoint_eq_poly]
  have h := poly_nonneg_of_bernInt hD hlo hhi hB
  positivity

theorem inf_nonneg_of_bernInt {cgnum : ℤ} {good tot : ℕ → ℕ → ℕ}
    {L D : ℤ} {p : ℝ}
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernInt (infCoeffInt cgnum good tot) L D i) :
    0 ≤ mass good p - (cgnum : ℝ) / 1000000 * mass tot p := by
  rw [inf_eq_poly]
  have h := poly_nonneg_of_bernInt hD hlo hhi hB
  positivity

/-- Compact regime consumer: integer Bernstein checks at `t = 2, 3`
for concrete counts give `cg g <= cond` at every `m in [2+p, 3+p]`,
via landed `cg_le_cond_of_counts`.  `cg` is not weakened:
`hcg : cg g = cgnum / 10^6` is the exact landed constant. -/
theorem cg_le_cond_of_bernInt_compact {g : ℤ} {cgnum : ℤ}
    (hcg : cg g = (cgnum : ℝ) / 1000000)
    {good tot : ℕ → ℕ → ℕ} {p m : ℝ} {L D : ℤ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < tot k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hB2 : ∀ i ≤ 5, 0 ≤ bernInt (endpointCoeffInt cgnum good tot 2) L D i)
    (hB3 : ∀ i ≤ 5, 0 ≤ bernInt (endpointCoeffInt cgnum good tot 3) L D i) :
    cg g ≤ CgMobius.cond (mass good p) (moment good p) (mass tot p)
      (moment tot p) m := by
  have hF2 := endpoint_nonneg_of_bernInt (t := 2) hD hlo hhi hB2
  have hF3 := endpoint_nonneg_of_bernInt (t := 3) hD hlo hhi hB3
  norm_num at hF2 hF3
  apply cg_le_cond_of_counts hp0 hp1 hp23 hcnt
  left
  refine ⟨hm1, hm2, by rw [hcg]; linarith, by rw [hcg]; linarith⟩

/-- Ray regime consumer: integer Bernstein checks at `t = 3` and the
limit give `cg g <= cond` at every `m >= 3 + p`. -/
theorem cg_le_cond_of_bernInt_ray {g : ℤ} {cgnum : ℤ}
    (hcg : cg g = (cgnum : ℝ) / 1000000)
    {good tot : ℕ → ℕ → ℕ} {p m : ℝ} {L D : ℤ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < tot k oa)
    (hm1 : 3 + p ≤ m)
    (hB3 : ∀ i ≤ 5, 0 ≤ bernInt (endpointCoeffInt cgnum good tot 3) L D i)
    (hBinf : ∀ i ≤ 5, 0 ≤ bernInt (infCoeffInt cgnum good tot) L D i) :
    cg g ≤ CgMobius.cond (mass good p) (moment good p) (mass tot p)
      (moment tot p) m := by
  have hF3 := endpoint_nonneg_of_bernInt (t := 3) hD hlo hhi hB3
  have hFinf := inf_nonneg_of_bernInt hD hlo hhi hBinf
  norm_num at hF3
  apply cg_le_cond_of_counts hp0 hp1 hp23 hcnt
  right
  refine ⟨hm1, by rw [hcg]; linarith, by rw [hcg]; linarith⟩

end CgBernsteinBridge
