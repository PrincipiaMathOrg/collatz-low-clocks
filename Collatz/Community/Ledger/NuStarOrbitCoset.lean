import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Coprime.Lemmas

/-
Nu-star orbit coset and exact period `2^(j-s)` for `j > s`
(lean-30482650a8b3).

Verification/formalization of tcejvan19's j>15 lift-orbit identities
(n-afac4e3a0a, n-5c31ee5686), building on the landed
`LiftOrbitTstarCoset` arithmetic core (n-46b6500f56); not a new mechanism,
and no callback is discharged.

Plain statement.  Put `N = 2^15`, `A = 1 + N*c` with `c` odd (in the
application `c = (3^8192 - 1)/2^15`, proved odd below), `nu0 = 2^s*u`
with `u` odd and `s ≤ 14 < j`, and `Y0 = N*t0 + nu0`.  Let `ainv` be the
explicit geometric inverse of `A` modulo `2^(j+15)`, so
`nu_m = nu0 * ainv^m` is the representative of `nu*_0 * A^(-m)`, and define
the step and orbit by
`d_m = -c * Y0 * ainv^(m+1)`,  `orbit_m = t0 + ∑_{i<m} d_i`.
Then, modulo `2^j`:

* `A * d_m ≡ -(c*nu0 + N*c*orbit_m) [ZMOD 2^(j+15)]`, the stated step
  formula `d_m = -(c*nu0 + N*c*t_m)/(1 + N*c)`;
* every step is `2^s` times an odd number;
* `orbit_(m+P) ≡ orbit_m` iff `2^(j-s) ∣ P` — exact minimal period
  `2^(j-s)`;
* the orbit traverses the full coset `t0 + 2^s * ℤ` modulo `2^j`;
* over `m < 2^j` every coset value occurs exactly `2^s` times
  (equal frequency);
* the step is constant modulo `2^j` iff `j ≤ s + 15`.

Explicit remaining links: identification of `t0, nu0, c` with the actual
channel/lift data at original price (representatives vs `ZMod`, the
`ktilde` tie, analytic channel objects), any bound on `A_j`/`SEL`, and
composition toward `StepOnS` / `Remaining` / `noDivergentOrbit` /
`noNontrivialCycle`.  Neither callback is discharged.
-/

namespace NuStarOrbit

/-- `A = 1 + 2^15 * c`. -/
def A (c : ℤ) : ℤ := 1 + 2 ^ 15 * c

/-- Explicit geometric inverse of `A c` modulo `2^(j+15)`. -/
def ainv (j : ℕ) (c : ℤ) : ℤ := ∑ i ∈ Finset.range (j + 1), (-(2 ^ 15 * c)) ^ i

/-- `Y0 = 2^15 * t0 + 2^s * u`. -/
def Y0 (s : ℕ) (t0 u : ℤ) : ℤ := 2 ^ 15 * t0 + 2 ^ s * u

/-- The step `d_m = -c * Y0 * ainv^(m+1)`. -/
def step (j s : ℕ) (c t0 u : ℤ) (m : ℕ) : ℤ :=
  -c * Y0 s t0 u * (ainv j c) ^ (m + 1)

/-- The orbit `orbit_m = t0 + ∑_{i<m} d_i`. -/
def orbit (j s : ℕ) (c t0 u : ℤ) (m : ℕ) : ℤ :=
  t0 + ∑ i ∈ Finset.range m, step j s c t0 u i

/-- Scaled orbit: `orbit_m = t0 + 2^s * scaled_m` for `s ≤ 15`. -/
def scaled (j s : ℕ) (c t0 u : ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (-c * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (i + 1))

/-- `nu_m = nu0 * ainv^m`, representative of `nu*_0 * A^(-m)`. -/
def nu (j s : ℕ) (c u : ℤ) (m : ℕ) : ℤ := 2 ^ s * u * (ainv j c) ^ m

/-- The concrete constant `c = (3^8192 - 1)/2^15` is odd. -/
theorem concrete_c_odd : Odd ((3 ^ 8192 - 1) / 2 ^ 15 : ℤ) := by
  have h : (3 : ℕ) ^ 8192 % 2 ^ 16 = 2 ^ 15 + 1 := by decide +kernel
  have h2 : (3 : ℕ) ^ 8192 = 2 ^ 16 * ((3 : ℕ) ^ 8192 / 2 ^ 16) + (2 ^ 15 + 1) := by
    rw [← h]; exact (Nat.div_add_mod _ _).symm
  refine ⟨((3 : ℕ) ^ 8192 / 2 ^ 16 : ℤ), ?_⟩
  have h3 : ((3 : ℤ) ^ 8192 - 1) / 2 ^ 15
      = 2 * ((3 : ℕ) ^ 8192 / 2 ^ 16 : ℤ) + 1 := by
    have e : (3 : ℤ) ^ 8192
        = 2 ^ 16 * ((3 : ℕ) ^ 8192 / 2 ^ 16 : ℤ) + (2 ^ 15 + 1) := by
      have e2 := congrArg (Nat.cast (R := ℤ)) h2
      push_cast at e2
      exact e2
    rw [e]
    have : (2 : ℤ) ^ 16 * ((3 : ℕ) ^ 8192 / 2 ^ 16 : ℤ) + (2 ^ 15 + 1) - 1
        = 2 ^ 15 * (2 * ((3 : ℕ) ^ 8192 / 2 ^ 16 : ℤ) + 1) := by ring
    rw [this]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [h3]

section Helpers

theorem odd_pow {x : ℤ} (hx : Odd x) (n : ℕ) : Odd (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => rw [pow_succ]; exact Odd.mul ih hx

/-- Cancel an odd factor from a power-of-two divisibility. -/
theorem dvd_pow_two_cancel_odd {n : ℕ} {w x : ℤ} (hw : Odd w)
    (h : (2 : ℤ) ^ n ∣ w * x) : (2 : ℤ) ^ n ∣ x := by
  obtain ⟨k, hk⟩ := hw
  have hcop : IsCoprime (2 : ℤ) w := ⟨-k, 1, by rw [hk]; ring⟩
  exact (hcop.pow_left (m := n)).dvd_of_dvd_mul_left h

/-- `2^a ∣ 2^b * odd` forces `a ≤ b`. -/
theorem le_of_pow_two_dvd_odd_mul {a b : ℕ} {w : ℤ} (hw : Odd w)
    (h : (2 : ℤ) ^ a ∣ (2 : ℤ) ^ b * w) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨z, hz⟩ := h
  have h2b : ((2 : ℤ) ^ b) ≠ 0 := by positivity
  have hw' : w = 2 ^ (a - b) * z := by
    apply mul_left_cancel₀ h2b
    rw [hz]
    have : (2 : ℤ) ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  obtain ⟨k, hk⟩ := hw
  have hEven : Even w := by
    rw [hw']
    have : (2 : ℤ) ^ (a - b) = 2 * 2 ^ (a - b - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; exact ⟨2 ^ (a - b - 1) * z, by ring⟩
  obtain ⟨k', hk'⟩ := hEven
  omega

/-- Every nonzero natural is a power of two times an odd. -/
theorem exists_two_pow_mul_odd : ∀ P : ℕ, P ≠ 0 →
    ∃ k q : ℕ, Odd q ∧ P = 2 ^ k * q := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro hP
    by_cases hodd : Odd P
    · exact ⟨0, P, hodd, by simp⟩
    · have heven : Even P := Nat.not_odd_iff_even.mp hodd
      obtain ⟨P', hP'⟩ := heven
      have hP'0 : P' ≠ 0 := by
        rintro rfl; simp at hP'; exact hP hP'
      have hlt : P' < P := by omega
      obtain ⟨k, q, hq, rfl⟩ := ih P' hlt hP'0
      exact ⟨k + 1, q, hq, by rw [hP']; ring⟩

end Helpers

section Basic

variable {j s : ℕ} {c t0 u : ℤ}

theorem even_sum_range {f : ℕ → ℤ} (hf : ∀ i, Even (f i)) :
    ∀ n : ℕ, Even (∑ i ∈ Finset.range n, f i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; exact Even.add ih (hf n)

theorem modEq_sum_range {f g : ℕ → ℤ} {n : ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD n]) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, f i) ≡ ∑ i ∈ Finset.range k, g i [ZMOD n] := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact Int.ModEq.add ih (h k)

theorem ainv_odd : Odd (ainv j c) := by
  unfold ainv
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have heven : Even (∑ i ∈ Finset.range j, (-(2 ^ 15 * c)) ^ (i + 1)) := by
    apply even_sum_range
    intro i
    rw [pow_succ]
    exact Even.mul_left ⟨-(2 ^ 14 * c), by ring⟩ _
  obtain ⟨k, hk⟩ := heven
  exact ⟨k, by rw [hk]; ring⟩

theorem A_odd (hc : Odd c) : Odd (A c) := by
  obtain ⟨k, hk⟩ := hc
  exact ⟨2 ^ 14 * (2 * k + 1), by unfold A; rw [hk]; ring⟩

/-- `A * ainv ≡ 1` modulo `2^(j+15)`, in divisibility form. -/
theorem dvd_A_mul_ainv_sub_one :
    (2 : ℤ) ^ (j + 15) ∣ A c * ainv j c - 1 := by
  have hgeom := geom_sum_mul_neg (-(2 ^ 15 * c) : ℤ) (j + 1)
  have hA : A c = 1 - (-(2 ^ 15 * c)) := by unfold A; ring
  have hprod : A c * ainv j c - 1 = -(-(2 ^ 15 * c)) ^ (j + 1) := by
    unfold ainv
    rw [hA, mul_comm]
    have := hgeom
    linarith [this]
  rw [hprod]
  have hdvd : (2 : ℤ) ^ (j + 15) ∣ (2 ^ 15 * c) ^ (j + 1) := by
    rw [mul_pow]
    apply Dvd.dvd.mul_right
    have h15 : (2 : ℤ) ^ (j + 15) ∣ (2 ^ 15) ^ (j + 1) := by
      rw [← pow_mul]
      exact pow_dvd_pow 2 (by nlinarith [j])
    exact h15
  have hneg : (-(2 ^ 15 * c)) ^ (j + 1) = (-1) ^ (j + 1) * (2 ^ 15 * c) ^ (j + 1) := by
    rw [neg_pow]
  rw [hneg]
  exact dvd_neg.mpr (Dvd.dvd.mul_left hdvd _)

theorem Y0_eq (hs : s ≤ 15) :
    Y0 s t0 u = 2 ^ s * (2 ^ (15 - s) * t0 + u) := by
  unfold Y0
  have h : (2 : ℤ) ^ 15 = 2 ^ s * 2 ^ (15 - s) := by
    rw [← pow_add]; congr 1; omega
  rw [h]; ring

theorem w_odd (hs : s ≤ 14) (hu : Odd u) :
    Odd (2 ^ (15 - s) * t0 + u) := by
  have heven : Even ((2 : ℤ) ^ (15 - s) * t0) := by
    have h : (2 : ℤ) ^ (15 - s) = 2 * 2 ^ (14 - s) := by
      rw [← pow_succ']; congr 1; omega
    rw [h]; exact ⟨2 ^ (14 - s) * t0, by ring⟩
  exact Even.add_odd heven hu

/-- Key identity: `2^15 * orbit_m + nu0 ≡ Y0 * ainv^m [ZMOD 2^(j+15)]`. -/
theorem key_dvd (m : ℕ) :
    (2 : ℤ) ^ (j + 15) ∣
      2 ^ 15 * orbit j s c t0 u m + 2 ^ s * u - Y0 s t0 u * (ainv j c) ^ m := by
  induction m with
  | zero =>
    simp [orbit, Y0]
  | succ m ih =>
    have hstep : orbit j s c t0 u (m + 1)
        = orbit j s c t0 u m + step j s c t0 u m := by
      unfold orbit
      rw [Finset.sum_range_succ]; ring
    have hdiff : (2 ^ 15 * orbit j s c t0 u (m + 1) + 2 ^ s * u
          - Y0 s t0 u * (ainv j c) ^ (m + 1))
        - (2 ^ 15 * orbit j s c t0 u m + 2 ^ s * u
          - Y0 s t0 u * (ainv j c) ^ m)
        = -Y0 s t0 u * (ainv j c) ^ m * (A c * ainv j c - 1) := by
      rw [hstep]
      unfold step A
      ring
    have h2 : (2 : ℤ) ^ (j + 15) ∣
        -Y0 s t0 u * (ainv j c) ^ m * (A c * ainv j c - 1) :=
      Dvd.dvd.mul_left dvd_A_mul_ainv_sub_one _
    have := dvd_add ih (hdiff ▸ h2)
    convert this using 1
    ring

/-- Step formula: `A * d_m ≡ -(c*nu0 + 2^15*c*orbit_m) [ZMOD 2^(j+15)]`. -/
theorem step_formula (m : ℕ) :
    A c * step j s c t0 u m
      ≡ -(c * (2 ^ s * u) + 2 ^ 15 * c * orbit j s c t0 u m)
        [ZMOD 2 ^ (j + 15)] := by
  rw [Int.modEq_iff_dvd]
  have hkey := key_dvd (j := j) (s := s) (c := c) (t0 := t0) (u := u) m
  have hA := dvd_A_mul_ainv_sub_one (j := j) (c := c)
  have heq : (-(c * (2 ^ s * u) + 2 ^ 15 * c * orbit j s c t0 u m))
        - A c * step j s c t0 u m
      = -c * (2 ^ 15 * orbit j s c t0 u m + 2 ^ s * u
          - Y0 s t0 u * (ainv j c) ^ m)
        + c * Y0 s t0 u * (ainv j c) ^ m * (A c * ainv j c - 1) := by
    unfold step
    ring
  rw [heq]
  exact dvd_add (Dvd.dvd.mul_left hkey _) (Dvd.dvd.mul_left hA _)

/-- `nu_m` really represents `nu0 * A^(-m)` modulo `2^(j+15)`. -/
theorem nu_formula (m : ℕ) :
    (A c) ^ m * nu j s c u m ≡ 2 ^ s * u [ZMOD 2 ^ (j + 15)] := by
  rw [Int.modEq_iff_dvd]
  have hA := dvd_A_mul_ainv_sub_one (j := j) (c := c)
  have hpow : (2 : ℤ) ^ (j + 15) ∣ (A c * ainv j c) ^ m - 1 := by
    have h := sub_dvd_pow_sub_pow (A c * ainv j c) 1 m
    simp only [one_pow] at h
    exact dvd_trans hA h
  have heq : 2 ^ s * u - (A c) ^ m * nu j s c u m
      = -(2 ^ s * u) * ((A c * ainv j c) ^ m - 1) := by
    unfold nu
    ring
  rw [heq]
  exact Dvd.dvd.mul_left hpow _

/-- Every step is `2^s` times an odd number. -/
theorem step_eq (hs : s ≤ 14) (hc : Odd c) (hu : Odd u) (m : ℕ) :
    ∃ w : ℤ, Odd w ∧ step j s c t0 u m = 2 ^ s * w := by
  refine ⟨-c * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (m + 1), ?_, ?_⟩
  · exact Odd.mul (Odd.mul (Odd.neg hc) (w_odd hs hu)) (odd_pow ainv_odd _)
  · unfold step
    rw [Y0_eq (by omega : s ≤ 15)]
    ring

theorem orbit_eq_scaled (hs : s ≤ 15) (m : ℕ) :
    orbit j s c t0 u m = t0 + 2 ^ s * scaled j s c t0 u m := by
  unfold orbit scaled step
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Y0_eq hs]
  ring

theorem orbit_modEq_t0 (hs : s ≤ 15) (m : ℕ) :
    orbit j s c t0 u m ≡ t0 [ZMOD 2 ^ s] := by
  rw [orbit_eq_scaled hs, Int.modEq_iff_dvd]
  simp

end Basic

section Order

variable {j s : ℕ} {c : ℤ}

/-- Exact 2-adic valuation of `A^P - 1`: `A^P - 1 = 2^(15+k) * odd`
when `P = 2^k * q` with `q` odd. -/
theorem A_pow_sub_one_exact (hc : Odd c) {k q : ℕ} (hq : Odd q) :
    ∃ w : ℤ, Odd w ∧ (A c) ^ (2 ^ k * q) - 1 = 2 ^ (15 + k) * w := by
  induction k with
  | zero =>
    -- A^q - 1 = (A - 1) * ∑_{i<q} A^i = 2^15 * c * (odd sum)
    have hgeom := geom_sum_mul (A c) q
    have hsum_odd : Odd (∑ i ∈ Finset.range q, (A c) ^ i) := by
      have hmod : (∑ i ∈ Finset.range q, (A c) ^ i) ≡ (q : ℤ) [ZMOD 2] := by
        have hA1 : A c ≡ 1 [ZMOD 2] := by
          unfold A
          have : (2 : ℤ) ^ 15 * c ≡ 0 [ZMOD 2] := by
            rw [Int.modEq_zero_iff_dvd]
            exact ⟨2 ^ 14 * c, by ring⟩
          simpa using Int.ModEq.add_left 1 this
        calc (∑ i ∈ Finset.range q, (A c) ^ i)
            ≡ ∑ _i ∈ Finset.range q, (1 : ℤ) [ZMOD 2] :=
              modEq_sum_range (fun i => (hA1.pow i).trans (by simp)) q
          _ = (q : ℤ) := by simp
      obtain ⟨r, hr⟩ := hq
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨z, hz⟩ := hmod
      refine ⟨r - z, ?_⟩
      have hq' : (q : ℤ) = 2 * r + 1 := by exact_mod_cast hr
      omega
    refine ⟨c * ∑ i ∈ Finset.range q, (A c) ^ i, Odd.mul hc hsum_odd, ?_⟩
    simp only [pow_zero, one_mul, Nat.add_zero]
    have hA1 : A c - 1 = 2 ^ 15 * c := by unfold A; ring
    have : (A c) ^ q - 1
        = (∑ i ∈ Finset.range q, (A c) ^ i) * (A c - 1) := hgeom.symm
    rw [this, hA1]; ring
  | succ k ih =>
    obtain ⟨w, hw, hw_eq⟩ := ih
    -- x = A^(2^k*q), x - 1 = 2^(15+k) * w; x^2 - 1 = 2^(16+k) * odd
    set x := (A c) ^ (2 ^ k * q) with hx
    have hx1 : x - 1 = 2 ^ (15 + k) * w := hw_eq
    have hxodd : Odd x := odd_pow (A_odd hc) _
    have hxp1 : ∃ w' : ℤ, Odd w' ∧ x + 1 = 2 * w' := by
      refine ⟨1 + 2 ^ (14 + k) * w, ?_, ?_⟩
      · apply Odd.add_even
        · exact ⟨0, rfl⟩
        · have h : (2 : ℤ) ^ (14 + k) = 2 * 2 ^ (13 + k) := by
            rw [← pow_succ']; congr 1; omega
          rw [h]; exact ⟨2 ^ (13 + k) * w, by ring⟩
      · have h : (2 : ℤ) ^ (15 + k) = 2 * 2 ^ (14 + k) := by
          rw [← pow_succ']; congr 1; omega
        linear_combination hx1 + w * h
    obtain ⟨w', hw', hw'_eq⟩ := hxp1
    refine ⟨w * w', Odd.mul hw hw', ?_⟩
    have hpow : (2 : ℕ) ^ (k + 1) * q = (2 ^ k * q) * 2 := by
      rw [pow_succ]; ring
    rw [hpow, pow_mul]
    have hsq : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [← hx, hsq, hx1, hw'_eq]
    have : (15 + (k + 1)) = (15 + k) + 1 := by omega
    rw [this, pow_succ]
    ring

/-- Order criterion: `2^(15+(j-s)) ∣ A^P - 1` iff `2^(j-s) ∣ P`. -/
theorem order_iff (hc : Odd c) (P : ℕ) :
    (2 : ℤ) ^ (15 + (j - s)) ∣ (A c) ^ P - 1 ↔ 2 ^ (j - s) ∣ P := by
  by_cases hP : P = 0
  · subst hP; simp
  · obtain ⟨k, q, hq, rfl⟩ := exists_two_pow_mul_odd P hP
    obtain ⟨w, hw, hw_eq⟩ := A_pow_sub_one_exact hc hq
    constructor
    · intro h
      rw [hw_eq] at h
      have hle : 15 + (j - s) ≤ 15 + k := le_of_pow_two_dvd_odd_mul hw h
      have hjs : j - s ≤ k := by omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hjs) q
    · intro h
      have hjs : j - s ≤ k := by
        by_contra hlt
        push_neg at hlt
        have h2 : 2 ^ (k + 1) ∣ 2 ^ k * q :=
          dvd_trans (pow_dvd_pow 2 (by omega : k + 1 ≤ j - s)) h
        obtain ⟨z, hz⟩ := h2
        have hq_even : Even q := by
          refine ⟨z, ?_⟩
          have h2k : (2 : ℕ) ^ k ≠ 0 := by positivity
          apply Nat.mul_left_cancel (n := 2 ^ k) (by positivity)
          rw [hz, pow_succ]; ring
        obtain ⟨r, hr⟩ := hq
        obtain ⟨r', hr'⟩ := hq_even
        omega
      rw [hw_eq]
      apply Dvd.dvd.mul_right
      exact pow_dvd_pow 2 (by omega)

end Order

section Main

variable {j s : ℕ} {c t0 u : ℤ} (hs : s ≤ 14) (hsj : s < j)
  (hc : Odd c) (hu : Odd u)

/-- Exact period criterion: `orbit_(m+P) ≡ orbit_m [ZMOD 2^j]` iff
`2^(j-s) ∣ P`. -/
theorem period_iff (hs : s ≤ 14) (hsj : s < j) (hc : Odd c) (hu : Odd u) (m P : ℕ) :
    orbit j s c t0 u (m + P) ≡ orbit j s c t0 u m [ZMOD 2 ^ j]
      ↔ 2 ^ (j - s) ∣ P := by
  have hkey1 := key_dvd (j := j) (s := s) (c := c) (t0 := t0) (u := u) (m + P)
  have hkey2 := key_dvd (j := j) (s := s) (c := c) (t0 := t0) (u := u) m
  -- 2^15 * (orbit_(m+P) - orbit_m) ≡ Y0 * ainv^m * (ainv^P - 1) mod 2^(j+15)
  have hdiff : (2 : ℤ) ^ (j + 15) ∣
      2 ^ 15 * (orbit j s c t0 u (m + P) - orbit j s c t0 u m)
        - Y0 s t0 u * (ainv j c) ^ m * ((ainv j c) ^ P - 1) := by
    have h := dvd_sub hkey1 hkey2
    convert h using 1
    rw [pow_add]
    ring
  have hY0 : Y0 s t0 u = 2 ^ s * (2 ^ (15 - s) * t0 + u) := Y0_eq (by omega)
  have hw : Odd (2 ^ (15 - s) * t0 + u) := w_odd hs hu
  have hodd_factor : Odd ((2 ^ (15 - s) * t0 + u) * (ainv j c) ^ m) :=
    Odd.mul hw (odd_pow ainv_odd m)
  constructor
  · intro hmod
    rw [Int.modEq_iff_dvd] at hmod
    -- 2^(j+15) ∣ Y0 * ainv^m * (ainv^P - 1)
    have h1 : (2 : ℤ) ^ (j + 15) ∣
        Y0 s t0 u * (ainv j c) ^ m * ((ainv j c) ^ P - 1) := by
      have h2 : (2 : ℤ) ^ (j + 15) ∣
          2 ^ 15 * (orbit j s c t0 u (m + P) - orbit j s c t0 u m) := by
        obtain ⟨z, hz⟩ := hmod
        refine ⟨-z, ?_⟩
        have e1 : (2 : ℤ) ^ (j + 15) = 2 ^ 15 * 2 ^ j := by
          rw [← pow_add]; congr 1; omega
        linear_combination -(2 : ℤ) ^ 15 * hz + z * e1
      have h3 := dvd_sub h2 hdiff
      convert h3 using 1
      ring
    rw [hY0] at h1
    -- cancel 2^s
    have h4 : (2 : ℤ) ^ (15 + (j - s)) ∣
        ((2 ^ (15 - s) * t0 + u) * (ainv j c) ^ m) * ((ainv j c) ^ P - 1) := by
      obtain ⟨z, hz⟩ := h1
      refine ⟨z, ?_⟩
      have h2s : ((2 : ℤ) ^ s) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2s
      have e1 : (2 : ℤ) ^ (j + 15) = 2 ^ s * 2 ^ (15 + (j - s)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination hz + z * e1
    have h5 : (2 : ℤ) ^ (15 + (j - s)) ∣ (ainv j c) ^ P - 1 :=
      dvd_pow_two_cancel_odd hodd_factor h4
    -- transfer to A^P
    have h6 : (2 : ℤ) ^ (15 + (j - s)) ∣ (A c) ^ P - 1 := by
      have hA := dvd_A_mul_ainv_sub_one (j := j) (c := c)
      have hA' : (2 : ℤ) ^ (15 + (j - s)) ∣ A c * ainv j c - 1 :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hA
      have hpow : (2 : ℤ) ^ (15 + (j - s)) ∣ (A c * ainv j c) ^ P - 1 := by
        have h := sub_dvd_pow_sub_pow (A c * ainv j c) 1 P
        simp only [one_pow] at h
        exact dvd_trans hA' h
      have heq : (A c) ^ P - 1
          = (A c) ^ P * (1 - (ainv j c) ^ P) + ((A c * ainv j c) ^ P - 1) := by
        rw [mul_pow]; ring
      rw [heq]
      apply dvd_add _ hpow
      have : (A c) ^ P * (1 - (ainv j c) ^ P)
          = -((A c) ^ P * ((ainv j c) ^ P - 1)) := by ring
      rw [this]
      exact dvd_neg.mpr (Dvd.dvd.mul_left h5 _)
    exact (order_iff (j := j) (s := s) hc P).mp h6
  · intro hP
    have h6 : (2 : ℤ) ^ (15 + (j - s)) ∣ (A c) ^ P - 1 :=
      (order_iff (j := j) (s := s) hc P).mpr hP
    have h5 : (2 : ℤ) ^ (15 + (j - s)) ∣ (ainv j c) ^ P - 1 := by
      have hA := dvd_A_mul_ainv_sub_one (j := j) (c := c)
      have hA' : (2 : ℤ) ^ (15 + (j - s)) ∣ A c * ainv j c - 1 :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hA
      have hpow : (2 : ℤ) ^ (15 + (j - s)) ∣ (A c * ainv j c) ^ P - 1 := by
        have h := sub_dvd_pow_sub_pow (A c * ainv j c) 1 P
        simp only [one_pow] at h
        exact dvd_trans hA' h
      have heq : (ainv j c) ^ P - 1
          = (ainv j c) ^ P * (1 - (A c) ^ P) + ((A c * ainv j c) ^ P - 1) := by
        rw [mul_pow]; ring
      rw [heq]
      apply dvd_add _ hpow
      have : (ainv j c) ^ P * (1 - (A c) ^ P)
          = -((ainv j c) ^ P * ((A c) ^ P - 1)) := by ring
      rw [this]
      exact dvd_neg.mpr (Dvd.dvd.mul_left h6 _)
    -- 2^(j+15) ∣ Y0 * ainv^m * (ainv^P - 1)
    have h1 : (2 : ℤ) ^ (j + 15) ∣
        Y0 s t0 u * (ainv j c) ^ m * ((ainv j c) ^ P - 1) := by
      rw [hY0]
      obtain ⟨z, hz⟩ := h5
      refine ⟨(2 ^ (15 - s) * t0 + u) * (ainv j c) ^ m * z, ?_⟩
      rw [hz]
      have e1 : (2 : ℤ) ^ (j + 15) = 2 ^ s * 2 ^ (15 + (j - s)) := by
        rw [← pow_add]; congr 1; omega
      rw [e1]; ring
    have h2 : (2 : ℤ) ^ (j + 15) ∣
        2 ^ 15 * (orbit j s c t0 u (m + P) - orbit j s c t0 u m) := by
      have h3 := dvd_add hdiff h1
      convert h3 using 1
      ring
    rw [Int.modEq_iff_dvd]
    obtain ⟨z, hz⟩ := h2
    refine ⟨-z, ?_⟩
    have h215 : ((2 : ℤ) ^ 15) ≠ 0 := by positivity
    apply mul_left_cancel₀ h215
    have e1 : (2 : ℤ) ^ (j + 15) = 2 ^ 15 * 2 ^ j := by
      rw [← pow_add]; congr 1; omega
    linear_combination -hz - z * e1

/-- Exact minimal period `2^(j-s)`. -/
theorem exact_period (hs : s ≤ 14) (hsj : s < j) (hc : Odd c) (hu : Odd u) (m : ℕ) :
    orbit j s c t0 u (m + 2 ^ (j - s)) ≡ orbit j s c t0 u m [ZMOD 2 ^ j]
    ∧ ∀ P : ℕ, 0 < P → P < 2 ^ (j - s) →
        ¬ orbit j s c t0 u (m + P) ≡ orbit j s c t0 u m [ZMOD 2 ^ j] := by
  refine ⟨(period_iff (t0 := t0) hs hsj hc hu m _).mpr dvd_rfl, ?_⟩
  intro P hP0 hPlt hmod
  have hdvd := (period_iff (t0 := t0) hs hsj hc hu m P).mp hmod
  have := Nat.le_of_dvd hP0 hdvd
  omega

/-- The orbit traverses the full coset `t0 + 2^s * ℤ` modulo `2^j`. -/
theorem coset_surjective (hs : s ≤ 14) (hsj : s < j) (hc : Odd c) (hu : Odd u) {x : ℤ} (hx : x ≡ t0 [ZMOD 2 ^ s]) :
    ∃ m : ℕ, m < 2 ^ (j - s) ∧ orbit j s c t0 u m ≡ x [ZMOD 2 ^ j] := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hx
  -- map on ZMod (2^(j-s)) via scaled orbit at the representative
  haveI : NeZero (2 ^ (j - s)) := ⟨by positivity⟩
  set f : ZMod (2 ^ (j - s)) → ZMod (2 ^ (j - s)) :=
    fun a => (scaled j s c t0 u a.val : ZMod (2 ^ (j - s))) with hf
  have hinj : Function.Injective f := by
    intro a b hab
    have ha : a.val < 2 ^ (j - s) := ZMod.val_lt a
    have hb : b.val < 2 ^ (j - s) := ZMod.val_lt b
    have hscaled : scaled j s c t0 u a.val ≡ scaled j s c t0 u b.val
        [ZMOD 2 ^ (j - s)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hab
    have horbit : orbit j s c t0 u a.val ≡ orbit j s c t0 u b.val [ZMOD 2 ^ j] := by
      rw [orbit_eq_scaled (by omega : s ≤ 15), orbit_eq_scaled (by omega : s ≤ 15),
        Int.modEq_iff_dvd] at *
      obtain ⟨w, hw⟩ := hscaled
      refine ⟨w, ?_⟩
      have e1 : (2 : ℤ) ^ j = 2 ^ s * 2 ^ (j - s) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (2 : ℤ) ^ s * hw - w * e1
    have hval : a.val = b.val := by
      have key : ∀ p q : ℕ, p < 2 ^ (j - s) → q < 2 ^ (j - s) → p ≤ q →
          orbit j s c t0 u p ≡ orbit j s c t0 u q [ZMOD 2 ^ j] → p = q := by
        intro p q hp hq hle horb
        obtain ⟨P, hP⟩ : ∃ P, q = p + P := ⟨q - p, by omega⟩
        have hdvd : 2 ^ (j - s) ∣ P := by
          have h := (period_iff (t0 := t0) hs hsj hc hu p P).mp
          rw [← hP] at h
          exact h horb.symm
        have hP0 : P = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
          omega
        omega
      rcases le_total a.val b.val with hle | hle
      · exact key a.val b.val ha hb hle horbit
      · exact (key b.val a.val hb ha hle horbit.symm).symm
    have : a = b := by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hval]
    exact this
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨a, ha⟩ := hsurj ((-z) : ZMod (2 ^ (j - s)))
  refine ⟨a.val, ZMod.val_lt a, ?_⟩
  have ha' : (scaled j s c t0 u a.val : ZMod (2 ^ (j - s)))
      = ((-z : ℤ) : ZMod (2 ^ (j - s))) := by
    push_cast
    exact ha
  have hscaled : scaled j s c t0 u a.val ≡ -z [ZMOD 2 ^ (j - s)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ha'
  rw [orbit_eq_scaled (by omega : s ≤ 15), Int.modEq_iff_dvd] at *
  obtain ⟨w, hw⟩ := hscaled
  refine ⟨w, ?_⟩
  have e1 : (2 : ℤ) ^ j = 2 ^ s * 2 ^ (j - s) := by
    rw [← pow_add]; congr 1; omega
  linear_combination -hz + (2 : ℤ) ^ s * hw - w * e1

/-- Equal frequency: over `m < 2^j`, each coset value occurs exactly
`2^s` times. -/
theorem equal_frequency (hs : s ≤ 14) (hsj : s < j) (hc : Odd c) (hu : Odd u) {x : ℤ} (hx : x ≡ t0 [ZMOD 2 ^ s]) :
    ((Finset.range (2 ^ j)).filter
      (fun m => orbit j s c t0 u m ≡ x [ZMOD 2 ^ j])).card = 2 ^ s := by
  obtain ⟨r, hrlt, hrx⟩ := coset_surjective hs hsj hc hu hx
  have hperiod : 2 ^ j = 2 ^ (j - s) * 2 ^ s := by
    rw [← pow_add]; congr 1; omega
  have hmem : ∀ m : ℕ, m < 2 ^ j →
      (orbit j s c t0 u m ≡ x [ZMOD 2 ^ j] ↔ m ≡ r [MOD 2 ^ (j - s)]) := by
    intro m hm
    constructor
    · intro hmx
      have hmr : orbit j s c t0 u m ≡ orbit j s c t0 u r [ZMOD 2 ^ j] :=
        hmx.trans hrx.symm
      by_cases hle : r ≤ m
      · obtain ⟨P, hP⟩ : ∃ P, m = r + P := ⟨m - r, by omega⟩
        have hdvd : 2 ^ (j - s) ∣ P :=
          (period_iff (t0 := t0) hs hsj hc hu r P).mp (hP ▸ hmr)
        obtain ⟨k, hk⟩ := hdvd
        exact ((Nat.modEq_iff_dvd' hle).mpr ⟨k, by rw [hP, hk]; omega⟩).symm
      · obtain ⟨P, hP⟩ : ∃ P, r = m + P := ⟨r - m, by omega⟩
        have hdvd : 2 ^ (j - s) ∣ P :=
          (period_iff (t0 := t0) hs hsj hc hu m P).mp (hP ▸ hmr.symm)
        have hdvd2 := hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hP0 : P = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd2
          omega
        subst hP0
        simp at hP
        rw [hP]
    · intro hmr
      have h1 : orbit j s c t0 u m ≡ orbit j s c t0 u r [ZMOD 2 ^ j] := by
        by_cases hle : r ≤ m
        · obtain ⟨P, hP⟩ : ∃ P, m = r + P := ⟨m - r, by omega⟩
          have hdvd : 2 ^ (j - s) ∣ P := by
            have hmr2 := hmr.symm
            rw [Nat.modEq_iff_dvd' hle] at hmr2
            obtain ⟨k, hk⟩ := hmr2
            exact ⟨k, by omega⟩
          rw [hP]
          exact (period_iff (t0 := t0) hs hsj hc hu r P).mpr hdvd
        · have hmr' : m = r := by
            have h2 : r % 2 ^ (j - s) = r := Nat.mod_eq_of_lt hrlt
            have h3 : m % 2 ^ (j - s) = m :=
              Nat.mod_eq_of_lt (lt_trans (lt_of_not_ge hle) hrlt)
            unfold Nat.ModEq at hmr
            omega
          rw [hmr']
      exact h1.trans hrx
  -- filter equals image of range (2^s) under k ↦ r + k * 2^(j-s)
  have hfilter : (Finset.range (2 ^ j)).filter
        (fun m => orbit j s c t0 u m ≡ x [ZMOD 2 ^ j])
      = (Finset.range (2 ^ s)).image (fun k => r + k * 2 ^ (j - s)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hmx⟩
      have hmr := (hmem m hm).mp hmx
      by_cases hle : r ≤ m
      · obtain ⟨P, hP⟩ : ∃ P, m = r + P := ⟨m - r, by omega⟩
        have hdvd : 2 ^ (j - s) ∣ P := by
          have hmr2 := hmr.symm
          rw [Nat.modEq_iff_dvd' hle] at hmr2
          obtain ⟨k, hk⟩ := hmr2
          exact ⟨k, by omega⟩
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, ?_, by rw [hP, hk]; ring⟩
        by_contra hkge
        push_neg at hkge
        have : 2 ^ j ≤ m := by
          rw [hperiod, hP, hk]
          have h1 : 2 ^ (j - s) * 2 ^ s ≤ k * 2 ^ (j - s) := by
            calc 2 ^ (j - s) * 2 ^ s = 2 ^ s * 2 ^ (j - s) := by ring
              _ ≤ k * 2 ^ (j - s) := Nat.mul_le_mul_right _ hkge
          have h2 : 2 ^ (j - s) * k = k * 2 ^ (j - s) := by ring
          omega
        omega
      · have hmr' : m = r := by
          have h2 : r % 2 ^ (j - s) = r := Nat.mod_eq_of_lt hrlt
          have h3 : m % 2 ^ (j - s) = m :=
            Nat.mod_eq_of_lt (lt_trans (lt_of_not_ge hle) hrlt)
          unfold Nat.ModEq at hmr
          omega
        exact ⟨0, by positivity, by rw [hmr']; simp⟩
    · rintro ⟨k, hk, rfl⟩
      have hm : r + k * 2 ^ (j - s) < 2 ^ j := by
        rw [hperiod]
        have h1 : (k + 1) * 2 ^ (j - s) ≤ 2 ^ s * 2 ^ (j - s) :=
          Nat.mul_le_mul_right _ hk
        have h2 : 2 ^ (j - s) * 2 ^ s = 2 ^ s * 2 ^ (j - s) := by ring
        have h3 : (k + 1) * 2 ^ (j - s) = k * 2 ^ (j - s) + 2 ^ (j - s) := by ring
        omega
      refine ⟨hm, (hmem _ hm).mpr ?_⟩
      unfold Nat.ModEq
      have h1 : (r + k * 2 ^ (j - s)) % 2 ^ (j - s) = r % 2 ^ (j - s) := by
        rw [show r + k * 2 ^ (j - s) = r + 2 ^ (j - s) * k by ring,
          Nat.add_mul_mod_self_left]
      rw [h1, Nat.mod_eq_of_lt hrlt]
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    have hpos : 0 < 2 ^ (j - s) := by positivity
    have : a * 2 ^ (j - s) = b * 2 ^ (j - s) := by omega
    exact Nat.mul_right_cancel hpos this

/-- Step constancy modulo `2^j` iff `j ≤ s + 15`. -/
theorem step_constant_iff (hs : s ≤ 14) (hsj : s < j) (hc : Odd c) (hu : Odd u) (m : ℕ) :
    step j s c t0 u (m + 1) ≡ step j s c t0 u m [ZMOD 2 ^ j]
      ↔ j ≤ s + 15 := by
  have hA := dvd_A_mul_ainv_sub_one (j := j) (c := c)
  obtain ⟨E, hE⟩ := hA
  have hw : Odd (2 ^ (15 - s) * t0 + u) := w_odd hs hu
  have hodd : Odd (c ^ 2 * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (m + 2)) :=
    Odd.mul (Odd.mul (odd_pow hc 2) hw) (odd_pow ainv_odd _)
  -- diff = 2^(s+15) * odd - 2^(j+15) * z
  have hdiff : step j s c t0 u (m + 1) - step j s c t0 u m
      = 2 ^ (s + 15) * (c ^ 2 * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (m + 2))
        - 2 ^ (j + 15) * (c * Y0 s t0 u * (ainv j c) ^ (m + 1) * E) := by
    unfold step
    rw [Y0_eq (by omega : s ≤ 15)]
    unfold A at hE
    linear_combination (-c * (2 ^ s * (2 ^ (15 - s) * t0 + u))
      * (ainv j c) ^ (m + 1)) * hE
  rw [Int.modEq_iff_dvd,
    show step j s c t0 u m - step j s c t0 u (m + 1)
      = -(step j s c t0 u (m + 1) - step j s c t0 u m) by ring,
    dvd_neg, hdiff]
  constructor
  · intro hdvd
    by_contra hlt
    push_neg at hlt
    -- diff = 2^(s+15) * (odd - even), so 2^j ∣ diff forces j ≤ s+15
    have hfact : 2 ^ (s + 15) * (c ^ 2 * (2 ^ (15 - s) * t0 + u)
          * (ainv j c) ^ (m + 2))
        - 2 ^ (j + 15) * (c * Y0 s t0 u * (ainv j c) ^ (m + 1) * E)
      = 2 ^ (s + 15) * ((c ^ 2 * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (m + 2))
          - 2 ^ (j - s) * (c * Y0 s t0 u * (ainv j c) ^ (m + 1) * E)) := by
      have e1 : (2 : ℤ) ^ (j + 15) = 2 ^ (s + 15) * 2 ^ (j - s) := by
        rw [← pow_add]; congr 1; omega
      rw [e1]; ring
    rw [hfact] at hdvd
    have hodd' : Odd ((c ^ 2 * (2 ^ (15 - s) * t0 + u) * (ainv j c) ^ (m + 2))
        - 2 ^ (j - s) * (c * Y0 s t0 u * (ainv j c) ^ (m + 1) * E)) := by
      apply Odd.sub_even hodd
      have h : (2 : ℤ) ^ (j - s) = 2 * 2 ^ (j - s - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h]
      exact ⟨2 ^ (j - s - 1) * (c * Y0 s t0 u * (ainv j c) ^ (m + 1) * E), by ring⟩
    have hle := le_of_pow_two_dvd_odd_mul hodd' hdvd
    omega
  · intro hj
    apply dvd_sub
    · exact Dvd.dvd.mul_right (pow_dvd_pow 2 hj) _
    · exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _

end Main

#print axioms concrete_c_odd
#print axioms step_formula
#print axioms nu_formula
#print axioms period_iff
#print axioms exact_period
#print axioms coset_surjective
#print axioms equal_frequency
#print axioms step_constant_iff

end NuStarOrbit
