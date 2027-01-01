import Mathlib
import Collatz.Community.Ledger.LockstepStay

/-!
# Haar stay law (v2-depletion.md §1, §5; critic-112 item 4)

Lockstep pair `x′ = 3^J x + q` (notation of `LockstepStay`), `D = (3^J − 1)x + q`,
`v = v₂(3^J − 1)`, `w = v₂(q)`. By `LockstepStay.pair_hold_exact` the hold of the pair is
`h = v₂(D)`.

* `exact_iff`: `2^k ∥ y ↔ y mod 2^(k+1) = 2^k`.
* `haar_hold_count`: for every `J`, `x`, `k`, exactly one residue `q mod 2^(k+1)` gives
  `v₂((3^J − 1)x + q) = k`; `haar_hold_count_agree` is the same statement phrased with the
  landed `LockstepStay.Agree` (hold exactly `k`). So for Haar `q` (any fixed `x`) the hold is
  Geom₀(½): `P(h = k) = 2^{−(k+1)}`.
* `stay_law_mix` (any `v`, including `v = 0`): mixing the conditional law
  `h = w` (`w < v`), `h = v + Geom₀(½)` (`w ≥ v`) over Haar `w`, `P(w = j) = 2^{−(j+1)}`,
  gives `2^{−(k+1)}`: the `v`-dependence cancels identically.
* `two_mul_T_even/odd` and `branch_*`: the four rows of Lemma HI, as exact integer identities
  for the landed map `LockstepStay.T`:
  `2·(T x′ − 3^{J′} T x) = q′·2` with `J′ ∈ {J, J+1, J−1}`.
* `stay_branch_formula`, `stay_branch_bij`: on the stay/b = 1 row, `q = 2r` gives
  `q′ = 3r + (1 − 3^J)/2`, a unit-slope affine bijection of `ZMod (2^m)` (so Haar ↦ Haar).
  (The draft's `stay_branch_bij` with `/2` in `ZMod` did not elaborate; this is the corrected form.)

Only this file's own statements are unfolded; `LockstepStay.T` is read through `rfl`.
-/

open Finset

namespace CollatzConjecture.HaarStayLaw

open CollatzConjecture.LockstepStay

/-- Exact valuation `k` ⟺ residue `2^k` mod `2^(k+1)`. -/
lemma exact_iff (k : ℕ) (y : ℤ) :
    ((2 : ℤ) ^ k ∣ y ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ y) ↔ y % 2 ^ (k + 1) = 2 ^ k := by
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have h2 : (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  constructor
  · rintro ⟨⟨a, rfl⟩, hn⟩
    have ha : a % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one a with h | h
      · exfalso; apply hn; rw [h2]; exact mul_dvd_mul_left _ (Int.dvd_of_emod_eq_zero h)
      · exact h
    rw [h2, Int.mul_emod_mul_of_pos _ _ hp, ha, mul_one]
  · intro h
    have hy : y = 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + 2 ^ k := by
      have := Int.mul_ediv_add_emod y (2 ^ (k + 1)); omega
    refine ⟨?_, ?_⟩
    · rw [hy, h2]; exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dvd_rfl
    · intro hd; rw [Int.dvd_iff_emod_eq_zero, h] at hd; exact absurd hd hp.ne'

theorem haar_hold_count (J : ℕ) (x : ℤ) (k : ℕ) :
    ((Finset.range (2 ^ (k + 1))).filter (fun q : ℕ =>
        (2 : ℤ) ^ k ∣ (3 ^ J - 1) * x + q ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ (3 ^ J - 1) * x + q)).card = 1 := by
  set c : ℤ := (3 ^ J - 1) * x
  have hM : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  set n : ℤ := (2 ^ k - c) % 2 ^ (k + 1)
  have hn0 : 0 ≤ n := Int.emod_nonneg _ hM.ne'
  have hn1 : n < 2 ^ (k + 1) := Int.emod_lt_of_pos _ hM
  rw [Finset.card_eq_one]
  refine ⟨n.toNat, ?_⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, exact_iff]
  constructor
  · rintro ⟨hq, he⟩
    have hq' : ((q : ℕ) : ℤ) < 2 ^ (k + 1) := by exact_mod_cast hq
    -- q ≡ 2^k - c and 0 ≤ q < 2^(k+1)
    have : ((q : ℤ)) % 2 ^ (k + 1) = n := by
      have e1 : (c + q) % 2 ^ (k + 1) = (2 ^ k : ℤ) % 2 ^ (k + 1) := by
        rw [he, Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; linarith [(by positivity : (0:ℤ) < 2 ^ k)])]
      have := Int.emod_emod_of_dvd (c + q) (dvd_refl (2 ^ (k + 1) : ℤ))
      simp only [n]
      rw [Int.emod_emod_of_dvd] at * <;> try exact dvd_rfl
      have h3 := Int.ModEq.sub_left (2 ^ k) (e1 : (c + q) ≡ 2 ^ k [ZMOD 2 ^ (k + 1)])
      have h4 : (2 ^ k - (c + q) : ℤ) ≡ 0 [ZMOD 2 ^ (k+1)] := by
        have := h3; simpa using this
      have h5 : (q : ℤ) ≡ 2 ^ k - c [ZMOD 2 ^ (k+1)] := by
        have := (Int.ModEq.add_right (q : ℤ) h4); simp only [zero_add] at this
        rw [show (2 ^ k - (c + q) + q : ℤ) = 2 ^ k - c by ring] at this; exact this.symm
      exact h5
    rw [Int.emod_eq_of_lt (by positivity) hq'] at this
    omega
  · rintro rfl
    refine ⟨by have h := hn1; rw [← Int.toNat_of_nonneg hn0] at h; exact_mod_cast h, ?_⟩
    rw [Int.toNat_of_nonneg hn0]
    simp only [n]
    rw [Int.add_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.add_emod]
    rw [show c + (2 ^ k - c) = (2 ^ k : ℤ) by ring]
    exact Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; linarith [(by positivity : (0:ℤ) < 2 ^ k)])


open Classical in
/-- `haar_hold_count` for the landed hold predicate: exactly one `q mod 2^(k+1)` makes the
lockstep pair `(x, 3^J x + q)` hold for exactly `k` steps. -/
theorem haar_hold_count_agree (J : ℕ) (x : ℤ) (k : ℕ) :
    ((Finset.range (2 ^ (k + 1))).filter (fun q : ℕ =>
        Agree k x (3 ^ J * x + q) ∧ ¬ Agree (k + 1) x (3 ^ J * x + q))).card = 1 := by
  refine (congrArg Finset.card ?_).trans (haar_hold_count J x k)
  apply Finset.filter_congr
  intro q _
  rw [agree_iff, agree_iff, pair_diff]

/-- **Haar mix of the stay law.** For every `v` (no hypothesis needed):
`Σ_{w<v} 2^{−(w+1)}·[k = w] + 2^{−v}·[v ≤ k]·2^{−(k−v+1)} = 2^{−(k+1)}`. -/
theorem stay_law_mix (v k : ℕ) :
    (∑ w ∈ Finset.range v, (1/2 : ℚ) ^ (w + 1) * (if k = w then 1 else 0))
      + (1/2 : ℚ) ^ v * (if v ≤ k then (1/2 : ℚ) ^ (k - v + 1) else 0) = (1/2 : ℚ) ^ (k + 1) := by
  by_cases h : k < v
  · have hvk : ¬ v ≤ k := by omega
    simp only [hvk, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · have hvk : v ≤ k := by omega
    simp only [hvk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · rw [zero_add, ← pow_add]; congr 1; omega
    · intro w hw; have := Finset.mem_range.mp hw; simp; omega

/-! ## The four branches of Lemma HI for `LockstepStay.T` -/

theorem two_mul_T_even {x : ℤ} (h : x % 2 = 0) : 2 * T x = x := by
  have e : T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := rfl
  rw [e]; simp only [h, ↓reduceIte]; omega

theorem two_mul_T_odd {x : ℤ} (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  have e : T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := rfl
  rw [e]; simp only [show ¬ x % 2 = 0 by omega, ↓reduceIte]; omega

theorem three_pow_emod_two (J : ℕ) : (3 : ℤ) ^ J % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (by decide))

theorem pair_emod_two (J : ℕ) (x q : ℤ) :
    (3 ^ J * x + q) % 2 = (x + q) % 2 := by
  rw [Int.add_emod, Int.mul_emod, three_pow_emod_two, one_mul, Int.emod_emod_of_dvd _ dvd_rfl,
    ← Int.add_emod]

/-- Stay, `b = 0` (`q, x` even): `J′ = J`, `q′ = q/2`. -/
theorem branch_even_even (J : ℕ) {x q : ℤ} (hx : x % 2 = 0) (hq : q % 2 = 0) :
    2 * (T (3 ^ J * x + q) - 3 ^ J * T x) = q := by
  have h1 := two_mul_T_even hx
  have h2 := two_mul_T_even (x := 3 ^ J * x + q) (by rw [pair_emod_two]; omega)
  linear_combination h2 - (3 : ℤ) ^ J * h1

/-- Stay, `b = 1` (`q` even, `x` odd): `J′ = J`, `q′ = (3q + 1 − 3^J)/2`. -/
theorem branch_even_odd (J : ℕ) {x q : ℤ} (hx : x % 2 = 1) (hq : q % 2 = 0) :
    2 * (T (3 ^ J * x + q) - 3 ^ J * T x) = 3 * q + 1 - 3 ^ J := by
  have h1 := two_mul_T_odd hx
  have h2 := two_mul_T_odd (x := 3 ^ J * x + q) (by rw [pair_emod_two]; omega)
  linear_combination h2 - (3 : ℤ) ^ J * h1

/-- Move up, `b = 0` (`q` odd, `x` even): `J′ = J + 1`, `q′ = (3q + 1)/2`. -/
theorem branch_odd_even (J : ℕ) {x q : ℤ} (hx : x % 2 = 0) (hq : q % 2 = 1) :
    2 * (T (3 ^ J * x + q) - 3 ^ (J + 1) * T x) = 3 * q + 1 := by
  have h1 := two_mul_T_even hx
  have h2 := two_mul_T_odd (x := 3 ^ J * x + q) (by rw [pair_emod_two]; omega)
  linear_combination h2 - (3 : ℤ) ^ (J + 1) * h1

/-- Move down, `b = 1` (`q`, `x` odd), written for `J + 1`: `J′ = J`, `q′ = (q − 3^J)/2`. -/
theorem branch_odd_odd (J : ℕ) {x q : ℤ} (hx : x % 2 = 1) (hq : q % 2 = 1) :
    2 * (T (3 ^ (J + 1) * x + q) - 3 ^ J * T x) = q - 3 ^ J := by
  have h1 := two_mul_T_odd hx
  have h2 := two_mul_T_even (x := 3 ^ (J + 1) * x + q) (by rw [pair_emod_two]; omega)
  linear_combination h2 - (3 : ℤ) ^ J * h1

/-! ## The stay/b = 1 row is a unit-slope affine bijection mod `2^m` -/

/-- With `q = 2r`: `(3q + 1 − 3^J)/2 = 3r + (1 − 3^J)/2` (exact integer division). -/
theorem stay_branch_formula (J : ℕ) (r : ℤ) :
    (3 * (2 * r) + 1 - 3 ^ J) / 2 = 3 * r + (1 - 3 ^ J) / 2 := by
  have : (2 : ℤ) ∣ 1 - 3 ^ J := by
    have : Odd ((3 : ℤ) ^ J) := Odd.pow (by decide)
    rcases this with ⟨t, ht⟩; exact ⟨-t, by rw [ht]; ring⟩
  rcases this with ⟨t, ht⟩
  rw [show (3 * (2 * r) + 1 - 3 ^ J : ℤ) = 2 * (3 * r + t) by linarith, ht]
  simp

/-- `r ↦ 3r + (1 − 3^J)/2` is a bijection of `ZMod (2^m)`. -/
theorem stay_branch_bij (J m : ℕ) :
    Function.Bijective (fun r : ZMod (2 ^ m) =>
      (3 : ZMod (2 ^ m)) * r + ((((1 : ℤ) - 3 ^ J) / 2 : ℤ) : ZMod (2 ^ m))) := by
  have hu : IsUnit (3 : ZMod (2 ^ m)) := by
    have : Nat.Coprime 3 (2 ^ m) := Nat.Coprime.pow_right _ (by norm_num)
    exact_mod_cast (ZMod.unitOfCoprime 3 this).isUnit
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  exact hu.mul_left_cancel (add_right_cancel hab)

end CollatzConjecture.HaarStayLaw

open CollatzConjecture.HaarStayLaw in
#print axioms haar_hold_count_agree
open CollatzConjecture.HaarStayLaw in
#print axioms stay_law_mix
open CollatzConjecture.HaarStayLaw in
#print axioms branch_odd_odd
open CollatzConjecture.HaarStayLaw in
#print axioms stay_branch_bij
open CollatzConjecture.HaarStayLaw in
#print axioms stay_branch_formula
