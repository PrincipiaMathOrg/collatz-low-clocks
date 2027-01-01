import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Top-trit cycling and dangerous-cover digit coincidence (abstract core)

Formalizes jackrichardson's note `n-5643ab2bd8`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

The 3-adic data enter as explicit hypotheses, exactly as in the note:

* `F : ℤ → ℤ` is a 3-adic isometry in divisibility form
  (`3^k ∣ F x - F y ↔ 3^k ∣ x - y`), centres
  `r j = F j + 3^(L + 2Pj - 23) * u j` with `u s` a 3-adic unit;
* `Ψ : ℤ → ℤ` satisfies the log-series congruence
  `Ψ (δ + 3^(m-1)) ≡ Ψ δ + 2 * 3^(m-1) [ZMOD 3^m]`
  (the note derives this from `Ψ δ = log(1+2w')/log γ`,
  `δ = log(1+w')/log γ`, `v₃ w' = v₃ (log γ) = 156`).

Results: (1) if `s < b` and the dangerous ball covers,
`3^(L+2Ps) ∣ r s - (r b - 1)`, then `s - σ_b` (where `F σ_b = F b - 1`)
has exact 3-adic valuation `L + 2Ps - 23`, stated as divisibility by
`3^(L+2Ps-23)` but not by `3^(L+2Ps-22)`; hence, writing the exact
valuations of `s - σ` and `σ - σ_b` as `L + A` and `L + B`, either both
`A, B ≥ 2Ps - 23` (zero runs) or `A = B < 2Ps - 23` with cancellation:
the zero-run/cancellation coincidence length is `2Ps - 23`.
(2) The representatives of `δ, δ + 3^(m-1), δ + 2·3^(m-1)` modulo `3^m`
have fixed lower trits and top trits cycling by `+1`, while those of
`Ψ` cycle by `+2`; among the three, both comparisons
`rep δ < rep (Ψ δ)` and `rep δ > rep (Ψ δ)` occur, with `δ` fixed
modulo `3^(m-1)`.  So no precision below `m` trits decides the
comparison.

Connection to Collatz: this quantifies the (RC) obstruction for
adjacent-licence coupling on the row-314 route
(`Row314Ray40ThreeGates.open_steps_iff` at
`Row314ResidualBuyerRank.rank`, toward `noDivergentOrbit` and
`noNontrivialCycle`): (RC) via the canonical pair would force a digit
coincidence of length `2Ps - 23`, and the sigma/tau comparison is a
top-trit question at precision `L`.  Remaining explicit links:
identification of `F`, `r j`, `σ`, `τ`, `Ψ` with the actual licence
centres and 3-adic logarithms (including deriving the `Ψ` congruence
from `v₃ w' = v₃ (log γ) = 156`), the actual comparison, dangerous-ball
covering, (RC) itself, any licence/edge/rank transfer to
`B = 82 + 288h`, both row-314 callbacks, and ChartAsk.  Neither
callback is discharged and Collatz is not proved.
-/

namespace TopTritCycling

/-- Divisibility by a higher power of `3` implies divisibility by a
lower one. -/
theorem dvd_pow_of_le {x : ℤ} {a b : ℕ} (hab : a ≤ b)
    (h : (3 : ℤ) ^ b ∣ x) : (3 : ℤ) ^ a ∣ x :=
  dvd_trans (pow_dvd_pow 3 hab) h

/-- Dangerous covering forces exact valuation `L + 2Ps - 23`:
if `s < b`, `u s` is not divisible by `3`, and
`3^(L+2Ps) ∣ r s - (r b - 1)` for centres
`r j = F j + 3^(L+2Pj-23) * u j`, then `s - σ_b`, where
`F σ_b = F b - 1` and `F` is a 3-adic isometry, is divisible by
`3^(L+2Ps-23)` but not by `3^(L+2Ps-22)`. -/
theorem covering_exact_valuation {F : ℤ → ℤ} {u : ℕ → ℤ} {σb : ℤ}
    {L P s b : ℕ} (hL : 23 ≤ L) (hP : 1 ≤ P) (hsb : s < b)
    (hu : ¬ (3 : ℤ) ∣ u s)
    (hiso : ∀ x y : ℤ, ∀ k : ℕ, (3 : ℤ) ^ k ∣ F x - F y ↔ (3 : ℤ) ^ k ∣ x - y)
    (hσb : F σb = F b - 1)
    (hcover : (3 : ℤ) ^ (L + 2 * P * s) ∣
      (F s + (3 : ℤ) ^ (L + 2 * P * s - 23) * u s) -
        ((F b + (3 : ℤ) ^ (L + 2 * P * b - 23) * u b) - 1)) :
    (3 : ℤ) ^ (L + 2 * P * s - 23) ∣ (s : ℤ) - σb ∧
      ¬ (3 : ℤ) ^ (L + 2 * P * s - 22) ∣ (s : ℤ) - σb := by
  set N := L + 2 * P * s - 23 with hN
  have hN23 : L + 2 * P * s = N + 23 := by omega
  have hN1 : L + 2 * P * s - 22 = N + 1 := by omega
  -- The `b`-centre correction is divisible by `3^(N+1)`:
  -- `L + 2Pb - 23 ≥ N + 2` since `b ≥ s + 1` and `P ≥ 1`.
  have hbexp : N + 1 ≤ L + 2 * P * b - 23 := by
    have h1 : 2 * P * (s + 1) ≤ 2 * P * b :=
      Nat.mul_le_mul_left _ hsb
    have h2 : 2 * P * (s + 1) = 2 * P * s + 2 * P := by ring
    omega
  have hbdvd : (3 : ℤ) ^ (N + 1) ∣ (3 : ℤ) ^ (L + 2 * P * b - 23) * u b :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 hbexp) _
  -- Covering expression, divisible by `3^(N+1)`.
  have hcov1 : (3 : ℤ) ^ (N + 1) ∣
      (F s - (F b - 1)) + (3 : ℤ) ^ N * u s -
        (3 : ℤ) ^ (L + 2 * P * b - 23) * u b := by
    have h := dvd_pow_of_le (a := N + 1) (by omega) hcover
    convert h using 1
    ring
  -- Hence `F s - (F b - 1)` is divisible by `3^N`.
  have hdvdN : (3 : ℤ) ^ N ∣ F s - (F b - 1) := by
    have h1 : (3 : ℤ) ^ N ∣
        ((F s - (F b - 1)) + (3 : ℤ) ^ N * u s -
          (3 : ℤ) ^ (L + 2 * P * b - 23) * u b) :=
      dvd_pow_of_le (Nat.le_succ N) hcov1
    have h2 : (3 : ℤ) ^ N ∣ (3 : ℤ) ^ N * u s := dvd_mul_right _ _
    have h3 : (3 : ℤ) ^ N ∣ (3 : ℤ) ^ (L + 2 * P * b - 23) * u b :=
      dvd_pow_of_le (Nat.le_succ N) hbdvd
    have h4 := dvd_sub (dvd_add h1 h3) h2
    convert h4 using 1
    ring
  -- But not by `3^(N+1)`, else `3 ∣ u s`.
  have hndvd : ¬ (3 : ℤ) ^ (N + 1) ∣ F s - (F b - 1) := by
    intro h
    have h1 : (3 : ℤ) ^ (N + 1) ∣ (3 : ℤ) ^ N * u s := by
      have h2 := dvd_sub (dvd_add hcov1 hbdvd) h
      convert h2 using 1
      ring
    obtain ⟨k, hk⟩ := h1
    apply hu
    refine ⟨k, ?_⟩
    have h3 : (3 : ℤ) ^ N * u s = (3 : ℤ) ^ N * (3 * k) := by
      rw [hk, pow_succ]
      ring
    exact mul_left_cancel₀ (pow_ne_zero N (by norm_num)) h3
  -- Transfer through the isometry `F`.
  constructor
  · exact (hiso (s : ℤ) σb N).mp (by rw [hσb]; exact hdvdN)
  · rw [hN1]
    intro h
    apply hndvd
    have h1 := (hiso (s : ℤ) σb (N + 1)).mpr h
    rwa [hσb] at h1

/-- Zero-run/cancellation dichotomy: if `x`, `y` have exact valuations
`L + A`, `L + B` and `x + y` has exact valuation `L + N`, then either
`N ≤ A` and `N ≤ B`, or `A = B < N` (cancellation). -/
theorem coincidence_dichotomy {x y : ℤ} {L A B N : ℕ}
    (hx : (3 : ℤ) ^ (L + A) ∣ x) (hx' : ¬ (3 : ℤ) ^ (L + A + 1) ∣ x)
    (hy : (3 : ℤ) ^ (L + B) ∣ y) (hy' : ¬ (3 : ℤ) ^ (L + B + 1) ∣ y)
    (hsum : (3 : ℤ) ^ (L + N) ∣ x + y)
    (_hsum' : ¬ (3 : ℤ) ^ (L + N + 1) ∣ x + y) :
    (N ≤ A ∧ N ≤ B) ∨ (A = B ∧ A < N) := by
  rcases lt_trichotomy A B with h | h | h
  · by_cases hN : N ≤ A
    · exact Or.inl ⟨hN, le_trans hN h.le⟩
    · exfalso
      apply hx'
      have h1 : (3 : ℤ) ^ (L + A + 1) ∣ x + y :=
        dvd_pow_of_le (by omega) hsum
      have h2 : (3 : ℤ) ^ (L + A + 1) ∣ y :=
        dvd_pow_of_le (by omega) hy
      have h3 := dvd_sub h1 h2
      rwa [add_sub_cancel_right] at h3
  · by_cases hN : N ≤ A
    · exact Or.inl ⟨hN, h ▸ hN⟩
    · exact Or.inr ⟨h, by omega⟩
  · by_cases hN : N ≤ B
    · exact Or.inl ⟨le_trans hN h.le, hN⟩
    · exfalso
      apply hy'
      have h1 : (3 : ℤ) ^ (L + B + 1) ∣ x + y :=
        dvd_pow_of_le (by omega) hsum
      have h2 : (3 : ℤ) ^ (L + B + 1) ∣ x :=
        dvd_pow_of_le (by omega) hx
      have h3 := dvd_sub h1 h2
      rwa [add_sub_cancel_left] at h3

/-- Representative of `x` modulo `3^m`, in `[0, 3^m)`. -/
def rep (m : ℕ) (x : ℤ) : ℤ := x % (3 : ℤ) ^ m

/-- Decomposition of a representative into lower trits and top trit,
and the effect of shifting by `3^(m-1)` and `2 * 3^(m-1)`: lower
trits fixed, top trit cycles by `+1` resp. `+2` modulo `3`. -/
theorem rep_decomp_shift {m : ℕ} (hm : 1 ≤ m) (x : ℤ) :
    ∃ low : ℤ, ∃ t : ℕ,
      0 ≤ low ∧ low < (3 : ℤ) ^ (m - 1) ∧ t < 3 ∧
      rep m x = low + t * (3 : ℤ) ^ (m - 1) ∧
      rep m (x + (3 : ℤ) ^ (m - 1)) =
        low + ((t + 1) % 3 : ℕ) * (3 : ℤ) ^ (m - 1) ∧
      rep m (x + 2 * (3 : ℤ) ^ (m - 1)) =
        low + ((t + 2) % 3 : ℕ) * (3 : ℤ) ^ (m - 1) := by
  set h : ℤ := (3 : ℤ) ^ (m - 1) with hh
  have hhpos : 0 < h := by positivity
  have hM : (3 : ℤ) ^ m = 3 * h := by
    rw [hh, ← pow_succ']
    congr 1
    omega
  set r := rep m x with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have hrM : r < 3 * h := by
    rw [hr, rep, hM]
    exact Int.emod_lt_of_pos _ (by positivity)
  have htlt : r / h < 3 := Int.ediv_lt_of_lt_mul hhpos hrM
  have ht0 : 0 ≤ r / h := Int.ediv_nonneg hr0 hhpos.le
  set t : ℕ := (r / h).toNat with ht
  have hteq : (t : ℤ) = r / h := Int.toNat_of_nonneg ht0
  have ht3 : t < 3 := by omega
  have hlow0 : 0 ≤ r % h := Int.emod_nonneg _ (ne_of_gt hhpos)
  have hlowlt : r % h < h := Int.emod_lt_of_pos _ hhpos
  have hdecomp : r = r % h + t * h := by
    have h1 : r % h + h * (r / h) = r := Int.emod_add_mul_ediv r h
    rw [← hteq] at h1
    linarith [h1]
  -- Shifting by `k * h` cycles the top trit by `k` modulo `3`.
  have hshift : ∀ k : ℕ, rep m (x + k * h) =
      r % h + ((t + k) % 3 : ℕ) * h := by
    intro k
    have h1 : rep m (x + k * h) = (r + k * h) % (3 * h) := by
      have hmod : x + k * h ≡ r + k * h [ZMOD 3 * h] := by
        have hx : x ≡ r [ZMOD 3 * h] := by
          rw [hr, rep, hM]
          exact (Int.mod_modEq x (3 * h)).symm
        exact Int.ModEq.add_right _ hx
      rw [rep, hM]
      exact hmod
    rw [h1]
    conv_lhs => rw [hdecomp]
    have h2 : r % h + t * h + k * h =
        (r % h + ((t + k) % 3 : ℕ) * h) + (3 * h) * ((t + k) / 3 : ℕ) := by
      have h3 : t + k = 3 * ((t + k) / 3) + (t + k) % 3 :=
        (Nat.div_add_mod (t + k) 3).symm
      have h5 : (t : ℤ) + (k : ℤ) =
          3 * ((t + k) / 3 : ℕ) + ((t + k) % 3 : ℕ) := by
        exact_mod_cast h3
      linear_combination h * h5
    rw [h2, Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt
    · have : (0 : ℤ) ≤ ((t + k) % 3 : ℕ) * h := by positivity
      linarith
    · have h5 : ((t + k) % 3 : ℕ) ≤ 2 := by
        have := Nat.mod_lt (t + k) (by norm_num : 0 < 3)
        omega
      have h6 : (((t + k) % 3 : ℕ) : ℤ) * h ≤ 2 * h := by
        apply mul_le_mul_of_nonneg_right _ hhpos.le
        exact_mod_cast h5
      linarith
  refine ⟨r % h, t, hlow0, hlowlt, ht3, hdecomp, ?_, ?_⟩
  · have := hshift 1
    simpa using this
  · have := hshift 2
    simpa using this

/-- Top-trit cycling: given the `Ψ` congruence
`Ψ (δ + 3^(m-1)) ≡ Ψ δ + 2 * 3^(m-1) [ZMOD 3^m]`, among
`δ, δ + 3^(m-1), δ + 2 * 3^(m-1)` — all congruent modulo `3^(m-1)` —
both representative comparisons against `Ψ` occur.  Hence precision
below `m` trits cannot decide the comparison. -/
theorem top_trit_both_comparisons {Ψ : ℤ → ℤ} {m : ℕ} (hm : 2 ≤ m)
    (hΨ : ∀ δ : ℤ, Ψ (δ + (3 : ℤ) ^ (m - 1)) ≡
      Ψ δ + 2 * (3 : ℤ) ^ (m - 1) [ZMOD (3 : ℤ) ^ m])
    (δ : ℤ) :
    (rep m δ < rep m (Ψ δ) ∨
      rep m (δ + (3 : ℤ) ^ (m - 1)) < rep m (Ψ (δ + (3 : ℤ) ^ (m - 1))) ∨
      rep m (δ + 2 * (3 : ℤ) ^ (m - 1)) <
        rep m (Ψ (δ + 2 * (3 : ℤ) ^ (m - 1)))) ∧
    (rep m δ > rep m (Ψ δ) ∨
      rep m (δ + (3 : ℤ) ^ (m - 1)) > rep m (Ψ (δ + (3 : ℤ) ^ (m - 1))) ∨
      rep m (δ + 2 * (3 : ℤ) ^ (m - 1)) >
        rep m (Ψ (δ + 2 * (3 : ℤ) ^ (m - 1)))) := by
  set h : ℤ := (3 : ℤ) ^ (m - 1) with hh
  have hhpos : 0 < h := by positivity
  obtain ⟨low, t, hlow0, hlowlt, ht3, hs0, hs1, hs2⟩ :=
    rep_decomp_shift (m := m) (by omega) δ
  obtain ⟨low', t', hlow'0, hlow'lt, ht'3, hb0, hb1, hb2⟩ :=
    rep_decomp_shift (m := m) (by omega) (Ψ δ)
  simp only [← hh] at hs1 hs2 hb1 hb2 hlowlt hlow'lt
  -- `Ψ (δ + h)` has the representative of `Ψ δ + 2h`;
  -- `Ψ (δ + 2h)` that of `Ψ δ + h` (since `4h ≡ h [ZMOD 3h]`).
  have hΨ1 : rep m (Ψ (δ + h)) = low' + ((t' + 2) % 3 : ℕ) * h := by
    have h1 : rep m (Ψ (δ + h)) = rep m (Ψ δ + 2 * h) := hΨ δ
    rw [h1, hb2]
  have hΨ2 : rep m (Ψ (δ + 2 * h)) = low' + ((t' + 1) % 3 : ℕ) * h := by
    have h1 : Ψ (δ + 2 * h) ≡ Ψ δ + 4 * h [ZMOD (3 : ℤ) ^ m] := by
      have e1 : δ + 2 * h = (δ + h) + h := by ring
      rw [e1]
      exact (hΨ (δ + h)).trans (Int.ModEq.add_right _ (hΨ δ)) |>.trans
        (by ring_nf; exact Int.ModEq.refl _)
    have h2 : rep m (Ψ (δ + 2 * h)) = rep m (Ψ δ + 4 * h) := h1
    have h3 : rep m (Ψ δ + 4 * h) = rep m (Ψ δ + h) := by
      have hM : (3 : ℤ) ^ m = 3 * h := by
        rw [hh, ← pow_succ']
        congr 1
        omega
      rw [rep, rep, hM]
      have e : Ψ δ + 4 * h = (Ψ δ + h) + (3 * h) * 1 := by ring
      rw [e, Int.add_mul_emod_self_left]
    rw [h2, h3, hb1]
  rw [hs0, hs1, hs2, hb0, hΨ1, hΨ2]
  interval_cases t <;> interval_cases t' <;> norm_num <;> omega

#print axioms covering_exact_valuation
#print axioms coincidence_dichotomy
#print axioms rep_decomp_shift
#print axioms top_trit_both_comparisons

end TopTritCycling
