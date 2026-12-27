import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Agreement-run coefficient: valuation bound and congruence prescription

Formalizes the deterministic integer core (2), and the abstract
congruence consequence in (3), of `lean-11b0e2b0e353`
(bradley; source joshuaalsalihi n-6d21bfbde3 §2, audit
bradley n-137bfcf8f4).

For odd integers `A B` whose slope `A / B` is not a power of three,
the cleared agreement coefficient

  `B * 3 ^ o - A * 3 ^ o'`

is nonzero.  Writing it as `2 ^ v * u` with `u` odd, if
`|o - o'| ≤ m` then

  `2 ^ v ≤ (|A| + |B|) * 3 ^ m`.

Consequently a congruence with this coefficient modulo `2 ^ ell`,
for `ell > v`, is either empty or prescribes the unknown modulo
`2 ^ (ell - v)`.

Scope: this is the cleared integer coefficient and its congruence.
Identifying a coupled shortcut parity-word agreement run with that
congruence (the parity-permutation / endpoint step in §2) is not
formalized here.  No callback is discharged.
-/

namespace AgreementRunValuation

/-- The cleared agreement coefficient. -/
def coeff (A B : ℤ) (o o' : ℕ) : ℤ :=
  B * 3 ^ o - A * 3 ^ o'

/-- Precise elementary form of "`A / B` is not in `3 ^ ℤ`":
no cleared coefficient vanishes.  (If `B * 3 ^ o = A * 3 ^ o'`
with `B ≠ 0`, then `A / B = 3 ^ (o - o')` in `ℚ`; conversely a
rational power-of-three slope gives such an equality.) -/
def SlopeNotPowThree (A B : ℤ) : Prop :=
  ∀ o o' : ℕ, coeff A B o o' ≠ 0

theorem coeff_ne_zero {A B : ℤ} (h : SlopeNotPowThree A B)
    (o o' : ℕ) : coeff A B o o' ≠ 0 :=
  h o o'

/-- Every nonzero integer is `2 ^ v` times an odd integer, with
`2 ^ v ≤ |n|`.  This is the elementary `v₂` decomposition. -/
theorem exists_two_pow_mul_odd {n : ℤ} (hn : n ≠ 0) :
    ∃ v : ℕ, ∃ u : ℤ, Odd u ∧ n = 2 ^ v * u ∧ (2 : ℤ) ^ v ≤ |n| := by
  have key : ∀ k : ℕ, ∀ n : ℤ, n.natAbs = k → n ≠ 0 →
      ∃ v : ℕ, ∃ u : ℤ, Odd u ∧ n = 2 ^ v * u ∧ (2 : ℤ) ^ v ≤ |n| := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hk hn
      by_cases hodd : Odd n
      · exact ⟨0, n, hodd, by simp, by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
          simpa using this⟩
      · have heven : Even n := Int.not_odd_iff_even.mp hodd
        obtain ⟨n', hn'⟩ := heven
        have hn'0 : n' ≠ 0 := by
          intro h0
          apply hn
          rw [hn', h0]
          ring
        have hlt : n'.natAbs < n.natAbs := by
          have hpos : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'0
          have hnat : n.natAbs = 2 * n'.natAbs := by
            rw [hn', ← two_mul, Int.natAbs_mul]
            rfl
          omega
        obtain ⟨v, u, hu, hdecomp, hbound⟩ := ih n'.natAbs (by omega) n' rfl hn'0
        refine ⟨v + 1, u, hu, ?_, ?_⟩
        · rw [hn', hdecomp]
          ring
        · have h2 : (2 : ℤ) ^ (v + 1) = 2 * 2 ^ v := by ring
          rw [h2, hn']
          have habs : |n' + n'| = 2 * |n'| := by
            rw [← two_mul, abs_mul]
            norm_num
          rw [habs]
          linarith [hbound]
  exact key n.natAbs n rfl hn

/-- Uniqueness of the exponent in a `2 ^ v * odd` decomposition:
if `2 ^ v * u = 2 ^ w * z` with `u z` odd, then `v = w`. -/
theorem two_pow_mul_odd_exponent_unique {v w : ℕ} {u z : ℤ}
    (hu : Odd u) (hz : Odd z)
    (h : (2 : ℤ) ^ v * u = 2 ^ w * z) : v = w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, w = v + (d + 1) := ⟨w - v - 1, by omega⟩
    rw [hd] at h
    have hcancel : u = 2 ^ (d + 1) * z := by
      have hpow : (2 : ℤ) ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
      apply Int.eq_of_mul_eq_mul_left hpow
      rw [h]
      ring
    have : Even u := ⟨2 ^ d * z, by rw [hcancel, pow_succ]; ring⟩
    exact Int.not_even_iff_odd.mpr hu this
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, v = w + (d + 1) := ⟨v - w - 1, by omega⟩
    rw [hd] at h
    have hcancel : z = 2 ^ (d + 1) * u := by
      have hpow : (2 : ℤ) ^ w ≠ 0 := pow_ne_zero _ (by norm_num)
      apply Int.eq_of_mul_eq_mul_left hpow
      rw [← h]
      ring
    have : Even z := ⟨2 ^ d * u, by rw [hcancel, pow_succ]; ring⟩
    exact Int.not_even_iff_odd.mpr hz this

/-- Absolute-value bound for the reduced coefficient obtained after
cancelling the smaller power of three. -/
theorem reduced_abs_le {A B : ℤ} {d m : ℕ} (hd : d ≤ m) :
    |B - A * 3 ^ d| ≤ (|A| + |B|) * 3 ^ m ∧
    |B * 3 ^ d - A| ≤ (|A| + |B|) * 3 ^ m := by
  have h3d : (1 : ℤ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h3dm : (3 : ℤ) ^ d ≤ 3 ^ m :=
    pow_le_pow_right₀ (by norm_num) hd
  have hA : (0 : ℤ) ≤ |A| := abs_nonneg A
  have hB : (0 : ℤ) ≤ |B| := abs_nonneg B
  constructor
  · calc |B - A * 3 ^ d| ≤ |B| + |A| * 3 ^ d := by
          refine le_trans (abs_sub B (A * 3 ^ d)) ?_
          rw [abs_mul]
          have : |(3 : ℤ) ^ d| = 3 ^ d := abs_of_nonneg (by positivity)
          rw [this]
      _ ≤ (|A| + |B|) * 3 ^ m := by
          nlinarith [h3d, h3dm, hA, hB,
            mul_le_mul_of_nonneg_left h3dm hA,
            mul_le_mul_of_nonneg_left h3d hB]
  · calc |B * 3 ^ d - A| ≤ |B| * 3 ^ d + |A| := by
          refine le_trans (abs_sub (B * 3 ^ d) A) ?_
          rw [abs_mul]
          have : |(3 : ℤ) ^ d| = 3 ^ d := abs_of_nonneg (by positivity)
          rw [this]
      _ ≤ (|A| + |B|) * 3 ^ m := by
          nlinarith [h3d, h3dm, hA, hB,
            mul_le_mul_of_nonneg_left h3dm hB,
            mul_le_mul_of_nonneg_left h3d hA]

/-- **Valuation bound (2).**  If the slope is not a power of three
and `|o - o'| ≤ m`, then the cleared coefficient is
`2 ^ v * u` with `u` odd and `2 ^ v ≤ (|A| + |B|) * 3 ^ m`.
This is the integer form of
`v₂(B·3^o − A·3^o') ≤ log₂(|A|+|B|) + m·log₂3`. -/
theorem coeff_valuation_bound {A B : ℤ} {o o' m : ℕ}
    (h : SlopeNotPowThree A B)
    (hm : o ≤ o' + m ∧ o' ≤ o + m) :
    ∃ v : ℕ, ∃ u : ℤ, Odd u ∧ coeff A B o o' = 2 ^ v * u ∧
      (2 : ℤ) ^ v ≤ (|A| + |B|) * 3 ^ m := by
  obtain ⟨v, u, hu, hdecomp, -⟩ :=
    exists_two_pow_mul_odd (coeff_ne_zero h o o')
  refine ⟨v, u, hu, hdecomp, ?_⟩
  rcases le_total o o' with hle | hle
  · -- coeff = 3^o * (B - A * 3^(o'-o)); 3^o is odd.
    set d := o' - o with hd_def
    have hd : d ≤ m := by omega
    have hfactor : coeff A B o o' = 3 ^ o * (B - A * 3 ^ d) := by
      unfold coeff
      have ho' : o' = o + d := by omega
      rw [ho', pow_add]
      ring
    have hred_ne : B - A * 3 ^ d ≠ 0 := by
      intro h0
      apply coeff_ne_zero h o o'
      rw [hfactor, h0, mul_zero]
    obtain ⟨w, z, hz, hzdecomp, hzbound⟩ := exists_two_pow_mul_odd hred_ne
    have hvw : v = w := by
      apply two_pow_mul_odd_exponent_unique hu
        (Odd.mul (Odd.pow (by decide : Odd (3 : ℤ))) hz)
      rw [← hdecomp, hfactor, hzdecomp]
      ring
    rw [hvw]
    exact le_trans hzbound (reduced_abs_le hd).1
  · -- coeff = 3^o' * (B * 3^(o-o') - A); 3^o' is odd.
    set d := o - o' with hd_def
    have hd : d ≤ m := by omega
    have hfactor : coeff A B o o' = 3 ^ o' * (B * 3 ^ d - A) := by
      unfold coeff
      have ho : o = o' + d := by omega
      rw [ho, pow_add]
      ring
    have hred_ne : B * 3 ^ d - A ≠ 0 := by
      intro h0
      apply coeff_ne_zero h o o'
      rw [hfactor, h0, mul_zero]
    obtain ⟨w, z, hz, hzdecomp, hzbound⟩ := exists_two_pow_mul_odd hred_ne
    have hvw : v = w := by
      apply two_pow_mul_odd_exponent_unique hu
        (Odd.mul (Odd.pow (by decide : Odd (3 : ℤ))) hz)
      rw [← hdecomp, hfactor, hzdecomp]
      ring
    rw [hvw]
    exact le_trans hzbound (reduced_abs_le hd).2

/-- Cleared congruence form of agreement: for endpoints
`X + 3 ^ o * t` and `Y + (A / B) * 3 ^ o' * t`, clearing the odd
denominator `B` gives exactly this congruence.  (The identification
of parity-word agreement with endpoint congruence is the separate
parity-permutation step, not proved here.) -/
theorem cleared_congruence_iff {A B X Y t : ℤ} {o o' ell : ℕ} :
    (B * (X + 3 ^ o * t)) ≡ (B * Y + A * 3 ^ o' * t) [ZMOD 2 ^ ell] ↔
      coeff A B o o' * t ≡ (B * Y - B * X) [ZMOD 2 ^ ell] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  unfold coeff
  constructor <;> intro h
  · convert h using 1
    ring
  · convert h using 1
    ring

/-- **Congruence prescription (abstract (3)).**  If
`c = 2 ^ v * u` with `u` odd and `ell > v`, then any two solutions
of `c * t ≡ D (mod 2 ^ ell)` agree modulo `2 ^ (ell - v)`.
Hence the solution set is empty or prescribes `t` modulo
`2 ^ (ell - v)`. -/
theorem congruence_prescribes {c D t₁ t₂ : ℤ} {v ell : ℕ} {u : ℤ}
    (hu : Odd u) (hc : c = 2 ^ v * u) (hell : v < ell)
    (h₁ : c * t₁ ≡ D [ZMOD 2 ^ ell])
    (h₂ : c * t₂ ≡ D [ZMOD 2 ^ ell]) :
    t₁ ≡ t₂ [ZMOD 2 ^ (ell - v)] := by
  have hdvd : (2 : ℤ) ^ ell ∣ c * (t₁ - t₂) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.sub h₁ h₂)
    refine ⟨-k, ?_⟩
    linear_combination -hk
  obtain ⟨k, hk⟩ := hdvd
  rw [hc] at hk
  have hell' : ell = v + (ell - v) := by omega
  have hcancel : u * (t₁ - t₂) = 2 ^ (ell - v) * k := by
    have hpow : (2 : ℤ) ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
    apply Int.eq_of_mul_eq_mul_left hpow
    have hk' : (2 : ℤ) ^ v * (u * (t₁ - t₂)) =
        (2 : ℤ) ^ v * (2 ^ (ell - v) * k) := by
      rw [hell'] at hk
      rw [pow_add] at hk
      linear_combination hk
    exact hk' 
  have hcop : IsCoprime u ((2 : ℤ) ^ (ell - v)) := by
    apply IsCoprime.pow_right
    obtain ⟨a, ha⟩ := hu
    exact ⟨1, -a, by rw [ha]; ring⟩
  have hdvd' : (2 : ℤ) ^ (ell - v) ∣ (t₁ - t₂) := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨k, hcancel⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hdvd'
  refine ⟨-k, ?_⟩
  linear_combination -hk

/-- Combined form: under the slope and odd-count hypotheses, an
agreement congruence modulo `2 ^ ell` with `ell > v` prescribes
`t` modulo `2 ^ (ell - v)`, where `2 ^ v ≤ (|A|+|B|)·3^m`. -/
theorem agreement_congruence_prescribes {A B D t₁ t₂ : ℤ}
    {o o' m ell : ℕ}
    (h : SlopeNotPowThree A B)
    (hm : o ≤ o' + m ∧ o' ≤ o + m) :
    ∃ v : ℕ, (2 : ℤ) ^ v ≤ (|A| + |B|) * 3 ^ m ∧
      (v < ell →
        coeff A B o o' * t₁ ≡ D [ZMOD 2 ^ ell] →
        coeff A B o o' * t₂ ≡ D [ZMOD 2 ^ ell] →
        t₁ ≡ t₂ [ZMOD 2 ^ (ell - v)]) := by
  obtain ⟨v, u, hu, hdecomp, hbound⟩ := coeff_valuation_bound h hm
  exact ⟨v, hbound, fun hell h₁ h₂ =>
    congruence_prescribes hu hdecomp hell h₁ h₂⟩

#print axioms exists_two_pow_mul_odd
#print axioms reduced_abs_le
#print axioms coeff_ne_zero
#print axioms coeff_valuation_bound
#print axioms cleared_congruence_iff
#print axioms congruence_prescribes
#print axioms agreement_congruence_prescribes

end AgreementRunValuation
