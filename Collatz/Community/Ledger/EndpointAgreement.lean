import Mathlib
import Collatz.Community.Ledger.AgreementRunValuation

/-!
# Endpoint identification for agreement runs (item (1) of lean-11b0e2b0e353)

Residue-level form of item (1), as the delegate goal allows
("formalize with residues mod 2^(i+ell) if easier").  Items (2) and
the abstract congruence core of (3) are already landed in
`AgreementRunValuation.lean` (note n-73ab3f6fd0); the slope bridge
`SlopeNotPowThree A B ↔ A / B ∉ 3 ^ ℤ` is in `SlopeBridge.lean`.

Here the fixed prefix of depth `i` is abstracted into its endpoints:
the first endpoint is the integer `X + 3 ^ o * t`, and the second
endpoint `Y + (A / B) * 3 ^ o' * t` (a 2-adic integer, `B` odd) is
represented by an integer `v` with

  `B * v ≡ D + A * 3 ^ o' * t  [ZMOD 2 ^ ell]`,

where `D` represents `B * Y` modulo `2 ^ ell`.  Such a representative
always exists (`exists_mul_modEq_of_odd`), and its parity word of
length `ell` is the second endpoint's, because parity agreement of
length `ell` is exactly congruence modulo `2 ^ ell`
(`parityAgree_iff_modEq`).  The main theorem
`agreement_iff_coeff` then says the next `ell` parities agree iff

  `coeff A B o o' * t ≡ D - B * X  [ZMOD 2 ^ ell]`,

i.e. iff `(3 ^ o - (A / B) * 3 ^ o') * t ≡ Y - X (mod 2 ^ ell)` after
clearing the odd denominator `B`.  Composing with the landed
prescription gives `agreement_prescribes_parities`: agreement of
length `ell > v` prescribes the next `ell - v` parities of `t`,
with `2 ^ v ≤ (|A| + |B|) * 3 ^ m`.

Scope: the 2-adic construction of `Y` and `D` from `rho * x + beta`
and the prefix words is abstracted as above; no callback is
discharged and Collatz is not proved.
-/

namespace AgreementRunValuation

/-- The shortcut Collatz step on integers. -/
def shortcutStep (n : ℤ) : ℤ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The next `ell` parities of `u` and `v` under the shortcut step
agree. -/
abbrev ParityAgree (ell : ℕ) (u v : ℤ) : Prop :=
  ∀ j : ℕ, j < ell →
    (Even (shortcutStep^[j] u) ↔ Even (shortcutStep^[j] v))

theorem two_mul_shortcutStep_of_even {n : ℤ} (h : Even n) :
    2 * shortcutStep n = n := by
  have h' := h
  obtain ⟨k, hk⟩ := h
  unfold shortcutStep
  rw [if_pos h']
  omega

theorem two_mul_shortcutStep_of_not_even {n : ℤ} (h : ¬ Even n) :
    2 * shortcutStep n = 3 * n + 1 := by
  obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp h
  unfold shortcutStep
  rw [if_neg h]
  omega

theorem modEq_of_dvd_sub {a b n : ℤ} (h : n ∣ a - b) :
    a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linear_combination -hk⟩

theorem dvd_sub_of_modEq {a b n : ℤ} (h : a ≡ b [ZMOD n]) :
    n ∣ a - b := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linear_combination -hk⟩

theorem parityAgree_succ_iff {ell : ℕ} {u v : ℤ} :
    ParityAgree (ell + 1) u v ↔
      (Even u ↔ Even v) ∧ ParityAgree ell (shortcutStep u) (shortcutStep v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 (by omega)
    · intro j hj
      have hj1 := h (j + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using hj1
  · rintro ⟨h0, h⟩ j hj
    rcases j with _ | j
    · simpa using h0
    · have hj1 := h j (by omega)
      simpa only [Function.iterate_succ_apply] using hj1

/-- One step of the endpoint identification: same first parity and
congruent images modulo `2 ^ ell` iff congruent modulo
`2 ^ (ell + 1)`.  The odd case uses that `3` is coprime to
`2 ^ (ell + 1)`. -/
theorem parity_and_step_modEq_iff {ell : ℕ} {u v : ℤ} :
    ((Even u ↔ Even v) ∧
      shortcutStep u ≡ shortcutStep v [ZMOD (2 : ℤ) ^ ell]) ↔
      u ≡ v [ZMOD (2 : ℤ) ^ (ell + 1)] := by
  constructor
  · rintro ⟨hpar, hT⟩
    obtain ⟨k, hk⟩ := dvd_sub_of_modEq hT
    by_cases hu : Even u
    · have hv : Even v := hpar.mp hu
      have h1 := two_mul_shortcutStep_of_even hu
      have h2 := two_mul_shortcutStep_of_even hv
      apply modEq_of_dvd_sub
      exact ⟨k, by rw [pow_succ]; linear_combination 2 * hk - h1 + h2⟩
    · have hv : ¬ Even v := fun hv => hu (hpar.mpr hv)
      have h1 := two_mul_shortcutStep_of_not_even hu
      have h2 := two_mul_shortcutStep_of_not_even hv
      have hdvd : (2 : ℤ) ^ (ell + 1) ∣ 3 * (u - v) :=
        ⟨k, by rw [pow_succ]; linear_combination 2 * hk - h1 + h2⟩
      have hcop : IsCoprime ((2 : ℤ) ^ (ell + 1)) 3 :=
        IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
      exact modEq_of_dvd_sub (hcop.dvd_of_dvd_mul_left hdvd)
  · intro h
    obtain ⟨k, hk⟩ := dvd_sub_of_modEq h
    have hk' : u - v = 2 * ((2 : ℤ) ^ ell * k) := by
      rw [hk, pow_succ]; ring
    have hpar : Even u ↔ Even v := by
      have h2dvd : (2 : ℤ) ∣ u - v := ⟨(2 : ℤ) ^ ell * k, hk'⟩
      obtain ⟨m, hm⟩ := h2dvd
      constructor
      · intro hu
        obtain ⟨a, ha⟩ := hu
        exact ⟨a - m, by omega⟩
      · intro hv
        obtain ⟨a, ha⟩ := hv
        exact ⟨a + m, by omega⟩
    refine ⟨hpar, ?_⟩
    apply modEq_of_dvd_sub
    by_cases hu : Even u
    · have hv : Even v := hpar.mp hu
      have h1 := two_mul_shortcutStep_of_even hu
      have h2 := two_mul_shortcutStep_of_even hv
      refine ⟨k, ?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination h1 - h2 + hk'
    · have hv : ¬ Even v := fun hv => hu (hpar.mpr hv)
      have h1 := two_mul_shortcutStep_of_not_even hu
      have h2 := two_mul_shortcutStep_of_not_even hv
      refine ⟨3 * k, ?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination h1 - h2 + 3 * hk'

/-- **Parity word = residue.**  The next `ell` shortcut parities of
`u` and `v` agree iff `u ≡ v (mod 2 ^ ell)`. -/
theorem parityAgree_iff_modEq (ell : ℕ) (u v : ℤ) :
    ParityAgree ell u v ↔ u ≡ v [ZMOD (2 : ℤ) ^ ell] := by
  induction ell generalizing u v with
  | zero =>
      constructor
      · intro _
        exact modEq_of_dvd_sub ⟨u - v, by simp⟩
      · intro _ j hj
        exact absurd hj (by omega)
  | succ ell ih =>
      rw [parityAgree_succ_iff, ih, parity_and_step_modEq_iff]

theorem isCoprime_two_pow_of_odd {B : ℤ} (hB : Odd B) (ell : ℕ) :
    IsCoprime B ((2 : ℤ) ^ ell) := by
  obtain ⟨a, ha⟩ := hB
  have h2 : IsCoprime B 2 := ⟨1, -a, by rw [ha]; ring⟩
  exact h2.pow_right

/-- A representative of the second endpoint always exists: for odd
`B`, every residue `D` modulo `2 ^ ell` is `B * v` for some integer
`v`. -/
theorem exists_mul_modEq_of_odd {B D : ℤ} {ell : ℕ} (hB : Odd B) :
    ∃ v : ℤ, B * v ≡ D [ZMOD (2 : ℤ) ^ ell] := by
  obtain ⟨p, q, hpq⟩ := isCoprime_two_pow_of_odd hB ell
  refine ⟨p * D, ?_⟩
  apply modEq_of_dvd_sub
  exact ⟨-q * D, by linear_combination D * hpq⟩

/-- Clearing the odd denominator `B` does not change congruence
modulo `2 ^ ell`. -/
theorem mul_modEq_iff_of_odd {B u v : ℤ} {ell : ℕ} (hB : Odd B) :
    B * u ≡ B * v [ZMOD (2 : ℤ) ^ ell] ↔ u ≡ v [ZMOD (2 : ℤ) ^ ell] := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := dvd_sub_of_modEq h
    have hdvd : (2 : ℤ) ^ ell ∣ B * (u - v) :=
      ⟨k, by linear_combination hk⟩
    have hcop : IsCoprime ((2 : ℤ) ^ ell) B :=
      (isCoprime_two_pow_of_odd hB ell).symm
    exact modEq_of_dvd_sub (hcop.dvd_of_dvd_mul_left hdvd)
  · intro h
    exact h.mul_left B

/-- **Endpoint identification (item (1), residue form).**  With `v`
representing the second endpoint `Y + (A / B) * 3 ^ o' * t` in the
sense `B * v ≡ D + A * 3 ^ o' * t (mod 2 ^ ell)`, `D` representing
`B * Y`, the next `ell` parities of the two endpoints agree iff
`coeff A B o o' * t ≡ D - B * X (mod 2 ^ ell)`. -/
theorem agreement_iff_coeff {A B X D t v : ℤ} {o o' ell : ℕ}
    (hB : Odd B)
    (hv : B * v ≡ D + A * 3 ^ o' * t [ZMOD (2 : ℤ) ^ ell]) :
    ParityAgree ell (X + 3 ^ o * t) v ↔
      coeff A B o o' * t ≡ D - B * X [ZMOD (2 : ℤ) ^ ell] := by
  rw [parityAgree_iff_modEq]
  constructor
  · intro h
    have h2 : B * (X + 3 ^ o * t) ≡ D + A * 3 ^ o' * t
        [ZMOD (2 : ℤ) ^ ell] := (h.mul_left B).trans hv
    apply modEq_of_dvd_sub
    obtain ⟨k, hk⟩ := dvd_sub_of_modEq h2
    exact ⟨k, by unfold coeff; linear_combination hk⟩
  · intro h
    have h2 : B * (X + 3 ^ o * t) ≡ D + A * 3 ^ o' * t
        [ZMOD (2 : ℤ) ^ ell] := by
      apply modEq_of_dvd_sub
      obtain ⟨k, hk⟩ := dvd_sub_of_modEq h
      exact ⟨k, by unfold coeff at hk; linear_combination hk⟩
    have h3 : B * (X + 3 ^ o * t) ≡ B * v [ZMOD (2 : ℤ) ^ ell] :=
      h2.trans hv.symm
    exact (mul_modEq_iff_of_odd hB).mp h3

/-- **Agreement prescribes parities (item (3), composed).**  Under
the slope and odd-count hypotheses, agreement of length `ell > v`
for two parameters `t₁ t₂` (same endpoints data) forces their next
`ell - v` parities to agree, where
`2 ^ v ≤ (|A| + |B|) * 3 ^ m`. -/
theorem agreement_prescribes_parities {A B X D t₁ t₂ v₁ v₂ : ℤ}
    {o o' m ell : ℕ}
    (hB : Odd B) (hSlope : SlopeNotPowThree A B)
    (hm : o ≤ o' + m ∧ o' ≤ o + m)
    (hv₁ : B * v₁ ≡ D + A * 3 ^ o' * t₁ [ZMOD (2 : ℤ) ^ ell])
    (hv₂ : B * v₂ ≡ D + A * 3 ^ o' * t₂ [ZMOD (2 : ℤ) ^ ell]) :
    ∃ v : ℕ, (2 : ℤ) ^ v ≤ (|A| + |B|) * 3 ^ m ∧
      (v < ell →
        ParityAgree ell (X + 3 ^ o * t₁) v₁ →
        ParityAgree ell (X + 3 ^ o * t₂) v₂ →
        ParityAgree (ell - v) t₁ t₂) := by
  obtain ⟨v, hbound, hpres⟩ :=
    agreement_congruence_prescribes (A := A) (B := B) (D := D - B * X)
      (t₁ := t₁) (t₂ := t₂) (o := o) (o' := o') (m := m) (ell := ell)
      hSlope hm
  refine ⟨v, hbound, fun hv h1 h2 => ?_⟩
  rw [parityAgree_iff_modEq]
  exact hpres hv ((agreement_iff_coeff hB hv₁).mp h1)
    ((agreement_iff_coeff hB hv₂).mp h2)

#print axioms parityAgree_iff_modEq
#print axioms exists_mul_modEq_of_odd
#print axioms mul_modEq_iff_of_odd
#print axioms agreement_iff_coeff
#print axioms agreement_prescribes_parities

end AgreementRunValuation
