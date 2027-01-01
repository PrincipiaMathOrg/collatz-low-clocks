import Mathlib

namespace CollatzConjecture.LicenceMod81Solvability

/-- Odd-step count of a chart word. `true` is an odd step `x ↦ (3x+1)/2` and
`false` is an even step `x ↦ x/2`, as in findings notes n-bd6e9a97cb and
n-4b343ed185. -/
def wordOdds : List Bool → ℕ
  | [] => 0
  | b :: w => wordOdds w + (if b then 1 else 0)

/-- The word constant `K_word` in `2^L * alpha = 3^o * x0 + K_word`
(n-4b343ed185 setup), for the head-first word-step recursion. -/
def wordK : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then (3 : ℤ) ^ (wordOdds w) else 0) + 2 * wordK w

/-- Rational word map applied to an initial value, head step first. -/
def alphaQ : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => alphaQ w (if b then (3 * x + 1) / 2 else x / 2)

/-- Cleared word value `3^o * x0 + K_word = 2^L * alpha`. -/
def clearedAlpha (w : List Bool) (x : ℤ) : ℤ :=
  (3 : ℤ) ^ (wordOdds w) * x + wordK w

/-- The cleared word formula: multiplying the rational word map by `2^L`
clears denominators. -/
theorem alphaQ_cleared (w : List Bool) (x : ℚ) :
    (2 : ℚ) ^ w.length * alphaQ w x
      = (3 : ℚ) ^ (wordOdds w) * x + (wordK w : ℚ) := by
  induction w generalizing x with
  | nil => simp [alphaQ, wordOdds, wordK]
  | cons b w ih =>
    cases b with
    | false =>
      have h := ih (x / 2)
      have hstep : alphaQ (false :: w) x = alphaQ w (x / 2) := rfl
      have hwo : wordOdds (false :: w) = wordOdds w := rfl
      have hwk : wordK (false :: w) = 2 * wordK w := by simp [wordK]
      rw [hstep, List.length_cons, hwo, hwk, pow_succ]
      push_cast
      linear_combination 2 * h
    | true =>
      have h := ih ((3 * x + 1) / 2)
      have hstep : alphaQ (true :: w) x = alphaQ w ((3 * x + 1) / 2) := rfl
      have hwo : wordOdds (true :: w) = wordOdds w + 1 := rfl
      have hwk : wordK (true :: w) = (3 : ℤ) ^ (wordOdds w) + 2 * wordK w := by
        simp [wordK]
      rw [hstep, List.length_cons, hwo, hwk, pow_succ, pow_succ]
      push_cast
      linear_combination 2 * h

/-- Integer form of the cleared word formula. -/
theorem alphaQ_cleared_int (w : List Bool) (x : ℤ) :
    (2 : ℚ) ^ w.length * alphaQ w (x : ℚ) = (clearedAlpha w x : ℚ) := by
  rw [alphaQ_cleared]
  simp only [clearedAlpha]
  push_cast
  ring

/-- (i) `alpha` mod `81` is independent of `c` when `o ≥ 2`, in cleared form:
`3^o * (9c - 1) + K_word` is congruent mod `81` for every `c`, since the
difference `9 * 3^o * (c' - c)` has `3`-adic valuation `o + 2 ≥ 4`
(n-bd6e9a97cb). Since `2^L` is a unit mod `81`, this is the mod-`81`
independence of `alpha` itself. -/
theorem clearedAlpha_c_independent (w : List Bool) (ho : 2 ≤ wordOdds w)
    (c c' : ℤ) :
    clearedAlpha w (9 * c - 1) ≡ clearedAlpha w (9 * c' - 1) [ZMOD 81] := by
  have hdvd : (81 : ℤ) ∣ clearedAlpha w (9 * c' - 1) - clearedAlpha w (9 * c - 1) := by
    have e : clearedAlpha w (9 * c' - 1) - clearedAlpha w (9 * c - 1)
        = 9 * (3 : ℤ) ^ (wordOdds w) * (c' - c) := by
      simp only [clearedAlpha]
      ring
    rw [e]
    have h4 : (81 : ℤ) ∣ 9 * (3 : ℤ) ^ (wordOdds w) := by
      have h1 : (9 : ℤ) * (3 : ℤ) ^ (wordOdds w) = (3 : ℤ) ^ (wordOdds w + 2) := by
        rw [pow_add]
        ring
      rw [h1]
      have h2 : (81 : ℤ) = (3 : ℤ) ^ 4 := by norm_num
      rw [h2]
      exact pow_dvd_pow _ (by omega)
    exact dvd_mul_of_dvd_left h4 _
  exact Int.modEq_iff_dvd.mpr hdvd

/-- (ii) Necessary congruence mod `81` for an upper-arm licence (equation (1)
of n-4b343ed185, multiplied by `2^L`): the `beta` term has valuation
`r + o + q + 2 ≥ 4` and the `h` coefficient `2592 = 2^5 * 3^4` vanishes
mod `81`, leaving `3^r * (2^L * alpha + 2^L) ≡ 2^(r+L) * (2^e * 737 + 1)`.
Here `q` is the exponent with `3^q ∣ S` (the note's `q = v3(S)`), and the
hypothesis `2 ≤ r + o` is what the vanishing needs; the delegate's
`r ≤ 3`, `r + o ≥ 14` are recorded in `licence_mod81` below. -/
theorem necessary_congruence {w : List Bool} {r e q : ℕ} {S n h c : ℤ}
    (hS : (3 : ℤ) ^ q ∣ S) (ho : 2 ≤ r + wordOdds w)
    (hEq : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1) + 9 * S * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      = (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)) :
    (3 : ℤ) ^ r * (clearedAlpha w (9 * c - 1) + (2 : ℤ) ^ w.length)
      ≡ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * 737 + 1) [ZMOD 81] := by
  obtain ⟨t, rfl⟩ := hS
  have hb : (3 : ℤ) ^ r * (9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n)
      ≡ 0 [ZMOD 81] := by
    rw [Int.modEq_iff_dvd]
    have hdvd : (81 : ℤ)
        ∣ (3 : ℤ) ^ r * (9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n) := by
      have e : (3 : ℤ) ^ r * (9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n)
          = (3 : ℤ) ^ (r + wordOdds w + q + 2) * (t * n) := by
        simp only [pow_add]
        ring
      rw [e]
      have h81 : (81 : ℤ) ∣ (3 : ℤ) ^ (r + wordOdds w + q + 2) := by
        have h2 : (81 : ℤ) = (3 : ℤ) ^ 4 := by norm_num
        rw [h2]
        exact pow_dvd_pow _ (by omega)
      exact dvd_mul_of_dvd_left h81 _
    simpa using dvd_neg.mpr hdvd
  have hh : (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (2592 * h))
      ≡ 0 [ZMOD 81] := by
    rw [Int.modEq_iff_dvd]
    have hdvd : (81 : ℤ)
        ∣ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (2592 * h)) := by
      have h2592 : (81 : ℤ) ∣ 2592 := by norm_num
      have e : (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (2592 * h))
          = ((2 : ℤ) ^ r * (2 : ℤ) ^ w.length * (2 : ℤ) ^ e * h) * 2592 := by ring
      rw [e]
      exact dvd_mul_of_dvd_right h2592 _
    simpa using dvd_neg.mpr hdvd
  have hcong : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1)
            + 9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      ≡ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)
        [ZMOD 81] := by
    rw [hEq]
  have e1 : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1)
            + 9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      = (3 : ℤ) ^ r * (clearedAlpha w (9 * c - 1) + (2 : ℤ) ^ w.length)
        + (3 : ℤ) ^ r
            * (9 * ((3 : ℤ) ^ q * t) * (3 : ℤ) ^ (wordOdds w) * n) := by ring
  have e2 : (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)
      = (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * 737 + 1)
        + (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (2592 * h)) := by ring
  rw [e1, e2] at hcong
  simpa using ((Int.ModEq.add (Int.ModEq.refl _) hb).symm.trans hcong).trans
    (Int.ModEq.add (Int.ModEq.refl _) hh)

/-- The necessary congruence depends only on the word (through `o`, `K_word`,
`L`), `r` and `e`: every `c` may be replaced by the representative `c = 1`,
i.e. `x0 = 8` (n-bd6e9a97cb). -/
theorem necessary_word_only {w : List Bool} {r e q : ℕ} {S n h c : ℤ}
    (ho : 2 ≤ wordOdds w) (ho2 : 2 ≤ r + wordOdds w)
    (hS : (3 : ℤ) ^ q ∣ S)
    (hEq : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1) + 9 * S * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      = (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)) :
    (3 : ℤ) ^ r * (clearedAlpha w 8 + (2 : ℤ) ^ w.length)
      ≡ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * 737 + 1) [ZMOD 81] := by
  have hne := necessary_congruence hS ho2 hEq
  have hci : clearedAlpha w 8 ≡ clearedAlpha w (9 * c - 1) [ZMOD 81] :=
    clearedAlpha_c_independent w ho 1 c
  exact (Int.ModEq.mul (Int.ModEq.refl _)
    (Int.ModEq.add hci (Int.ModEq.refl _))).trans hne

/-- Headline form with the delegate's hypotheses `r ≤ 3`, `r + o ≥ 14`:
(i) `alpha` mod `81` is `c`-independent, and (ii) the necessary congruence
`3^r * (alpha + 1) ≡ 2^r * (2^e * 737 + 1) (mod 81)` in cleared form
(multiplied by the unit `2^L`), with `alpha` at the representative `x0 = 8`. -/
theorem licence_mod81 {w : List Bool} {r e q : ℕ} {S n h c : ℤ}
    (hr : r ≤ 3) (hro : 14 ≤ r + wordOdds w)
    (hS : (3 : ℤ) ^ q ∣ S)
    (hEq : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1) + 9 * S * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      = (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)) :
    (∀ c c' : ℤ,
        clearedAlpha w (9 * c - 1) ≡ clearedAlpha w (9 * c' - 1) [ZMOD 81])
      ∧ (3 : ℤ) ^ r * (clearedAlpha w 8 + (2 : ℤ) ^ w.length)
          ≡ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * 737 + 1)
            [ZMOD 81] := by
  have ho : 2 ≤ wordOdds w := by omega
  refine ⟨fun c c' => clearedAlpha_c_independent w ho c c', ?_⟩
  exact necessary_word_only ho (by omega) hS hEq

/-- The `(E)` e-congruences of n-4b343ed185 for `r = 0, 1, 2, 3`. -/
def ECond : ℕ → ℕ → Prop
  | 0, _ => True
  | 1, e => Even e
  | 2, e => e % 6 = 0
  | 3, e => e % 18 = 6
  | _, _ => False

/-- Mod-`81` solvability at the representative `x0 = 8`: the necessary
congruence of `necessary_word_only`. -/
def Solvable81 (w : List Bool) (r e : ℕ) : Prop :=
  (3 : ℤ) ^ r * (clearedAlpha w 8 + (2 : ℤ) ^ w.length)
    ≡ (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * 737 + 1) [ZMOD 81]

/-- The forced prefix `OEOEOEEOE` of condition `(P)` (n-bd6e9a97cb). -/
def forcedPrefix : List Bool :=
  [true, false, true, false, true, false, false, true, false]

/-- Finite DP certificate statement (explicit hypothesis form, as the
delegate allows): prefix-extending words of length `≤ 20`, `r ≤ 3`,
`r + o ≤ 13`, priced `2^(L+r+e) < 3^(r+o)`, with `(E)`, have no mod-`81`
solvable triple. The note's DP (work/part117/check4.py, cited in
n-bd6e9a97cb) reports `369` triples and `0` solvable over nonempty
prefix-path words plus their extensions; exact replay of the
extension-only range above gives `358` triples and `0` solvable. -/
def FiniteDropDCertificate : Prop :=
  ∀ w r e, forcedPrefix <+: w → w.length ≤ 20 → r ≤ 3 →
    r + wordOdds w ≤ 13 → 2 ^ (w.length + r + e) < 3 ^ (r + wordOdds w) →
    ECond r e → ¬ Solvable81 w r e

theorem wordOdds_append (a b : List Bool) :
    wordOdds (a ++ b) = wordOdds a + wordOdds b := by
  induction a with
  | nil => simp [wordOdds]
  | cons x a ih =>
    show wordOdds (x :: (a ++ b)) = wordOdds (x :: a) + wordOdds b
    simp only [wordOdds, ih]
    ring

theorem wordOdds_ge_of_prefix {w : List Bool} (hw : forcedPrefix <+: w) :
    4 ≤ wordOdds w := by
  obtain ⟨t, ht⟩ := hw
  have hfp : wordOdds forcedPrefix = 4 := by decide
  rw [← ht, wordOdds_append, hfp]
  omega

/-- With the finite certificate as an explicit hypothesis, no upper licence
in the finite drop-`(D)` range (prefix words, `r ≤ 3`, `r + o ≤ 13`, priced,
`(E)`) satisfies the licence equation: `(D)` is redundant given `(P)`,
solvability and priced at `tau = 1` (n-bd6e9a97cb). -/
theorem no_licence_in_finite_range {w : List Bool} {r e q : ℕ} {S n h c : ℤ}
    (hcert : FiniteDropDCertificate) (hw : forcedPrefix <+: w)
    (hL : w.length ≤ 20) (hr : r ≤ 3) (hro : r + wordOdds w ≤ 13)
    (hpriced : 2 ^ (w.length + r + e) < 3 ^ (r + wordOdds w)) (hE : ECond r e)
    (hS : (3 : ℤ) ^ q ∣ S)
    (hEq : (3 : ℤ) ^ r
        * (clearedAlpha w (9 * c - 1) + 9 * S * (3 : ℤ) ^ (wordOdds w) * n
            + (2 : ℤ) ^ w.length)
      = (2 : ℤ) ^ r * (2 : ℤ) ^ w.length * ((2 : ℤ) ^ e * (737 + 2592 * h) + 1)) :
    False := by
  have ho4 : 4 ≤ wordOdds w := wordOdds_ge_of_prefix hw
  have hsol : Solvable81 w r e :=
    necessary_word_only (by omega) (by omega) hS hEq
  exact hcert w r e hw hL hr hro hpriced hE hsol

end CollatzConjecture.LicenceMod81Solvability
