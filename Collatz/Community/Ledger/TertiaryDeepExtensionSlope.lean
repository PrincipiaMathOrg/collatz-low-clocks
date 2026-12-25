import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tertiary deep-extension slope identity and first-crossing reduction

Formalization of the abstract core of jackrichardson's findings note
`n-cfc3da9d0d`, part `lean-fbe1f717aef7`. This is verification /
formalization of someone else's mechanism reduction, not a new mechanism
and not the certified extension-word search.

Contents, with all tertiary geometry entering only through explicit
hypotheses:

1. Canonical deficit identity: with gain `G1 = c * (K - delta) - l`,
   `gamma = c * K + d`, `theta = n - gamma`, and `l = n - 1`, the
   affordability margin satisfies `(1 - theta) - G1 = d + delta * c`,
   independent of `K` and `theta`.
2. Residue precision in divisibility form: `2^l * t + 1 = 3^m * V`
   forces `3^m ∣ 2^l * t + 1`, and any residue `r ≡ t (mod 3^f)` with
   `f ≤ m` satisfies `3^f ∣ 2^l * r + 1`.
3. Extension slope identity over the rationals, its slope ratio against
   the buyer slope `2^(J+28) / 3^21`, and the near-miss corollary
   `2^(-11) * 3^7 = 2187 / 2048 > 1`.
4. First-crossing lemma: a gain sequence bounded by `T` through index
   `K'` and exceeding `T` at some `F` has a first crossing index
   `f0 > K'`, with the overshoot bounded by the increment bound.

Scope: mechanism reduction only. The DP / certified extension bound, the
non-canonical prefix invariant, multistage and other-arm purchases, and
the identification with actual tertiary buyers remain external. Neither
row-314 callback is discharged, ChartAsk remains open, and Collatz is
not proved.
-/

namespace TertiaryDeepExtensionSlope

/-! ## 1. Canonical deficit identity -/

/-- The canonical deep receiver misses affordability by exactly
`d + delta * c`: the margin `(1 - theta) - G1` is independent of `K`
and `theta` once the defining relations hold. Here `c` is abstract
(in the note `c = log₂ (3/2)`); the identity holds for every real `c`. -/
theorem canonical_deficit {c K delta l n d gamma theta G1 : ℝ}
    (hG1 : G1 = c * (K - delta) - l)
    (hgamma : gamma = c * K + d)
    (htheta : theta = n - gamma)
    (hl : l = n - 1) :
    (1 - theta) - G1 = d + delta * c := by
  rw [hG1, htheta, hgamma, hl]
  ring

/-! ## 2. Residue precision, divisibility form -/

/-- If `2^l * t + 1 = 3^m * V` in integers then `3^m` divides
`2^l * t + 1`: the residue of `t` modulo `3^m` is exactly `-2^(-l)`. -/
theorem residue_precision {l m : ℕ} {t V : ℤ}
    (h : 2 ^ l * t + 1 = 3 ^ m * V) :
    (3 : ℤ) ^ m ∣ 2 ^ l * t + 1 := by
  rw [h]
  exact Dvd.intro V rfl

/-- Any inverse word imposing `t ≡ r (mod 3^f)` with `f ≤ m` must have
`2^l * r + 1 ≡ 0 (mod 3^f)`: deep residues are forced, not free. -/
theorem residue_precision_of_congruent {l f m : ℕ} {t r V : ℤ}
    (hfm : f ≤ m)
    (h : 2 ^ l * t + 1 = 3 ^ m * V)
    (hcong : (3 : ℤ) ^ f ∣ t - r) :
    (3 : ℤ) ^ f ∣ 2 ^ l * r + 1 := by
  have h1 : (3 : ℤ) ^ f ∣ 2 ^ l * t + 1 :=
    dvd_trans (pow_dvd_pow 3 hfm) (residue_precision h)
  have h2 : (3 : ℤ) ^ f ∣ 2 ^ l * (t - r) :=
    Dvd.dvd.mul_left hcong _
  have h3 : 2 ^ l * r + 1 = (2 ^ l * t + 1) - 2 ^ l * (t - r) := by ring
  rw [h3]
  exact dvd_sub h1 h2

/-! ## 3. Extension slope identity and ratio -/

/-- Extension receiver identity over the rationals. With
`N0 = (3^e * U - A) / 2 - 1` (the `delta = 1` canonical receiver,
written with abstract `b = 3^e`) and extension
`c = (a * N0 - D2) / g` (abstract `a = 2^h2`, `g = 3^f2`), the receiver
is affine in `U` with slope `(a / 2) * (b / g)` and the stated
intercept. -/
theorem extension_receiver {a b g U A D2 c : ℚ} (hg : g ≠ 0)
    (hc : c = (a * ((b * U - A) / 2 - 1) - D2) / g) :
    c = (a / 2) * (b / g) * U - ((a / 2) * (A + 2) + D2) / g := by
  rw [hc]
  field_simp
  ring

/-- Slope ratio of the extension receiver against the buyer slope, in
abstract form: slope `(a / 2) * (b / g)` divided by buyer slope `s`
equals `a * b / (2 * g * s)`. -/
theorem slope_ratio_abstract {a b g s : ℚ} (hg : g ≠ 0) (hs : s ≠ 0) :
    (a / 2) * (b / g) / s = a * b / (2 * g * s) := by
  field_simp

/-- Slope ratio with the tertiary exponents: extension slope
`2^(h2-1) * 3^(e-f2)` against buyer slope `2^(J+28) / 3^21` has ratio
exactly `2^(h2-J-29) * 3^(e+21-f2)`, as a rational identity in integer
exponents. Affordability of canonical-plus-extension is therefore the
slope condition `2^r * 3^b < 1` for `r = h2 - J - 29`,
`b = e + 21 - f2`. -/
theorem slope_ratio (h2 e f2 J : ℤ) :
    (2 : ℚ) ^ (h2 - 1) * 3 ^ (e - f2) / ((2 : ℚ) ^ (J + 28) / 3 ^ (21 : ℤ))
      = (2 : ℚ) ^ (h2 - J - 29) * 3 ^ (e + 21 - f2) := by
  calc (2 : ℚ) ^ (h2 - 1) * 3 ^ (e - f2)
        / ((2 : ℚ) ^ (J + 28) / 3 ^ (21 : ℤ))
      = ((2 : ℚ) ^ (h2 - 1) / 2 ^ (J + 28))
          * ((3 : ℚ) ^ (e - f2) * 3 ^ (21 : ℤ)) := by ring
    _ = (2 : ℚ) ^ (h2 - J - 29) * 3 ^ (e + 21 - f2) := by
          rw [← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
            ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
          congr 1 <;> ring_nf

/-- The near-miss slope pair `(r, b) = (-11, 7)` found at every centre
in `n-cfc3da9d0d` has price ratio `2187 / 2048 > 1`: canonical plus
that extension is not affordable. This corollary does not certify that
no extension word beats it; that search is separate. -/
theorem near_miss_ratio :
    (2 : ℚ) ^ (-11 : ℤ) * 3 ^ (7 : ℤ) = 2187 / 2048
      ∧ (1 : ℚ) < 2187 / 2048 := by
  constructor <;> norm_num

/-! ## 4. First-crossing reduction -/

/-- First crossing: if a gain sequence `G` stays at most `T` through
index `K'` and exceeds `T` at some index `F`, then there is a first
crossing index `f0` with `K' < f0 ≤ F`, `T < G f0`, and `G f ≤ T` for
every `f < f0`. In the note: a deep word beating the majority residual
must first cross the affordability threshold strictly beyond the exact
residue precision `K - delta`. -/
theorem first_crossing {G : ℕ → ℝ} {T : ℝ} {K' F : ℕ}
    (hle : ∀ f ≤ K', G f ≤ T)
    (hF : T < G F) :
    ∃ f0, K' < f0 ∧ f0 ≤ F ∧ T < G f0 ∧ ∀ f < f0, G f ≤ T := by
  have hex : ∃ f, T < G f := ⟨F, hF⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hF, Nat.find_spec hex, ?_⟩
  · by_contra h
    exact absurd (hle _ (Nat.le_of_not_gt h)) (not_le.mpr (Nat.find_spec hex))
  · intro f hf
    by_contra h
    exact absurd (Nat.find_min' hex (lt_of_not_ge h)) (not_le.mpr hf)

/-- First crossing with bounded increments: if additionally each step
increases `G` by at most `s` (in the note `s = log₂ 3 - 1` per odd
step), the first crossing overshoots `T` by at most `s`. -/
theorem first_crossing_overshoot {G : ℕ → ℝ} {T s : ℝ} {K' F : ℕ}
    (hle : ∀ f ≤ K', G f ≤ T)
    (hF : T < G F)
    (hinc : ∀ f, G (f + 1) ≤ G f + s) :
    ∃ f0, K' < f0 ∧ f0 ≤ F ∧ T < G f0 ∧ G f0 ≤ T + s
      ∧ ∀ f < f0, G f ≤ T := by
  obtain ⟨f0, hK, hF', hgt, hbefore⟩ := first_crossing hle hF
  obtain ⟨m, rfl⟩ : ∃ m, f0 = m + 1 := ⟨f0 - 1, by omega⟩
  refine ⟨m + 1, hK, hF', hgt, ?_, hbefore⟩
  have hprev : G m ≤ T := hbefore m (by omega)
  linarith [hinc m]

end TertiaryDeepExtensionSlope

#print axioms TertiaryDeepExtensionSlope.canonical_deficit
#print axioms TertiaryDeepExtensionSlope.residue_precision
#print axioms TertiaryDeepExtensionSlope.residue_precision_of_congruent
#print axioms TertiaryDeepExtensionSlope.extension_receiver
#print axioms TertiaryDeepExtensionSlope.slope_ratio
#print axioms TertiaryDeepExtensionSlope.near_miss_ratio
#print axioms TertiaryDeepExtensionSlope.first_crossing
#print axioms TertiaryDeepExtensionSlope.first_crossing_overshoot
