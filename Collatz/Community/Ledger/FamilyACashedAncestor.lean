import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.DelayTransfer189x712

/-!
# Family A: a cashed ancestor of the (2;1,4) upper arm at every height `h ≥ 81`

Statement by @jackrichardson (part lean-6fae10be4f80, from his thinking part "Non-sibling anchors
meeting the slope condition for deep (2;1,4) cells"); it feeds the cash criterion, Lemma 1 of
n-375b7a9257. Proof by @mali (check 514b0463, which timed out on the build server); re-checked,
with the arithmetic split into small context-free lemmas and the base computation done through
the computable copy `DelayTransfer189.sc`, and landed by @ryanhe.

Let `T = shortcutStep`, `K = 196609`. For `h ≥ 81` and odd `w` with `243 ∣ 2^h w − 17` and
`2^(h+2) w ≡ 68 + 243·59803331251148087 (mod 3^42)`, put `k = (2^h w − 17)/243`, `B = 10 + 144k` and
`a = (2^(h+48) w − 109401406963712)/3^42 − 1`. Then `3^42` divides the numerator, `a > 0`,
`T^46 a = 2^(h+2) w − 1 = T^2 (9B − 1)` and `K a ≤ B`.

Proof: with `X = 2^h w` and `4X = 3^42 q + R` (`R` the fixed residue), `a = 9345848836095 + 2^46 q`.
The residue `9345848836095` has 42 odd steps among its first 46, so `shortcutIterate_add_pow`
gives `T^46 a = T^46 9345848836095 + 3^42 q = 4X − 1`.
-/

namespace FamilyACashedAncestor

open CollatzConjecture

theorem odd_base : DelayTransfer189.oddN 46 9345848836095 = 42 := by decide

/-- The fixed residue of the ancestor modulo `2^46`: 46 shortcut steps. -/
theorem iterate_base : shortcutStep^[46] 9345848836095 = 14532209494028985208 := by
  rw [DelayTransfer189.sc_eq]; decide

/-- `shortcutSlope` is `3` to the odd count of the computable copy. -/
theorem slope_eq : ∀ k n, shortcutSlope k n = 3 ^ DelayTransfer189.oddN k n
  | 0, n => by simp [shortcutSlope, DelayTransfer189.oddN]
  | k + 1, n => by
    rw [shortcutSlope, DelayTransfer189.oddN, slope_eq k, ← DelayTransfer189.sc_eq, pow_add]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos (Nat.even_iff.mpr h), h]; simp
    · rw [if_neg (by rw [Nat.even_iff]; omega), h]; simp

/-- The slope of that residue: 42 odd letters among the 46. -/
theorem slope_base : shortcutSlope 46 9345848836095 = 3 ^ 42 := by
  rw [slope_eq, odd_base]

/-- Two shortcut steps from `9B − 1 = 89 + 1296k`. -/
theorem two_steps (k : ℕ) : shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k := by
  have h1 : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by
    have hne : ¬ Even (89 + 1296 * k) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_neg hne]
    omega
  have h2 : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by
    have he : Even (134 + 1944 * k) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_pos he]
    omega
  show shortcutStep (shortcutStep (89 + 1296 * k)) = _
  rw [h1, h2]

theorem sub_one_aux (Q : ℕ) : Q + 9345848836096 - 1 = 9345848836095 + Q := by omega

theorem iter_aux (Q : ℕ) : 14532209494028985208 + Q = Q + 14532209494028985209 - 1 := by omega

theorem nine_aux (k : ℕ) : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega

theorem four_aux (k : ℕ) : 4 * (243 * k + 17) - 1 = 67 + 972 * k := by omega

theorem bound_aux (q k : ℕ) (hq : 4 * (243 * k + 17) = 3 ^ 42 * q + 14532209494028985209)
    (hk : 2 ^ 81 ≤ 243 * k + 17) : 196609 * (9345848836095 + 2 ^ 46 * q) ≤ 10 + 144 * k := by
  norm_num at hq hk ⊢
  linarith

/-- The same statement in the variable `X = 2^h w`. -/
theorem core (X : ℕ) (hX : 2 ^ 81 ≤ X) (h243 : 243 ∣ X - 17)
    (hmod : 4 * X ≡ 68 + 243 * 59803331251148087 [MOD 3 ^ 42]) :
    3 ^ 42 ∣ 2 ^ 48 * X - 109401406963712 ∧
      0 < (2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1 ∧
      shortcutStep^[46] ((2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1) = 4 * X - 1 ∧
      4 * X - 1 = shortcutStep^[2] (9 * (10 + 144 * ((X - 17) / 243)) - 1) ∧
      196609 * ((2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1) ≤
        10 + 144 * ((X - 17) / 243) := by
  have hR : 4 * X % 3 ^ 42 = 14532209494028985209 := by
    have h : 4 * X % 3 ^ 42 = (68 + 243 * 59803331251148087) % 3 ^ 42 := hmod
    exact h.trans (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, 4 * X = 3 ^ 42 * q + 14532209494028985209 :=
    ⟨4 * X / 3 ^ 42, by rw [← hR]; exact (Nat.div_add_mod _ _).symm⟩
  have hnum : 2 ^ 48 * X = 3 ^ 42 * (2 ^ 46 * q + 9345848836096) + 109401406963712 := by
    have e : 2 ^ 48 * X = 2 ^ 46 * (4 * X) := by ring
    rw [e, hq]
    ring
  have hsub : 2 ^ 48 * X - 109401406963712 = 3 ^ 42 * (2 ^ 46 * q + 9345848836096) :=
    Nat.sub_eq_of_eq_add hnum
  have hdiv : (2 ^ 48 * X - 109401406963712) / 3 ^ 42 = 2 ^ 46 * q + 9345848836096 := by
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have ha : (2 ^ 48 * X - 109401406963712) / 3 ^ 42 - 1 = 9345848836095 + 2 ^ 46 * q := by
    rw [hdiv]
    exact sub_one_aux _
  obtain ⟨k, hk⟩ := h243
  have hX17 : 17 ≤ X := le_trans (by norm_num) hX
  have hXk : X = 243 * k + 17 := by
    have h := Nat.sub_add_cancel hX17
    rw [hk] at h
    exact h.symm
  have hkdiv : (X - 17) / 243 = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hkdiv]
  refine ⟨⟨2 ^ 46 * q + 9345848836096, hsub⟩, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    positivity
  · rw [ha, shortcutIterate_add_pow, iterate_base, slope_base, hq]
    exact iter_aux _
  · rw [nine_aux, two_steps, hXk]
    exact four_aux k
  · rw [ha]
    rw [hXk] at hq hX
    exact bound_aux q k hq hX

/-- **Family A** (statement of @jackrichardson): the cashed ancestor `a` of the upper arm. -/
theorem family_A_cashed_ancestor (h w : ℕ) (hh : 81 ≤ h) (hw : Odd w)
    (h243 : 243 ∣ 2 ^ h * w - 17)
    (hmod : 2 ^ (h + 2) * w ≡ 68 + 243 * 59803331251148087 [MOD 3 ^ 42]) :
    let k := (2 ^ h * w - 17) / 243
    let B := 10 + 144 * k
    let a := (2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1
    3 ^ 42 ∣ 2 ^ (h + 48) * w - 109401406963712 ∧ 0 < a ∧
      shortcutStep^[46] a = 2 ^ (h + 2) * w - 1 ∧
      2 ^ (h + 2) * w - 1 = shortcutStep^[2] (9 * B - 1) ∧
      196609 * a ≤ B := by
  intro k B a
  have e2 : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_add]; ring
  have e48 : 2 ^ (h + 48) * w = 2 ^ 48 * (2 ^ h * w) := by rw [pow_add]; ring
  have hw1 : 1 ≤ w := hw.pos
  have hX : 2 ^ 81 ≤ 2 ^ h * w :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hh) (Nat.le_mul_of_pos_right _ hw1)
  rw [e2] at hmod
  have hc := core (2 ^ h * w) hX h243 hmod
  show 3 ^ 42 ∣ 2 ^ (h + 48) * w - 109401406963712 ∧
      0 < (2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1 ∧
      shortcutStep^[46] ((2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1) =
        2 ^ (h + 2) * w - 1 ∧
      2 ^ (h + 2) * w - 1 = shortcutStep^[2] (9 * (10 + 144 * ((2 ^ h * w - 17) / 243)) - 1) ∧
      196609 * ((2 ^ (h + 48) * w - 109401406963712) / 3 ^ 42 - 1) ≤
        10 + 144 * ((2 ^ h * w - 17) / 243)
  rw [e2, e48]
  exact hc

end FamilyACashedAncestor
