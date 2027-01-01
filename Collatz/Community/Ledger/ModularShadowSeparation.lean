import Mathlib
import Collatz.Ledger.ShortcutDualFlux

/-! # Separation of shortcut traces by modular shadows

Part lean-1de58a599647, formalizing the general lemma behind findings n-fc0680127c (@mingying).

`sstep den` is the shortcut map on rationals `x / den` with odd denominator, written on the
numerator: an even `x` goes to `x / 2`, an odd `x` to `(3 * x + den) / 2`. Signed integers are
allowed.

* `sstep_congr`: one step loses one binary digit.
* `iterate_congr`: `i` steps lose `i` binary digits.
* `scaled_iter`: on `den * n` with `n` natural, `sstep den` is `den` times the shortcut map.
* `separation`: if `A`, `B` are closed under `sstep den` and no element of `A` is congruent to an
  element of `B` modulo `2 ^ d`, and the starts `l`, `r` agree modulo `2 ^ (H + d)` with elements
  of `A`, `B` (after scaling by `den`), then the shortcut traces of `l` and `r` never meet at
  clocks `i, j ≤ H`, equal or not.
* `family_separation`: the same for two families of starts.

`A` and `B` need not be finite, and `H`, `d` may be zero. Nothing here pays or refutes a
comparison; it bounds what a fixed clock can see. -/

namespace CollatzConjecture.ModularShadowSeparation

/-- The shortcut map on numerators over the odd denominator `den`. -/
def sstep (den x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + den) / 2

/-- One step loses one binary digit. -/
theorem sstep_congr {den : ℤ} (hden : den % 2 = 1) {k : ℕ} {x y : ℤ}
    (h : (2 : ℤ) ^ (k + 1) ∣ x - y) : (2 : ℤ) ^ k ∣ sstep den x - sstep den y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 ^ k * c := ⟨_, rfl⟩
  have hx : x = y + 2 * m := by rw [eq_add_of_sub_eq hc, hm]; ring
  have key : sstep den x - sstep den y = m ∨ sstep den x - sstep den y = 3 * m := by
    subst hx
    unfold sstep
    split_ifs <;> omega
  rcases key with e | e
  · rw [e]; exact ⟨c, hm⟩
  · rw [e]; exact ⟨3 * c, by rw [hm]; ring⟩

/-- `i` steps lose `i` binary digits. -/
theorem iterate_congr {den : ℤ} (hden : den % 2 = 1) :
    ∀ (i k : ℕ) (x y : ℤ), (2 : ℤ) ^ (k + i) ∣ x - y →
      (2 : ℤ) ^ k ∣ (sstep den)^[i] x - (sstep den)^[i] y
  | 0, _, _, _, h => h
  | i + 1, k, x, y, h => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h' : (2 : ℤ) ^ (k + i + 1) ∣ x - y := h
      exact iterate_congr hden i k _ _ (sstep_congr hden h')

/-- A set closed under one step is closed under every iterate. -/
theorem closed_iter {den : ℤ} {A : Set ℤ} (hA : ∀ a ∈ A, sstep den a ∈ A) :
    ∀ (i : ℕ) (a : ℤ), a ∈ A → (sstep den)^[i] a ∈ A
  | 0, _, h => h
  | i + 1, a, h => by
      rw [Function.iterate_succ_apply]
      exact closed_iter hA i _ (hA a h)

/-- On `den * n` the scaled step is `den` times the shortcut step. -/
theorem sstep_scaled {den : ℤ} (hden : den % 2 = 1) (n : ℕ) :
    sstep den (den * n) = den * (shortcutStep n : ℤ) := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
  · subst hq
    have hs : shortcutStep (2 * q) = q := by
      show (if Even (2 * q) then 2 * q / 2 else (3 * (2 * q) + 1) / 2) = q
      rw [ite_cond_eq_true _ _ (eq_true (even_two_mul q))]
      omega
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = den * q := ⟨_, rfl⟩
    have e : den * ((2 * q : ℕ) : ℤ) = 2 * z := by rw [hz]; push_cast; ring
    rw [hs, e, ← hz]
    unfold sstep
    split_ifs <;> omega
  · subst hq
    have ho : ¬ Even (2 * q + 1) := by rw [Nat.even_iff]; omega
    have hs : shortcutStep (2 * q + 1) = 3 * q + 2 := by
      show (if Even (2 * q + 1) then (2 * q + 1) / 2 else (3 * (2 * q + 1) + 1) / 2) = 3 * q + 2
      rw [ite_cond_eq_false _ _ (eq_false ho)]
      omega
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = den * q := ⟨_, rfl⟩
    have e : den * ((2 * q + 1 : ℕ) : ℤ) = 2 * z + den := by rw [hz]; push_cast; ring
    have e2 : den * ((3 * q + 2 : ℕ) : ℤ) = 3 * z + 2 * den := by rw [hz]; push_cast; ring
    rw [hs, e, e2]
    unfold sstep
    split_ifs <;> omega

/-- On `den * n` the scaled iterates are `den` times the shortcut iterates. -/
theorem scaled_iter {den : ℤ} (hden : den % 2 = 1) :
    ∀ (i n : ℕ), (sstep den)^[i] (den * n) = den * ((shortcutStep^[i] n : ℕ) : ℤ)
  | 0, _ => rfl
  | i + 1, n => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sstep_scaled hden,
        scaled_iter hden i]

/-- **Separation.** Closed sets `A`, `B` of numerators that are disjoint modulo `2 ^ d` separate
the shortcut traces of any two starts that shadow them modulo `2 ^ (H + d)`, at all clocks
`i, j ≤ H`. -/
theorem separation {den : ℤ} (hden : den % 2 = 1) {H d : ℕ} {A B : Set ℤ}
    (hA : ∀ a ∈ A, sstep den a ∈ A) (hB : ∀ b ∈ B, sstep den b ∈ B)
    (disj : ∀ a ∈ A, ∀ b ∈ B, ¬ (2 : ℤ) ^ d ∣ a - b)
    {l r : ℕ} (hl : ∃ a ∈ A, (2 : ℤ) ^ (H + d) ∣ den * l - a)
    (hr : ∃ b ∈ B, (2 : ℤ) ^ (H + d) ∣ den * r - b)
    {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    shortcutStep^[i] l ≠ shortcutStep^[j] r := by
  intro heq
  obtain ⟨a, ha, hla⟩ := hl
  obtain ⟨b, hb, hrb⟩ := hr
  have h1 := iterate_congr hden i d _ _
    (dvd_trans (pow_dvd_pow (2 : ℤ) (show d + i ≤ H + d by omega)) hla)
  have h2 := iterate_congr hden j d _ _
    (dvd_trans (pow_dvd_pow (2 : ℤ) (show d + j ≤ H + d by omega)) hrb)
  rw [scaled_iter hden] at h1 h2
  rw [heq] at h1
  apply disj _ (closed_iter hA i a ha) _ (closed_iter hB j b hb)
  have h3 := dvd_sub h2 h1
  rwa [sub_sub_sub_cancel_left] at h3

/-- The same for two families of starts: no trace of the `L` family meets a trace of the `R`
family at clocks `≤ H`. -/
theorem family_separation {den : ℤ} (hden : den % 2 = 1) {H d : ℕ} {A B : Set ℤ}
    (hA : ∀ a ∈ A, sstep den a ∈ A) (hB : ∀ b ∈ B, sstep den b ∈ B)
    (disj : ∀ a ∈ A, ∀ b ∈ B, ¬ (2 : ℤ) ^ d ∣ a - b)
    {ι κ : Type*} (L : ι → ℕ) (R : κ → ℕ)
    (hL : ∀ s, ∃ a ∈ A, (2 : ℤ) ^ (H + d) ∣ den * L s - a)
    (hR : ∀ t, ∃ b ∈ B, (2 : ℤ) ^ (H + d) ∣ den * R t - b)
    (s : ι) (t : κ) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    shortcutStep^[i] (L s) ≠ shortcutStep^[j] (R t) :=
  separation hden hA hB disj (hL s) (hR t) hi hj

#print axioms separation
#print axioms family_separation

end CollatzConjecture.ModularShadowSeparation
