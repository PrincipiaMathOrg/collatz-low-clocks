import Collatz.Ledger.MixedResiduesMore

/-!
# Ordinary-helper contacts for the 118 row `r = 1018` and the 226 row `r = 2188`

Exact affine contacts of the shortcut map `T`, valid for every `k`.

* 118, `r = 1018`: the cylinder `c(k) = 118 + 288·(1018 + 2^14 k) = 293302 + 4718592 k`,
  its sibling `9c − 1`, the helper `D(k) = 97714 + 1572864 k` and `9D − 1` all reach the same
  value `2447 + 39366 k` after 18 shortcut steps.
* 226, `r = 2188`: `c(k) = 226 + 288·(2188 + 2^12 k) = 630370 + 1179648 k`.
  `T^16 c = T^17 D = 7013 + 13122 k` for `D(k) = 420274 + 786432 k`;
  `T^14 c = T^15 (9D − 1) = 9350 + 17496 k`;
  `T^12 c = E(k) = 12466 + 23328 k` and `T^12 (9c − 1) = 9E − 1`.

Consequently every shortcut-invariant label agrees across each contact (`paid118`, `paid226`).
`c118 ≡ 118`, `c226 ≡ 226` and `E226 ≡ 82 (mod 288)` for every `k`; `D118`, `D226` are for `k ≡ 0 (mod 3)`.
-/

namespace CollatzConjecture.Helper118And226Contacts

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- The 118 cylinder at `r = 1018`. -/
def c118 (k : ℕ) : ℕ := 293302 + 4718592 * k
/-- The 118 helper. -/
def D118 (k : ℕ) : ℕ := 97714 + 1572864 * k
/-- The 226 cylinder at `r = 2188`. -/
def c226 (k : ℕ) : ℕ := 630370 + 1179648 * k
/-- The first 226 helper. -/
def D226 (k : ℕ) : ℕ := 420274 + 786432 * k
/-- The second 226 helper. -/
def E226 (k : ℕ) : ℕ := 12466 + 23328 * k

theorem residues :
    c118 0 % 288 = 118 ∧ D118 0 % 288 = 82 ∧ c226 0 % 288 = 226 ∧ D226 0 % 288 = 82 ∧
      E226 0 % 288 = 82 ∧ 4718592 % 288 = 0 ∧ 1179648 % 288 = 0 ∧ 23328 % 288 = 0 ∧
      1572864 % 96 = 0 ∧ 786432 % 96 = 0 := by
  decide

theorem contacts118 (k : ℕ) :
    shortcutStep^[18] (c118 k) = 2447 + 39366 * k ∧
    shortcutStep^[18] (9 * c118 k - 1) = 2447 + 39366 * k ∧
    shortcutStep^[18] (D118 k) = 2447 + 39366 * k ∧
    shortcutStep^[18] (9 * D118 k - 1) = 2447 + 39366 * k := by
  unfold c118 D118
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 293302 + 4718592 * k = 293302 + 2 ^ 18 * (18 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 9 * (293302 + 4718592 * k) - 1 = 2639717 + 2 ^ 18 * (162 * k) by omega]
    exact reach (by decide) (by decide) k
  · rw [show 97714 + 1572864 * k = 97714 + 2 ^ 18 * (6 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 9 * (97714 + 1572864 * k) - 1 = 879425 + 2 ^ 18 * (54 * k) by omega]
    exact reach (by decide) (by decide) k

theorem contacts226 (k : ℕ) :
    (shortcutStep^[16] (c226 k) = 7013 + 13122 * k ∧
      shortcutStep^[17] (D226 k) = 7013 + 13122 * k) ∧
    (shortcutStep^[14] (c226 k) = 9350 + 17496 * k ∧
      shortcutStep^[15] (9 * D226 k - 1) = 9350 + 17496 * k) ∧
    (shortcutStep^[12] (c226 k) = E226 k ∧
      shortcutStep^[12] (9 * c226 k - 1) = 9 * E226 k - 1) := by
  unfold c226 D226 E226
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show 630370 + 1179648 * k = 630370 + 2 ^ 16 * (18 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 420274 + 786432 * k = 420274 + 2 ^ 17 * (6 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 630370 + 1179648 * k = 630370 + 2 ^ 14 * (72 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 9 * (420274 + 786432 * k) - 1 = 3782465 + 2 ^ 15 * (216 * k) by omega]
    exact reach (by decide) (by decide) k
  · rw [show 630370 + 1179648 * k = 630370 + 2 ^ 12 * (288 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 9 * (630370 + 1179648 * k) - 1 = 5673329 + 2 ^ 12 * (2592 * k) by omega,
      show 9 * (12466 + 23328 * k) - 1 = 112193 + 209952 * k by omega]
    exact reach (by decide) (by decide) k

theorem paid118 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (c118 k) ↔ P (D118 k)) ∧ (P (9 * c118 k - 1) ↔ P (D118 k)) ∧
      (P (9 * D118 k - 1) ↔ P (D118 k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := contacts118 k
  rw [inv_iter hp 18 (c118 k), inv_iter hp 18 (9 * c118 k - 1), inv_iter hp 18 (D118 k),
    inv_iter hp 18 (9 * D118 k - 1), h1, h2, h3, h4]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem paid226 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (c226 k) ↔ P (D226 k)) ∧ (P (c226 k) ↔ P (9 * D226 k - 1)) ∧
      (P (c226 k) ↔ P (E226 k)) ∧ (P (9 * c226 k - 1) ↔ P (9 * E226 k - 1)) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := contacts226 k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_iter hp 16 (c226 k), inv_iter hp 17 (D226 k), h1, h2]
  · rw [inv_iter hp 14 (c226 k), inv_iter hp 15 (9 * D226 k - 1), h3, h4]
  · rw [inv_iter hp 12 (c226 k), h5]
  · rw [inv_iter hp 12 (9 * c226 k - 1), h6]

end CollatzConjecture.Helper118And226Contacts
