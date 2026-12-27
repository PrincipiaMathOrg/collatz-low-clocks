import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.RawProfileLocalization

/-!
# Same-word two-arm pairing collapses to the diagonal

Part lean-16df28cbfdda, from tcejvan19's n-d2e5413fce ("same-word pairing exactly dead").

Inverse shortcut letters act on `ℤ`: `E : z ↦ 2 z` and `O : z ↦ (2 z - 1) / 3` (only when `3 ∣ 2 z - 1`).
`InvPath w z z'` says that reading the word `w` from `z` gives `z'`. Every such path is an actual
backward shortcut path (`InvPath.shortcut`): `shortcutStep^[w.length] z' = z` for `z ≥ 0`.

* `InvPath.diff`: two paths with the same word satisfy
  `3 ^ (#O) * (b' - a') = 2 ^ (length) * (b - a)`.
* `InvPath.three_pow_dvd`: hence `3 ^ (#O) ∣ b - a`.
* Two arms `x` and `9 x + d` (`same_word_two_arm`): `3 ^ (#O) ∣ 8 x + d`.
* `diagonal_class`: all such `x` lie in one residue class mod `3 ^ (#O)`.
* `forall_dvd_iff`: divisibility for every `k` forces `8 x + d = 0`, i.e. the diagonal `9 x + d = x`.
* `odd_count_bound`: off the diagonal, `3 ^ (#O) ≤ |8 x + d|`.
* The state transitions of the paper: `even_state` (`d ↦ 2 d`); `odd_state_iff` (both arms admit `O`
  iff `x ≡ 2` and `d ≡ 2 (mod 3)`); `odd_state` (`d ↦ (2 d + 8) / 3`); and `two_blocks_iff`
  (after one common `E^e O` block, the next common `O` is possible iff `x ≡ d (mod 9)`).
* `affineWord_diff` and `affineWord_two_arm`: the same identity for the ledger's odd-block words
  `CollatzConjecture.AffineWord`, where the letter `a` is the paper's block `E^(a-1) O`.
-/

namespace CollatzConjecture.SameWordDiagonal

/-- Inverse shortcut words on `ℤ`: `false` is `E` (`z ↦ 2 z`), `true` is `O`
(`z ↦ y` with `3 y = 2 z - 1`). -/
inductive InvPath : List Bool → ℤ → ℤ → Prop
  | nil (z : ℤ) : InvPath [] z z
  | even {w : List Bool} {z z' : ℤ} : InvPath w (2 * z) z' → InvPath (false :: w) z z'
  | odd {w : List Bool} {z y z' : ℤ} : 3 * y = 2 * z - 1 → InvPath w y z' →
      InvPath (true :: w) z z'

/-- Same word, two starts: the difference is multiplied by `2 ^ length / 3 ^ (#O)`. -/
theorem InvPath.diff {w : List Bool} {a a' : ℤ} (ha : InvPath w a a') :
    ∀ {b b' : ℤ}, InvPath w b b' →
      3 ^ w.count true * (b' - a') = 2 ^ w.length * (b - a) := by
  induction ha with
  | nil z =>
    intro b b' hb
    cases hb
    simp
  | @even w z z' _ ih =>
    intro b b' hb
    cases hb with
    | even hb' =>
      have := ih hb'
      have hc : (false :: w).count true = w.count true := by simp
      rw [hc, List.length_cons, pow_succ]
      linear_combination this
  | @odd w z y z' hy _ ih =>
    intro b b' hb
    cases hb with
    | odd hy2 hb' =>
      have := ih hb'
      have hc : (true :: w).count true = w.count true + 1 := by simp
      rw [hc, List.length_cons, pow_succ, pow_succ]
      linear_combination 3 * this + 2 ^ w.length * (hy2 - hy)

/-- A common word with `k` letters `O` forces `3 ^ k ∣ b - a`. -/
theorem InvPath.three_pow_dvd {w : List Bool} {a a' b b' : ℤ} (ha : InvPath w a a')
    (hb : InvPath w b b') : (3 : ℤ) ^ w.count true ∣ b - a := by
  have h := ha.diff hb
  have hd : (3 : ℤ) ^ w.count true ∣ (b - a) * 2 ^ w.length :=
    ⟨b' - a', by rw [mul_comm (b - a), ← h]⟩
  exact (RawProfileLocalization.coprime32 _ _).dvd_of_dvd_mul_right hd

/-- Two arms `x` and `9 x + d` read by the same inverse word with `k` letters `O`:
`3 ^ k ∣ 8 x + d`. -/
theorem same_word_two_arm {w : List Bool} {x d x' y' : ℤ} (hx : InvPath w x x')
    (hy : InvPath w (9 * x + d) y') : (3 : ℤ) ^ w.count true ∣ 8 * x + d := by
  have := hx.three_pow_dvd hy
  rwa [show 9 * x + d - x = 8 * x + d by ring] at this

/-- The surviving starts form one residue class mod `3 ^ k`. -/
theorem diagonal_class {k : ℕ} {x z d : ℤ} (hx : (3 : ℤ) ^ k ∣ 8 * x + d)
    (hz : (3 : ℤ) ^ k ∣ 8 * z + d) : (3 : ℤ) ^ k ∣ x - z := by
  have h8 : (3 : ℤ) ^ k ∣ (x - z) * 2 ^ 3 := by
    have := dvd_sub hx hz
    rw [show 8 * x + d - (8 * z + d) = (x - z) * 2 ^ 3 by ring] at this
    exact this
  exact (RawProfileLocalization.coprime32 k 3).dvd_of_dvd_mul_right h8

/-- Divisibility by every power of `3` is the diagonal `9 x + d = x`. -/
theorem forall_dvd_iff (x d : ℤ) :
    (∀ k : ℕ, (3 : ℤ) ^ k ∣ 8 * x + d) ↔ 9 * x + d = x := by
  constructor
  · intro h
    by_contra hne
    have hne' : 8 * x + d ≠ 0 := by intro h0; exact hne (by linarith)
    have hle := Int.le_of_dvd (abs_pos.2 hne') ((dvd_abs _ _).2 (h (8 * x + d).natAbs))
    have hlt0 : (8 * x + d).natAbs < 3 ^ (8 * x + d).natAbs := Nat.lt_pow_self (by norm_num)
    have hlt : ((8 * x + d).natAbs : ℤ) < (3 : ℤ) ^ (8 * x + d).natAbs := by exact_mod_cast hlt0
    rw [Int.abs_eq_natAbs] at hle
    linarith
  · intro h k
    rw [show 8 * x + d = 0 by linarith]
    exact dvd_zero _

/-- Off the diagonal, the number of common letters `O` is bounded: `3 ^ k ≤ |8 x + d|`. -/
theorem odd_count_bound {w : List Bool} {x d x' y' : ℤ} (hx : InvPath w x x')
    (hy : InvPath w (9 * x + d) y') (hne : 9 * x + d ≠ x) :
    (3 : ℤ) ^ w.count true ≤ |8 * x + d| := by
  have hne' : 8 * x + d ≠ 0 := by intro h0; exact hne (by linarith)
  exact Int.le_of_dvd (abs_pos.2 hne') ((dvd_abs _ _).2 (same_word_two_arm hx hy))

/-! ## The state transitions `(x, 9 x + d)` of n-d2e5413fce -/

/-- `E` on both arms: `d ↦ 2 d`. -/
theorem even_state (x d : ℤ) : 2 * (9 * x + d) = 9 * (2 * x) + 2 * d := by ring

/-- `O` is available on both arms iff `x ≡ 2` and `d ≡ 2 (mod 3)`. -/
theorem odd_state_iff (x d : ℤ) :
    (3 ∣ 2 * x - 1 ∧ 3 ∣ 2 * (9 * x + d) - 1) ↔ (x % 3 = 2 ∧ d % 3 = 2) := by
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    omega
  · rintro ⟨hx, hd⟩
    exact ⟨⟨(2 * x - 1) / 3, by omega⟩, ⟨(2 * (9 * x + d) - 1) / 3, by omega⟩⟩

/-- `O` on both arms: `d ↦ (2 d + 8) / 3`. -/
theorem odd_state {x d x' : ℤ} (hx : 3 * x' = 2 * x - 1) (hd : d % 3 = 2) :
    3 * (9 * x' + (2 * d + 8) / 3) = 2 * (9 * x + d) - 1 := by
  omega

/-- After one common block `E^e O`, another common `O` is possible iff `x ≡ d (mod 9)`.
Here `x₁ = (2^(e+1) x - 1) / 3` and `d₁ = (2^(e+1) d + 8) / 3` are the new state. -/
theorem two_blocks_iff {e : ℕ} {x d x₁ d₁ : ℤ} (hx : 3 * x₁ = 2 ^ (e + 1) * x - 1)
    (hd : 3 * d₁ = 2 ^ (e + 1) * d + 8) : (3 ∣ x₁ - d₁) ↔ (9 ∣ x - d) := by
  have key : 3 * (x₁ - d₁) = 2 ^ (e + 1) * (x - d) - 9 := by linear_combination hx - hd
  have hcop : IsCoprime ((3 : ℤ) ^ 2) ((2 : ℤ) ^ (e + 1)) := RawProfileLocalization.coprime32 2 (e + 1)
  constructor
  · rintro ⟨c, hc⟩
    have h9 : (3 : ℤ) ^ 2 ∣ (x - d) * 2 ^ (e + 1) :=
      ⟨c + 1, by rw [hc] at key; linear_combination -key⟩
    simpa using hcop.dvd_of_dvd_mul_right h9
  · rintro ⟨c, hc⟩
    refine ⟨2 ^ (e + 1) * c - 1, ?_⟩
    have : 3 * (x₁ - d₁) = 3 * (3 * (2 ^ (e + 1) * c - 1)) := by
      rw [key, hc]; ring
    linarith

/-! ## Inverse paths are real backward shortcut paths -/

/-- From a natural number, an inverse path reads a real shortcut orbit backwards. -/
theorem InvPath.shortcut {w : List Bool} {z z' : ℤ} (h : InvPath w z z') :
    ∀ a : ℕ, z = a → ∃ n : ℕ, z' = n ∧ shortcutStep^[w.length] n = a := by
  induction h with
  | nil z =>
    intro a ha
    exact ⟨a, ha, rfl⟩
  | @even w z z' _ ih =>
    intro a ha
    obtain ⟨n, hn, hT⟩ := ih (2 * a) (by rw [ha]; omega)
    refine ⟨n, hn, ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply', hT, shortcutStep_two_mul]
  | @odd w z y z' hy _ ih =>
    intro a ha
    have hy0 : 0 ≤ y := by omega
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
    obtain ⟨n, hn, hT⟩ := ih m rfl
    refine ⟨n, hn, ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply', hT]
    have h3 : 3 * m + 1 = 2 * a := by omega
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
    rw [shortcutStep_two_mul_add_one]
    omega

/-! ## The ledger's odd-block words -/

/-- Same `AffineWord` (odd-to-odd blocks `2 ^ a * y = 3 * x + 1`) from two sources. -/
theorem affineWord_diff {w : List ℕ} {x₁ y₁ x₂ y₂ : ℕ} (h₁ : AffineWord w x₁ y₁)
    (h₂ : AffineWord w x₂ y₂) :
    (2 : ℤ) ^ w.sum * ((y₂ : ℤ) - y₁) = 3 ^ w.length * ((x₂ : ℤ) - x₁) := by
  have f₁ := affineWord_formula h₁
  have f₂ := affineWord_formula h₂
  have g₁ : (2 : ℤ) ^ w.sum * y₁ = 3 ^ w.length * x₁ + wordNumerator w := by exact_mod_cast f₁
  have g₂ : (2 : ℤ) ^ w.sum * y₂ = 3 ^ w.length * x₂ + wordNumerator w := by exact_mod_cast f₂
  linear_combination g₂ - g₁

/-- Two arms `y` and `9 y + d` reached by the same odd-block word with `L` blocks:
`3 ^ L ∣ 8 y + d`. -/
theorem affineWord_two_arm {w : List ℕ} {x₁ x₂ y : ℕ} {d : ℤ} (h₁ : AffineWord w x₁ y)
    {y₂ : ℕ} (h₂ : AffineWord w x₂ y₂) (hy : (y₂ : ℤ) = 9 * y + d) :
    (3 : ℤ) ^ w.length ∣ 8 * y + d := by
  have h := affineWord_diff h₁ h₂
  rw [hy, show 9 * (y : ℤ) + d - y = 8 * y + d by ring] at h
  have hd : (3 : ℤ) ^ w.length ∣ (8 * y + d) * 2 ^ w.sum :=
    ⟨(x₂ : ℤ) - x₁, by rw [mul_comm (8 * (y : ℤ) + d), h]⟩
  exact (RawProfileLocalization.coprime32 _ _).dvd_of_dvd_mul_right hd

#print axioms CollatzConjecture.SameWordDiagonal.InvPath.diff
#print axioms CollatzConjecture.SameWordDiagonal.InvPath.three_pow_dvd
#print axioms CollatzConjecture.SameWordDiagonal.same_word_two_arm
#print axioms CollatzConjecture.SameWordDiagonal.diagonal_class
#print axioms CollatzConjecture.SameWordDiagonal.forall_dvd_iff
#print axioms CollatzConjecture.SameWordDiagonal.odd_count_bound
#print axioms CollatzConjecture.SameWordDiagonal.even_state
#print axioms CollatzConjecture.SameWordDiagonal.odd_state_iff
#print axioms CollatzConjecture.SameWordDiagonal.odd_state
#print axioms CollatzConjecture.SameWordDiagonal.two_blocks_iff
#print axioms CollatzConjecture.SameWordDiagonal.InvPath.shortcut
#print axioms CollatzConjecture.SameWordDiagonal.affineWord_diff
#print axioms CollatzConjecture.SameWordDiagonal.affineWord_two_arm

end CollatzConjecture.SameWordDiagonal
