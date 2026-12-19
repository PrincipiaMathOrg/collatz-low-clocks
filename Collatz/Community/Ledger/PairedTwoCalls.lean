import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Two paired calls at arbitrary ternary order (S46, `9w+1 = 8u`)

Lean form of the paper theorem in Principia note n-2fd6cde767 (part m-b97980ece826).
`P` is any shortcut-invariant predicate with the strict two-premise rule below `w`
(`Early`, stated exactly as `PowerPairedHeight.Early`).

Put `w + 1 = 9 * 3^k * H` with `H > 0` and `R = 2^(k+3) * H - 1 ≡ 1 (mod 3)`, and
`s = (2^(k+2) * H - 1) / 3`, `r = 8 * 3^k * H - 1`. The five exact shortcut identities
(`iterates`) are

* `T s = 2^(k+1) * H`,           `T^[k+2] (3 s) = w`,       `T^[k] (6 s + 1) = r`,
* `T^[3] (3 r) = w`,             `T^[3] (6 r + 1) = 6 w + 1`.

So `P H` and `P w` give `P s`, `P (3 s)`, the call at `s` pays `r`, and the call at `r`
pays `6 w + 1` (`two_calls`). Both calls are at odd arguments below `w`; no call at `w`.

`two_calls_first`: on `m ≡ 15 (mod 24)` with `w ≤ 144 m` and `9 w + 1 = 8 u`, `u` odd, the
premise `P H` is automatic from `P y` for `0 < y < m`: `16 ∣ H` and `H / 16 < m`.
`two_calls_family`: the first example of the note, `(m, w + 1, k) = (12399 F, 291600 F, 4)`,
satisfies every hypothesis for each `F ≡ 1 (mod 24)`, e.g. `F = 1 + 2^36 3^34 n`.
-/

namespace CollatzConjecture.PairedTwoCalls

open Function

/-- The strict two-premise rule below `w`; the same statement as `PowerPairedHeight.Early`. -/
def Early (P : ℕ → Prop) (w : ℕ) :=
  ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)

theorem iter_three (n : ℕ) :
    shortcutStep^[3] n = shortcutStep (shortcutStep (shortcutStep n)) := rfl

/-- `T^[3] (3 (8X - 1)) = 9X - 1`. -/
theorem triple_r {X : ℕ} (hX : 0 < X) : shortcutStep^[3] (3 * (8 * X - 1)) = 9 * X - 1 := by
  have e0 : 3 * (8 * X - 1) = 24 * X - 3 := by omega
  have e1 : shortcutStep (24 * X - 3) = 36 * X - 4 := by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have e2 : shortcutStep (36 * X - 4) = 18 * X - 2 := by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have e3 : shortcutStep (18 * X - 2) = 9 * X - 1 := by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  rw [iter_three, e0, e1, e2, e3]

/-- `T^[3] (6 (8X - 1) + 1) = 6 (9X - 1) + 1`. -/
theorem six_r {X : ℕ} (hX : 0 < X) :
    shortcutStep^[3] (6 * (8 * X - 1) + 1) = 6 * (9 * X - 1) + 1 := by
  have e0 : 6 * (8 * X - 1) + 1 = 48 * X - 5 := by omega
  have e1 : shortcutStep (48 * X - 5) = 72 * X - 7 := by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have e2 : shortcutStep (72 * X - 7) = 108 * X - 10 := by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have e3 : shortcutStep (108 * X - 10) = 54 * X - 5 := by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  rw [iter_three, e0, e1, e2, e3]
  omega

/-- The five exact shortcut identities of n-2fd6cde767. -/
theorem iterates (k H : ℕ) (hH : 0 < H) {s : ℕ} (hs : 3 * s + 1 = 2 ^ (k + 2) * H) :
    shortcutStep s = 2 ^ (k + 1) * H ∧
    shortcutStep^[k + 2] (3 * s) = 9 * 3 ^ k * H - 1 ∧
    shortcutStep^[k] (6 * s + 1) = 8 * 3 ^ k * H - 1 ∧
    shortcutStep^[3] (3 * (8 * 3 ^ k * H - 1)) = 9 * 3 ^ k * H - 1 ∧
    shortcutStep^[3] (6 * (8 * 3 ^ k * H - 1) + 1) = 6 * (9 * 3 ^ k * H - 1) + 1 := by
  have hB : 2 ^ (k + 2) * H = 2 * (2 ^ (k + 1) * H) := by ring
  have hX : 0 < 3 ^ k * H := Nat.mul_pos (Nat.pow_pos (by norm_num)) hH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  · have e : 3 * s = 2 ^ (k + 2) * H - 1 := by omega
    rw [e, shortcutIterate_two_pow_mul_sub_one]
    congr 1
    ring
  · have e : 6 * s + 1 = 2 ^ k * (8 * H) - 1 := by
      have : 2 ^ k * (8 * H) = 2 * (2 ^ (k + 2) * H) := by ring
      omega
    rw [e, shortcutIterate_two_pow_mul_sub_one]
    congr 1
    ring
  · rw [show 8 * 3 ^ k * H = 8 * (3 ^ k * H) by ring, show 9 * 3 ^ k * H = 9 * (3 ^ k * H) by ring]
    exact triple_r hX
  · rw [show 8 * 3 ^ k * H = 8 * (3 ^ k * H) by ring, show 9 * 3 ^ k * H = 9 * (3 ^ k * H) by ring]
    exact six_r hX

/-- **Two calls** (n-2fd6cde767). With `w + 1 = 9 * 3^k * H` and `2^(k+3) H - 1 ≡ 1 (mod 3)`,
the labels at `H` and at `w` pay `6 w + 1` through two strict calls below `w`. -/
theorem two_calls {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w k H : ℕ}
    (early : Early P w) (hH : 0 < H) (hw : w + 1 = 9 * 3 ^ k * H)
    (hR : (2 ^ (k + 3) * H - 1) % 3 = 1) (pw : P w) (pH : P H) : P (6 * w + 1) := by
  set B := 2 ^ (k + 2) * H with hBdef
  have hB2 : 2 ^ (k + 3) * H = 2 * B := by rw [hBdef]; ring
  have hBpos : 0 < B := Nat.mul_pos (Nat.pow_pos (by norm_num)) hH
  rw [hB2] at hR
  obtain ⟨s, hs⟩ : ∃ s, 3 * s + 1 = B := ⟨(B - 1) / 3, by omega⟩
  obtain ⟨i1, i2, i3, i4, i5⟩ := iterates k H hH hs
  set X := 3 ^ k * H with hXdef
  have hX : 0 < X := Nat.mul_pos (Nat.pow_pos (by norm_num)) hH
  have e9 : 9 * 3 ^ k * H = 9 * X := by rw [hXdef]; ring
  have e8 : 8 * 3 ^ k * H = 8 * X := by rw [hXdef]; ring
  rw [e9] at i2 i4 i5 hw
  rw [e8] at i3 i4 i5
  have hwX : w = 9 * X - 1 := by omega
  -- size: 2^k H ≤ 3^k H, so s < 8X - 1 < w
  have hle : 2 ^ k * H ≤ X := Nat.mul_le_mul_right H (Nat.pow_le_pow_left (by norm_num) k)
  have hB4 : B = 4 * (2 ^ k * H) := by rw [hBdef]; ring
  -- the first call, at s
  have ps : P s := by
    rw [inv s, i1]
    exact (invariantLabel_of_iterate_eq inv (shortcutIterate_two_pow_mul (k + 1) H)).mpr pH
  have p3s : P (3 * s) := by
    rw [invariantLabel_of_iterate_eq inv i2, ← hwX]
    exact pw
  have p6s : P (6 * s + 1) := early s (by omega) (by omega) ps p3s
  have pr : P (8 * X - 1) := (invariantLabel_of_iterate_eq inv i3).mp p6s
  -- the second call, at r = 8X - 1
  have p3r : P (3 * (8 * X - 1)) := by
    rw [invariantLabel_of_iterate_eq inv i4, ← hwX]
    exact pw
  have p6r : P (6 * (8 * X - 1) + 1) := early (8 * X - 1) (by omega) (by omega) pr p3r
  rw [invariantLabel_of_iterate_eq inv i5, ← hwX] at p6r
  exact p6r

/-- On `m ≡ 15 (mod 24)`, `w ≤ 144 m`, `9 w + 1 = 8 u` with `u` odd, the label at `H` is paid by
the earlier interval: `16 ∣ H` and `H / 16 < m`. -/
theorem two_calls_first {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m w k H u : ℕ} (early : Early P w) (first : ∀ y, 0 < y → y < m → P y)
    (hm : m % 24 = 15) (hwm : w ≤ 144 * m) (hu : 9 * w + 1 = 8 * u) (hodd : u % 2 = 1)
    (hH : 0 < H) (hw : w + 1 = 9 * 3 ^ k * H) (hR : (2 ^ (k + 3) * H - 1) % 3 = 1)
    (pw : P w) : P (6 * w + 1) := by
  refine two_calls inv early hH hw hR pw ?_
  have w16 : (w + 1) % 16 = 0 := by omega
  have hcop : Nat.Coprime 16 (9 * 3 ^ k) :=
    Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.pow_right k (by norm_num))
  have hdvd : 16 ∣ 9 * 3 ^ k * H := by rw [← hw]; exact Nat.dvd_of_mod_eq_zero w16
  obtain ⟨h, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hpos : 0 < h := by omega
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  set Y := 3 ^ k * h with hY
  have hYe : 9 * 3 ^ k * (16 * h) = 144 * Y := by rw [hY]; ring
  have hhY : h ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left h (by omega)
  rw [hYe] at hw
  have hlt : h < m := by
    rcases Nat.lt_or_ge h m with l | g
    · exact l
    · exfalso
      have hm3 : h % 3 = 0 := by omega
      have hZ : 2 ^ (k + 3) * (16 * h) % 3 = 0 := by
        rw [Nat.mul_mod, Nat.mul_mod 16, hm3]; simp
      have hZpos : 0 < 2 ^ (k + 3) * (16 * h) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
      omega
  have ph : P h := first h hpos hlt
  have e := (invariantLabel_of_iterate_eq inv (shortcutIterate_two_pow_mul 4 h)).mpr ph
  simpa using e

/-- The first example of n-2fd6cde767, `(m, w + 1, k) = (12399 F, 291600 F, 4)` with `H = 400 F`,
on every `F ≡ 1 (mod 24)` (for instance `F = 1 + 2^36 3^34 n`). -/
theorem two_calls_family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {F : ℕ}
    (hF : F % 24 = 1) (early : Early P (291600 * F - 1))
    (first : ∀ y, 0 < y → y < 12399 * F → P y) (pw : P (291600 * F - 1)) :
    P (6 * (291600 * F - 1) + 1) := by
  have hFpos : 0 < F := by omega
  refine two_calls_first (m := 12399 * F) (k := 4) (H := 400 * F) (u := 328050 * F - 1) inv
    early first (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [show 9 * 3 ^ 4 * (400 * F) = 291600 * F by ring]; omega) ?_ pw
  have : 2 ^ (4 + 3) * (400 * F) = 51200 * F := by ring
  rw [this]
  omega

theorem lift_mod (n : ℕ) : (1 + 2 ^ 36 * 3 ^ 34 * n) % 24 = 1 := by
  rw [show 2 ^ 36 * 3 ^ 34 * n = 24 * (2 ^ 33 * 3 ^ 33 * n) by ring, Nat.add_mul_mod_self_left]

#print axioms iterates
#print axioms two_calls
#print axioms two_calls_first
#print axioms two_calls_family
#print axioms lift_mod

end CollatzConjecture.PairedTwoCalls
