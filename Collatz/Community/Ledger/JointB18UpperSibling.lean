import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Joint B18: uniform upper-sibling merger for rows 18717 and 18808 (lean-c1b6cf5923d0)

Note n-edd07bbac2. With `m = a + b t`, `z = g + k t`, `e = 288 m + 298`, `c = 196608 m + 212362`
and the shortcut map `T = shortcutStep`:

* row 18717, `(a,b,g,k) = (113994523, 107495424, 136947890, 129140163)`:
  `T^30 c = z`, `T^30 (9c - 1) = T^19 (9e - 1) = 3z - 2`, `T^14 m = 3z - 1`;
* row 18808, `(a,b,g,k) = (1661904667, 1289945088, 13476627791, 10460353203)`:
  `T^32 c = z`, `T^32 (9c - 1) = T^21 (9e - 1) = 3z - 7`, `T^16 m = 9z - 1`;

for every `t : ℕ`. Each identity is `affine_iter`: `T^k (A + 2^k q t) = T^k A + S q t` with
`S = T^k (A + 2^k) - T^k A` (the slope, `shortcutIterate_add_pow`), the two concrete iterates
checked by the kernel.

Consequence (`row18717_label`, `row18808_label`): for any shortcut-invariant `P`
(`∀ x, P x ↔ P (T x)`) with `¬ P (9e - 1)`, `P c ↔ P z`, `¬ P (9c - 1)`, `P m ↔ P (3z-1)`
(resp. `P (9z-1)`), and so `(P c ↔ P (9c - 1)) ↔ ¬ P z`: the labels at `c` and `9c-1` agree
exactly when `z` is unlabeled, and disagreement forces `P z`.
-/

namespace CollatzConjecture.JointB18UpperSibling

open CollatzConjecture

/-- Affine iteration along a stride `b = 2^k q`, the slope read off from two concrete iterates. -/
theorem affine_iter (k a b q A S K : ℕ) (hb : b = 2 ^ k * q) (hA : shortcutStep^[k] a = A)
    (hS : shortcutStep^[k] (a + 2 ^ k) = A + S) (hK : S * q = K) (t : ℕ) :
    shortcutStep^[k] (a + b * t) = A + K * t := by
  have h1 := shortcutIterate_add_pow k a 1
  have h2 := shortcutIterate_add_pow k a (q * t)
  simp only [mul_one] at h1
  rw [hS, hA] at h1
  have hs : shortcutSlope k a = S := by omega
  subst hb
  rw [Nat.mul_assoc, h2, hA, hs, ← hK]
  ring

theorem row18717_c (t : ℕ) :
    shortcutStep^[30] (196608 * (113994523 + 107495424 * t) + 212362) = 136947890 + 129140163 * t := by
  have h := affine_iter 30 22412235390346 21134460321792 19683 136947890 6561 129140163 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 196608 * (113994523 + 107495424 * t) + 212362 = 22412235390346 + 21134460321792 * t by omega, h]

theorem row18717_nine_c (t : ℕ) :
    shortcutStep^[30] (9 * (196608 * (113994523 + 107495424 * t) + 212362) - 1) = 3 * (136947890 + 129140163 * t) - 2 := by
  have h := affine_iter 30 201710118513113 190210142896128 177147 410843668 2187 387420489 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 9 * (196608 * (113994523 + 107495424 * t) + 212362) - 1 = 201710118513113 + 190210142896128 * t by omega, h]
  omega

theorem row18717_nine_e (t : ℕ) :
    shortcutStep^[19] (9 * (288 * (113994523 + 107495424 * t) + 298) - 1) = 3 * (136947890 + 129140163 * t) - 2 := by
  have h := affine_iter 19 295473806297 278628139008 531441 410843668 729 387420489 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 9 * (288 * (113994523 + 107495424 * t) + 298) - 1 = 295473806297 + 278628139008 * t by omega, h]
  omega

theorem row18717_m (t : ℕ) :
    shortcutStep^[14] (113994523 + 107495424 * t) = 3 * (136947890 + 129140163 * t) - 1 := by
  have h := affine_iter 14 113994523 107495424 6561 410843669 59049 387420489 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [h]
  omega

theorem row18717_label {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (he : ¬ P (9 * (288 * (113994523 + 107495424 * t) + 298) - 1)) :
    (P (196608 * (113994523 + 107495424 * t) + 212362) ↔ P (136947890 + 129140163 * t)) ∧
    ¬ P (9 * (196608 * (113994523 + 107495424 * t) + 212362) - 1) ∧
    (P (113994523 + 107495424 * t) ↔ P (3 * (136947890 + 129140163 * t) - 1)) ∧
    ((P (196608 * (113994523 + 107495424 * t) + 212362) ↔ P (9 * (196608 * (113994523 + 107495424 * t) + 212362) - 1)) ↔ ¬ P (136947890 + 129140163 * t)) := by
  have hc := invariantLabel_of_iterate_eq hP (row18717_c t)
  have h9c := invariantLabel_of_iterate_eq hP (row18717_nine_c t)
  have h9e := invariantLabel_of_iterate_eq hP (row18717_nine_e t)
  have hm := invariantLabel_of_iterate_eq hP (row18717_m t)
  have hn : ¬ P (9 * (196608 * (113994523 + 107495424 * t) + 212362) - 1) := fun h => he (h9e.mpr (h9c.mp h))
  refine ⟨hc, hn, hm, ?_⟩
  constructor
  · intro hiff hz
    exact hn (hiff.mp (hc.mpr hz))
  · intro hz
    exact ⟨fun h => absurd (hc.mp h) hz, fun h => absurd h hn⟩

theorem row18808_c (t : ℕ) :
    shortcutStep^[32] (196608 * (1661904667 + 1289945088 * t) + 212362) = 13476627791 + 10460353203 * t := by
  have h := affine_iter 32 326743752981898 253613523861504 59049 13476627791 177147 10460353203 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 196608 * (1661904667 + 1289945088 * t) + 212362 = 326743752981898 + 253613523861504 * t by omega, h]

theorem row18808_nine_c (t : ℕ) :
    shortcutStep^[32] (9 * (196608 * (1661904667 + 1289945088 * t) + 212362) - 1) = 3 * (13476627791 + 10460353203 * t) - 7 := by
  have h := affine_iter 32 2940693776837081 2282521714753536 531441 40429883366 59049 31381059609 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 9 * (196608 * (1661904667 + 1289945088 * t) + 212362) - 1 = 2940693776837081 + 2282521714753536 * t by omega, h]
  omega

theorem row18808_nine_e (t : ℕ) :
    shortcutStep^[21] (9 * (288 * (1661904667 + 1289945088 * t) + 298) - 1) = 3 * (13476627791 + 10460353203 * t) - 7 := by
  have h := affine_iter 21 4307656899545 3343537668096 1594323 40429883366 19683 31381059609 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [show 9 * (288 * (1661904667 + 1289945088 * t) + 298) - 1 = 4307656899545 + 3343537668096 * t by omega, h]
  omega

theorem row18808_m (t : ℕ) :
    shortcutStep^[16] (1661904667 + 1289945088 * t) = 9 * (13476627791 + 10460353203 * t) - 1 := by
  have h := affine_iter 16 1661904667 1289945088 19683 121289650118 4782969 94143178827 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by norm_num) t
  rw [h]
  omega

theorem row18808_label {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (he : ¬ P (9 * (288 * (1661904667 + 1289945088 * t) + 298) - 1)) :
    (P (196608 * (1661904667 + 1289945088 * t) + 212362) ↔ P (13476627791 + 10460353203 * t)) ∧
    ¬ P (9 * (196608 * (1661904667 + 1289945088 * t) + 212362) - 1) ∧
    (P (1661904667 + 1289945088 * t) ↔ P (9 * (13476627791 + 10460353203 * t) - 1)) ∧
    ((P (196608 * (1661904667 + 1289945088 * t) + 212362) ↔ P (9 * (196608 * (1661904667 + 1289945088 * t) + 212362) - 1)) ↔ ¬ P (13476627791 + 10460353203 * t)) := by
  have hc := invariantLabel_of_iterate_eq hP (row18808_c t)
  have h9c := invariantLabel_of_iterate_eq hP (row18808_nine_c t)
  have h9e := invariantLabel_of_iterate_eq hP (row18808_nine_e t)
  have hm := invariantLabel_of_iterate_eq hP (row18808_m t)
  have hn : ¬ P (9 * (196608 * (1661904667 + 1289945088 * t) + 212362) - 1) := fun h => he (h9e.mpr (h9c.mp h))
  refine ⟨hc, hn, hm, ?_⟩
  constructor
  · intro hiff hz
    exact hn (hiff.mp (hc.mpr hz))
  · intro hz
    exact ⟨fun h => absurd (hc.mp h) hz, fun h => absurd h hn⟩

end CollatzConjecture.JointB18UpperSibling
