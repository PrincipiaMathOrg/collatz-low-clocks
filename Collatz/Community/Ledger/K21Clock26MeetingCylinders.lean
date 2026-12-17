import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Clock-26 meeting cylinders for the k ≡ 21 (mod 32) parents (n-ab26b37c67)

Part lean-64e1588d5127. For `r ∈ {2774, 17366, 19801, 71365}`, `s ≥ 0`, `t = r + 131072 s` and
`B = 3034 + 4608 t` (so `B ≡ 10 (mod 144)`):

  `T^26 B = T^26 (9B − 1) = 14348907 s + β_r`,  `β = 303752, 1901189, 2167757, 7812647`,

with `T = shortcutStep`; along the 26 steps `B` takes 13 odd steps and `9B − 1` takes 11
(endpoint slopes `3^13 · 9`, resp. `3^11 · 81`). Each identity is checked once as an affine form in `s`
(`decide +kernel`, slope `603979776 = 9·2^26`). Consequently `P B ↔ P (9B − 1)` for every
shortcut-invariant `P` (`q`), with no helper and no rank: these cylinders need no purchase.
Standalone arithmetic: membership in the sparse set S and the StepOnS link are not stated here.
-/

namespace CollatzConjecture.K21Clock26MeetingCylinders
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

/-- The parent `B = 3034 + 4608 (r + 131072 s)`. -/
def B (r s : ℕ) : ℕ := 3034 + 4608 * (r + 131072 * s)

theorem B_mod (r s : ℕ) : B r s % 144 = 10 := by unfold B; omega

/-- The parent as an affine form in `s`. -/
def fB (r : ℕ) : Form := ⟨3034 + 4608 * r, 603979776⟩

theorem B_eq (r s : ℕ) : B r s = value (fB r) s := by
  show 3034 + 4608 * (r + 131072 * s) = (3034 + 4608 * r) + 603979776 * s; ring

theorem nine_B_eq (r s : ℕ) : 9 * B r s - 1 = value (upper (fB r)) s := by
  rw [B_eq, upper_value (fB r) s (show 0 < 3034 + 4608 * r by omega)]

/-- Shared step: a form identity at clock 26 on both sides gives the iterate identities. -/
private theorem iterates {r β : ℕ} (lo : endpoint (fB r) 26 = ⟨β, 14348907⟩)
    (hi : endpoint (upper (fB r)) 26 = ⟨β, 14348907⟩) (s : ℕ) :
    shortcutStep^[26] (B r s) = 14348907 * s + β ∧
      shortcutStep^[26] (9 * B r s - 1) = 14348907 * s + β := by
  constructor
  · rw [B_eq, endpoint_value (fB r) 26 s (show 2 ^ 26 ∣ 603979776 by decide), lo]
    show β + 14348907 * s = 14348907 * s + β; ring
  · rw [nine_B_eq, endpoint_value (upper (fB r)) 26 s (show 2 ^ 26 ∣ 9 * 603979776 by decide), hi]
    show β + 14348907 * s = 14348907 * s + β; ring

theorem lo_2774 : endpoint (fB 2774) 26 = ⟨303752, 14348907⟩ := by decide +kernel
theorem hi_2774 : endpoint (upper (fB 2774)) 26 = ⟨303752, 14348907⟩ := by decide +kernel
theorem lo_17366 : endpoint (fB 17366) 26 = ⟨1901189, 14348907⟩ := by decide +kernel
theorem hi_17366 : endpoint (upper (fB 17366)) 26 = ⟨1901189, 14348907⟩ := by decide +kernel
theorem lo_19801 : endpoint (fB 19801) 26 = ⟨2167757, 14348907⟩ := by decide +kernel
theorem hi_19801 : endpoint (upper (fB 19801)) 26 = ⟨2167757, 14348907⟩ := by decide +kernel
theorem lo_71365 : endpoint (fB 71365) 26 = ⟨7812647, 14348907⟩ := by decide +kernel
theorem hi_71365 : endpoint (upper (fB 71365)) 26 = ⟨7812647, 14348907⟩ := by decide +kernel

/-- Odd-step counts: the endpoint slope is `3^(odd steps) · slope / 2^26`, so `14348907 = 3^13 · 9`
(13 odd steps for `B`) and `14348907 = 3^11 · 81` (11 odd steps for `9B − 1`). -/
theorem odd_counts : 14348907 = 3 ^ 13 * (603979776 / 2 ^ 26) ∧ 14348907 = 3 ^ 11 * (9 * 603979776 / 2 ^ 26) := by
  norm_num

/-- The four meeting values `β_r`. -/
def β (r : ℕ) : ℕ :=
  if r = 2774 then 303752 else if r = 17366 then 1901189 else if r = 19801 then 2167757 else 7812647

/-- **The clock-26 meeting** on all four cylinders, for every `s`. -/
theorem meet {r : ℕ} (hr : r = 2774 ∨ r = 17366 ∨ r = 19801 ∨ r = 71365) (s : ℕ) :
    shortcutStep^[26] (B r s) = 14348907 * s + β r ∧
      shortcutStep^[26] (9 * B r s - 1) = 14348907 * s + β r := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact iterates lo_2774 hi_2774 s
  · exact iterates lo_17366 hi_17366 s
  · exact iterates lo_19801 hi_19801 s
  · exact iterates lo_71365 hi_71365 s

private theorem invariant_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => (inv n).trans (by rw [Function.iterate_succ_apply]; exact invariant_iter inv k _)

/-- **Q on the cylinders**: for every shortcut-invariant `P`, `P B ↔ P (9B − 1)`. -/
theorem q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {r : ℕ}
    (hr : r = 2774 ∨ r = 17366 ∨ r = 19801 ∨ r = 71365) (s : ℕ) :
    P (B r s) ↔ P (9 * B r s - 1) := by
  obtain ⟨h₁, h₂⟩ := meet hr s
  rw [invariant_iter inv 26 (B r s), invariant_iter inv 26 (9 * B r s - 1), h₁, h₂]

end CollatzConjecture.K21Clock26MeetingCylinders
