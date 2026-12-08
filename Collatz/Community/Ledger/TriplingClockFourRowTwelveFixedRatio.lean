import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# Clock-four row 12: the missing comparison at a fixed ratio

Row 12 of the clock-four shallow frontier has parent `B = 3376 + 4608k` and
`C = 4807 + 6561k = 2^h t` with `t` odd. With `q = 3^h t`, the open parent
comparison (Findings n-a41074c1fa) is `P y ↔ P (9y+2)` when `4y+1 = q`, and
`P y ↔ P (81y+20)` when `4y+1 = q/3`.

Both arms are exact shortcut iterates of `-1` tower values whose dyadic part
is fixed by `C` alone:
* `T^(h+1)(C/2 - 1) = y` in both cases;
* `T^(h+3)(2C - 1) = 9y + 2` when `4y+1 = 3^h t`;
* `T^(h+5)(8C - 1) = 81y + 20` when `4y+1 = 3^(h-1) t`.

So for every shortcut-invariant `P` the open comparison is equivalent to
`P (C/2 - 1) ↔ P (2C - 1)`, respectively `P (C/2 - 1) ↔ P (8C - 1)`, whose
three values lie below `B`, `3B` and `12B` for every `k` and every `h`.
This replaces targets of size about `B · 2^(0.585 h)` by targets of bounded
ratio to `B`. No comparison is proved here; it is a reduction.
Here `h = m + 1`.
-/

namespace CollatzConjecture.TriplingClockFourRowTwelveFixedRatio

open Function

private theorem stepEven (z : ℕ) : shortcutStep (2 * z) = z := by
  have h := shortcutFork_halvings 1 z
  simpa using h

private theorem stepOdd (z : ℕ) : shortcutStep (2 * z + 1) = 3 * z + 2 := by
  have h := adaptive_odd_shift 1 (z + 1) (by omega)
  simp only [Function.iterate_one, pow_one] at h
  rw [show 2 * (z + 1) - 1 = 2 * z + 1 by omega,
    show 3 * (z + 1) - 1 = 3 * z + 2 by omega] at h
  exact h

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Case `q ≡ 1 mod 4`: the lower representative `C/2 - 1` reaches `y`. -/
theorem caseOne_low {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ (m + 1) * t) :
    shortcutStep^[m + 2] (2 ^ m * t - 1) = y := by
  rw [iterate_succ_apply', iterate_succ_apply', adaptive_odd_shift m t ht.pos]
  have h3 : 3 * (3 ^ m * t) = 4 * y + 1 := by rw [hy]; ring
  generalize 3 ^ m * t = a at h3 ⊢
  obtain ⟨z, hz⟩ : ∃ z, a - 1 = 2 * (2 * z + 1) := ⟨(a - 3) / 4, by omega⟩
  rw [hz, stepEven, stepOdd]
  omega

/-- Case `q ≡ 1 mod 4`: the upper representative `2C - 1` reaches `9y + 2`. -/
theorem caseOne_high {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ (m + 1) * t) :
    shortcutStep^[m + 4] (2 ^ (m + 2) * t - 1) = 9 * y + 2 := by
  rw [show m + 4 = (m + 2) + 1 + 1 by omega, iterate_succ_apply', iterate_succ_apply',
    adaptive_odd_shift (m + 2) t ht.pos]
  have h3 : 3 ^ (m + 2) * t = 3 * (4 * y + 1) := by rw [hy]; ring
  rw [h3, show 3 * (4 * y + 1) - 1 = 2 * (2 * (3 * y) + 1) by omega, stepEven, stepOdd]
  ring

/-- Case `q ≡ 3 mod 4`: the lower representative `C/2 - 1` reaches `y`. -/
theorem caseThree_low {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ m * t) :
    shortcutStep^[m + 2] (2 ^ m * t - 1) = y := by
  rw [iterate_succ_apply', iterate_succ_apply', adaptive_odd_shift m t ht.pos, ← hy,
    show 4 * y + 1 - 1 = 2 * (2 * y) by omega, stepEven, stepEven]

/-- Case `q ≡ 3 mod 4`: the upper representative `8C - 1` reaches `81y + 20`. -/
theorem caseThree_high {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ m * t) :
    shortcutStep^[m + 6] (2 ^ (m + 4) * t - 1) = 81 * y + 20 := by
  rw [show m + 6 = (m + 4) + 1 + 1 by omega, iterate_succ_apply', iterate_succ_apply',
    adaptive_odd_shift (m + 4) t ht.pos]
  have h3 : 3 ^ (m + 4) * t = 81 * (4 * y + 1) := by rw [hy]; ring
  rw [h3, show 81 * (4 * y + 1) - 1 = 2 * (2 * (81 * y + 20)) by omega, stepEven, stepEven]

/-- The open comparison in case `q ≡ 1 mod 4` is the fixed-ratio comparison
between `2^m t - 1` and `2^(m+2) t - 1`. -/
theorem caseOne_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ (m + 1) * t) :
    (P y ↔ P (9 * y + 2)) ↔ (P (2 ^ m * t - 1) ↔ P (2 ^ (m + 2) * t - 1)) := by
  rw [label hp (caseOne_low ht hy), label hp (caseOne_high ht hy)]

/-- The open comparison in case `q ≡ 3 mod 4` is the fixed-ratio comparison
between `2^m t - 1` and `2^(m+4) t - 1`. -/
theorem caseThree_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m t y : ℕ} (ht : Odd t) (hy : 4 * y + 1 = 3 ^ m * t) :
    (P y ↔ P (81 * y + 20)) ↔ (P (2 ^ m * t - 1) ↔ P (2 ^ (m + 4) * t - 1)) := by
  rw [label hp (caseThree_low ht hy), label hp (caseThree_high ht hy)]

/-- Row 12, case `q ≡ 1 mod 4`, stated in `C = 4807 + 6561k = 2^(m+1) t`. -/
theorem rowTwelve_caseOne {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k m t y : ℕ} (hC : 4807 + 6561 * k = 2 ^ (m + 1) * t) (ht : Odd t)
    (hy : 4 * y + 1 = 3 ^ (m + 1) * t) :
    (P y ↔ P (9 * y + 2)) ↔
      (P ((4807 + 6561 * k) / 2 - 1) ↔ P (2 * (4807 + 6561 * k) - 1)) := by
  have hs : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
  have hs2 : 2 ^ (m + 2) * t = 4 * (2 ^ m * t) := by ring
  have e1 : 2 ^ m * t - 1 = (4807 + 6561 * k) / 2 - 1 := by
    rw [hC, hs]; generalize 2 ^ m * t = s; omega
  have e2 : 2 ^ (m + 2) * t - 1 = 2 * (4807 + 6561 * k) - 1 := by
    rw [hC, hs, hs2]; generalize 2 ^ m * t = s; omega
  rw [caseOne_comparison hp ht hy, e1, e2]

/-- Row 12, case `q ≡ 3 mod 4`, stated in `C = 4807 + 6561k = 2^(m+1) t`. -/
theorem rowTwelve_caseThree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k m t y : ℕ} (hC : 4807 + 6561 * k = 2 ^ (m + 1) * t) (ht : Odd t)
    (hy : 4 * y + 1 = 3 ^ m * t) :
    (P y ↔ P (81 * y + 20)) ↔
      (P ((4807 + 6561 * k) / 2 - 1) ↔ P (8 * (4807 + 6561 * k) - 1)) := by
  have hs : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
  have hs4 : 2 ^ (m + 4) * t = 16 * (2 ^ m * t) := by ring
  have e1 : 2 ^ m * t - 1 = (4807 + 6561 * k) / 2 - 1 := by
    rw [hC, hs]; generalize 2 ^ m * t = s; omega
  have e2 : 2 ^ (m + 4) * t - 1 = 8 * (4807 + 6561 * k) - 1 := by
    rw [hC, hs, hs4]; generalize 2 ^ m * t = s; omega
  rw [caseThree_comparison hp ht hy, e1, e2]

/-- The three representatives have bounded ratio to the parent `B = 3376 + 4608k`,
uniformly in `k` (hence in `h`). -/
theorem rowTwelve_sizes (k : ℕ) :
    (4807 + 6561 * k) / 2 - 1 < 3376 + 4608 * k ∧
      2 * (4807 + 6561 * k) - 1 < 3 * (3376 + 4608 * k) ∧
      8 * (4807 + 6561 * k) - 1 < 12 * (3376 + 4608 * k) := by
  omega

#print axioms caseOne_comparison
#print axioms caseThree_comparison
#print axioms rowTwelve_caseOne
#print axioms rowTwelve_caseThree
#print axioms rowTwelve_sizes

end CollatzConjecture.TriplingClockFourRowTwelveFixedRatio
