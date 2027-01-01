import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.LowerCash150
import Collatz.Community.Ledger.BoundedEvenRunsPayment
import Collatz.Community.Ledger.BoundedEvenRunsSync
import Collatz.Community.Ledger.BoundedEvenRunsSurvival
import Collatz.Community.Ledger.BoundedEvenRunsFalls
import Collatz.Community.Ledger.BoundedEvenRunsMembers

/-!
# The bounded-even-run family, assembled (n-0aa4d8554e)

`family`: for every height `h ≥ 400` and every choice of one-odd-triple residues
`r j ∈ {4, 2, 5} (mod 8)` on the `b = ⌊2h/15⌋` free triples, there is a deep-tower member
`v = 2 ^ h w = 17 + 243 k`, `B = 10 + 144 k`, `X = 3 ^ (h+2) w - 1`, with that parity word, for
which simultaneously

1. **payment** at the clock `n = 3 (⌊h/3⌋ + b)`: `196609 T^n X ≤ B`;
2. **synchronisation**: every contact `T^i (3 ^ (h+2-j) w - 1) = T^l X` with `j ≤ h + 2`,
   `i, l ≤ n` has `i = l` and exactly `j` more odd steps on the shifted arm;
3. **rows 0 and 12172 fall**: `4 B - 1` and `2 v - 1` drop strictly at clocks `h + n` and
   `h + n - 5`, each start at least `2 ^ (clock - 1)`;
4. **row 13203 survives**: `v / 4 - 1 ≤ T^i (v / 4 - 1)` for every `i ≤ log₂ (v/4 - 1) + 1`;
5. **the gate** `Q(B)`: `P B ↔ P (9 B - 1)` for every shortcut-invariant `P` with
   `P y ↔ P 1` on `0 < y < B` (`gate`: lower arm by `LowerCash150.lower_cash`, upper arm
   `9 B - 1 → X` at clock `h + 4` (`upper_walk`) and then the payment).

It composes `BoundedEvenRunsMembers.exists_member`, `BoundedEvenRunsPayment.payment`,
`BoundedEvenRunsSync.sync`, `BoundedEvenRunsFalls.falls` and
`BoundedEvenRunsSurvival.survives_part`, plus `LowerCash150.lower_cash` for the gate.

Not proved here: that these three row tests are the literal sparse test (the 18,822-row
reduction n-68fcdc70c5), so membership of these `B` in `S` rests on that note; and the gate is
proved under the small-value rule at `B`, which is the sparse interval's job.
-/

namespace CollatzConjecture.BoundedEvenRunsFamily

open Function

/-- Invariant labels are constant along orbits. -/
theorem iterate_inv {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (s n : ℕ), P n ↔ P (shortcutStep^[s] n)
  | 0, _ => Iff.rfl
  | s + 1, n => by
    rw [iterate_succ_apply]
    exact (hp n).trans (iterate_inv hp s _)

/-- The upper arm `9 B - 1` reaches the tower exit `X` at clock `h + 4`. -/
theorem upper_walk {h w k : ℕ} (hv : 2 ^ h * w = 17 + 243 * k) :
    shortcutStep^[h + 4] (9 * (10 + 144 * k) - 1) = 3 ^ (h + 2) * w - 1 := by
  have entry : shortcutStep^[2] (9 * (10 + 144 * k) - 1) = 2 ^ (h + 2) * w - 1 := by
    show shortcutStep (shortcutStep (9 * (10 + 144 * k) - 1)) = _
    rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega,
      shortcutStep_of_mod_two_eq_one (n := 89 + 1296 * k) (by omega),
      show (3 * (89 + 1296 * k) + 1) / 2 = 134 + 1944 * k by omega,
      shortcutStep_of_mod_two_eq_zero (n := 134 + 1944 * k) (by omega)]
    have : 2 ^ (h + 2) * w = 4 * (17 + 243 * k) := by rw [pow_add, ← hv]; ring
    omega
  rw [show h + 4 = (h + 2) + 2 by ring, iterate_add_apply, entry,
    shortcutIterate_two_pow_mul_sub_one]

/-- **The gate `Q(B)` on every member of the family**, under the strict small-value rule at `B`:
the lower arm pays by `LowerCash150.lower_cash`, the upper arm through `X` by
`BoundedEvenRunsPayment.payment` at clock `h + 4 + n`. -/
theorem gate {h w k y : ℕ} (hh : 400 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (free : ∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
      BoundedEvenRunsPayment.OneOddTriple (shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1)))
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have pay := BoundedEvenRunsPayment.payment hh hv pre free
  have hdvd : 2 ^ 230 ∣ 17 + 243 * k := by
    rw [← hv]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) w
  have hcash := LowerCash150.lower_cash hdvd
  clear hdvd
  have hpos := shortcutIterate_pos (n := 10 + 144 * k) (by positivity) 150
  have hlow : P (10 + 144 * k) ↔ P 1 := by
    have hlt : shortcutStep^[150] (10 + 144 * k) < 10 + 144 * k := by
      generalize shortcutStep^[150] (10 + 144 * k) = X at hcash hpos ⊢
      omega
    exact (iterate_inv hp 150 _).trans (below _ hpos hlt)
  have hX0 : 0 < 3 ^ (h + 2) * w - 1 := by
    have wne : w ≠ 0 := by rintro rfl; simp at hv; omega
    have : 9 ≤ 3 ^ (h + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 9 ≤ 3 ^ (h + 2) * w := le_mul_of_le_of_one_le this (Nat.one_le_iff_ne_zero.mpr wne)
    omega
  have hup : P (9 * (10 + 144 * k) - 1) ↔ P 1 := by
    have e := iterate_inv hp (h + 4) (9 * (10 + 144 * k) - 1)
    rw [upper_walk hv] at e
    have hn := shortcutIterate_pos hX0 (3 * (h / 3 + 2 * h / 15))
    have e2 := iterate_inv hp (3 * (h / 3 + 2 * h / 15)) (3 ^ (h + 2) * w - 1)
    have hlt : shortcutStep^[3 * (h / 3 + 2 * h / 15)] (3 ^ (h + 2) * w - 1) < 10 + 144 * k := by
      generalize shortcutStep^[3 * (h / 3 + 2 * h / 15)] (3 ^ (h + 2) * w - 1) = x at pay hn ⊢
      omega
    exact e.trans (e2.trans (below _ hn hlt))
  exact hlow.trans hup.symm

theorem family {h : ℕ} (hh : 400 ≤ h) (r : ℕ → ℕ)
    (hr : ∀ j, r j % 8 = 4 ∨ r j % 8 = 2 ∨ r j % 8 = 5) :
    ∃ w k : ℕ,
      2 ^ h * w = 17 + 243 * k ∧
      (∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
        shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1) % 8 = r j % 8) ∧
      196609 * shortcutStep^[3 * (h / 3 + 2 * h / 15)] (3 ^ (h + 2) * w - 1) ≤ 10 + 144 * k ∧
      (∀ j i l, j ≤ h + 2 → i ≤ 3 * (h / 3 + 2 * h / 15) → l ≤ 3 * (h / 3 + 2 * h / 15) →
        shortcutStep^[i] (3 ^ (h + 2 - j) * w - 1) = shortcutStep^[l] (3 ^ (h + 2) * w - 1) →
        i = l ∧ shortcutOddCount i (3 ^ (h + 2 - j) * w - 1)
          = shortcutOddCount l (3 ^ (h + 2) * w - 1) + j) ∧
      (shortcutStep^[h + 6 + (3 * (h / 3 + 2 * h / 15) - 6)] (4 * (10 + 144 * k) - 1)
          < 4 * (10 + 144 * k) - 1 ∧
        shortcutStep^[h + 1 + (3 * (h / 3 + 2 * h / 15) - 6)] (2 ^ (h + 1) * w - 1)
          < 2 ^ (h + 1) * w - 1 ∧
        2 ^ (h + 5 + (3 * (h / 3 + 2 * h / 15) - 6)) ≤ 4 * (10 + 144 * k) - 1 ∧
        2 ^ (h + (3 * (h / 3 + 2 * h / 15) - 6)) ≤ 2 ^ (h + 1) * w - 1) ∧
      (∀ i, i ≤ Nat.log2 (2 ^ h * w / 4 - 1) + 1 →
        2 ^ h * w / 4 - 1 ≤ shortcutStep^[i] (2 ^ h * w / 4 - 1)) ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1))) := by
  obtain ⟨w, k, y, hv, pre, res, mlo, mhi⟩ := BoundedEvenRunsMembers.exists_member hh r
  have free8 : ∀ t, h / 3 ≤ t → t < h / 3 + 2 * h / 15 →
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 4 ∨
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 2 ∨
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 5 := by
    intro t h1 h2; rw [res t h1 h2]; exact hr t
  have free : ∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
      BoundedEvenRunsPayment.OneOddTriple (shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1)) :=
    fun j h1 h2 => BoundedEvenRunsSync.oneOdd_of_mod (free8 j h1 h2)
  exact ⟨w, k, hv, res, BoundedEvenRunsPayment.payment hh hv pre free,
    fun j i l hj hi hl meet => BoundedEvenRunsSync.sync hh pre free8 mlo hj hi hl meet,
    BoundedEvenRunsFalls.falls hh hv pre free mlo,
    BoundedEvenRunsSurvival.survives_part hh pre mlo mhi,
    fun P hp below => gate hh hv pre free hp below⟩

#print axioms family

end CollatzConjecture.BoundedEvenRunsFamily
