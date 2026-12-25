import Mathlib
import Collatz.Community.Ledger.InverseTreeAverage
import Collatz.Community.Ledger.CycleBoundsTwoPow33

/-! # At most `2^k` points of period `k`

`T = shortcutStep`. A point fixed by `T^k`, `k > 0`, is determined by its residue modulo `2^k`:
for `m = n + 2^k d` the affine formula `T^k (n + 2^k d) = T^k n + 3^e d`
(`InverseTreeAverage.iterate_add`) turns `T^k n = n`, `T^k m = m` into `2^k d = 3^e d`, and
`3^e ≠ 2^k`.

* `eq_of_fixed_of_mod_eq`: two fixed points of `T^k` that agree modulo `2^k` are equal;
* `card_fixed_le`, `finite_fixed`, `ncard_fixed_le`: `T^k` has at most `2^k` fixed points, so
  there are finitely many cycles of each length;
* `fixed_small`: for `0 < k < 301994` the fixed points of `T^k` are `0`, `1`, `2` only
  (from `CycleBoundsTwoPow33.period_ge`). -/

namespace CollatzConjecture.PeriodicPointCount

open CollatzConjecture Finset TerrasBadCount

theorem three_pow_ne_two_pow {k : ℕ} (hk : 0 < k) (e : ℕ) : 3 ^ e ≠ 2 ^ k := by
  intro h
  have h3 : 3 ^ e % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    exact Nat.mul_mod_left _ _
  rw [h, h2] at h3
  exact absurd h3 (by norm_num)

theorem eq_of_fixed_of_le {k n m : ℕ} (hk : 0 < k) (hn : shortcutStep^[k] n = n)
    (hm : shortcutStep^[k] m = m) (h : n % 2 ^ k = m % 2 ^ k) (hle : n ≤ m) : n = m := by
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 h
  have hmd : m = n + 2 ^ k * d := by omega
  have h1 := InverseTreeAverage.iterate_add k n d
  rw [← hmd, hm, hn] at h1
  have h2 : 2 ^ k * d = 3 ^ odd k n * d := by omega
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [hmd, h0, Nat.mul_zero, Nat.add_zero]
  · exact absurd (Nat.eq_of_mul_eq_mul_right hpos h2).symm (three_pow_ne_two_pow hk _)

/-- Two points fixed by `T^k`, `k > 0`, that agree modulo `2^k` are equal. -/
theorem eq_of_fixed_of_mod_eq {k n m : ℕ} (hk : 0 < k) (hn : shortcutStep^[k] n = n)
    (hm : shortcutStep^[k] m = m) (h : n % 2 ^ k = m % 2 ^ k) : n = m := by
  rcases le_total n m with hle | hle
  · exact eq_of_fixed_of_le hk hn hm h hle
  · exact (eq_of_fixed_of_le hk hm hn h.symm hle).symm

/-- A finite set of fixed points of `T^k`, `k > 0`, has at most `2^k` elements. -/
theorem card_fixed_le {k : ℕ} (hk : 0 < k) (s : Finset ℕ)
    (hs : ∀ n ∈ s, shortcutStep^[k] n = n) : s.card ≤ 2 ^ k := by
  have hP : 0 < 2 ^ k := by positivity
  have hmaps : ∀ n ∈ s, n % 2 ^ k ∈ range (2 ^ k) := fun n _ => mem_range.2 (Nat.mod_lt n hP)
  have hinj : ∀ n ∈ s, ∀ m ∈ s, n % 2 ^ k = m % 2 ^ k → n = m :=
    fun n hn m hm h => eq_of_fixed_of_mod_eq hk (hs n hn) (hs m hm) h
  calc s.card ≤ (range (2 ^ k)).card :=
        card_le_card_of_injOn (fun n => n % 2 ^ k) hmaps hinj
    _ = 2 ^ k := card_range _

/-- `T^k`, `k > 0`, has finitely many fixed points. -/
theorem finite_fixed {k : ℕ} (hk : 0 < k) : {n : ℕ | shortcutStep^[k] n = n}.Finite := by
  have hP : 0 < 2 ^ k := by positivity
  refine Set.Finite.of_finite_image (f := fun n : ℕ => n % 2 ^ k)
    ((Set.finite_Iio (2 ^ k)).subset ?_) ?_
  · rintro _ ⟨n, _, rfl⟩
    exact Nat.mod_lt n hP
  · intro n hn m hm h
    exact eq_of_fixed_of_mod_eq hk hn hm h

/-- `T^k`, `k > 0`, has at most `2^k` fixed points. -/
theorem ncard_fixed_le {k : ℕ} (hk : 0 < k) :
    {n : ℕ | shortcutStep^[k] n = n}.ncard ≤ 2 ^ k := by
  rw [Set.ncard_eq_toFinset_card _ (finite_fixed hk)]
  exact card_fixed_le hk _ fun n hn => by simpa using hn

theorem iterate_one (j : ℕ) : shortcutStep^[j] 1 = 1 ∨ shortcutStep^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h, shortcutStep_one]
      exact Or.inr rfl
    · rw [h, shortcutStep_two]
      exact Or.inl rfl

/-- For `0 < k < 301994` the only fixed points of `T^k` are `0`, `1` and `2`. -/
theorem fixed_small {k n : ℕ} (hk : 0 < k) (hk' : k < 301994) (h : shortcutStep^[k] n = n) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact Or.inl h0
  · right
    have hex : ∃ a < k, shortcutStep^[a] n = 1 := by
      by_contra hcon
      push Not at hcon
      exact absurd (CycleBoundsTwoPow33.period_ge hk hn h hcon) (by omega)
    obtain ⟨a, ha, h1⟩ := hex
    have h2 : shortcutStep^[k - a] (shortcutStep^[a] n) = n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
      exact h
    rw [h1] at h2
    rw [← h2]
    exact iterate_one (k - a)

end CollatzConjecture.PeriodicPointCount
