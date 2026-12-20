import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity
import Collatz.Community.Ledger.IterateOddModulusChain

/-! # Iterates are equidistributed modulo numbers coprime to `6`

`T = shortcutStep`. For `M` coprime to `6`, both branches `x ↦ x / 2` and `x ↦ (3 x + 1) / 2` are
bijections of `ℤ / M`, so the Markov chain of `IterateOddModulusChain` keeps the uniform
distribution:

* `card_odd_preimage`: for `M` coprime to `3`, each class `c` modulo `M` has exactly one `r` with
  `3 r + 1 ≡ c (mod M)`;
* `cnt_eq_two_pow`: for every `k` and every class `y` modulo `M`, exactly `2^k` of the starts
  `n < 2^k M` (one full period) have `T^k n ≡ y (mod M)`;
* `card_mod_and_parity`: over the double period `2^(k+1) M`, each pair (class modulo `M`,
  parity) of `T^k n` is taken exactly `2^k` times, so `T^k n` is equidistributed modulo `2 M`;
* `tendsto_fraction_uniform`: the starts with `T^k n ≡ y (mod M)` have natural density `1 / M`.

The hypothesis on `3` is needed: `T n` is never divisible by `3` for odd `n`, and
`IterateModThreeCount` gives the exact distribution modulo `3`. Powers of `2` are treated in
`IterateResidueUniform`. These are statements about each fixed `k`; they say nothing about a
single orbit. -/

namespace CollatzConjecture.IterateCoprimeSixUniform

open CollatzConjecture Finset

/-- For `M` coprime to `3`, the map `r ↦ 3 r + 1` is a bijection of the classes modulo `M`. -/
theorem card_odd_preimage {M : ℕ} (hM : 0 < M) (h3 : Nat.Coprime M 3) {c : ℕ} (hc : c < M) :
    ((range M).filter fun r => (3 * r + 1) % M = c).card = 1 := by
  have hinj : Set.InjOn (fun r => (3 * r + 1) % M) (range M : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := mem_range.1 (mem_coe.1 ha)
    have hb' : b < M := mem_range.1 (mem_coe.1 hb)
    have h1 : Nat.ModEq M (3 * a + 1) (3 * b + 1) := hab
    have h2 : Nat.ModEq M (3 * a) (3 * b) := Nat.ModEq.add_right_cancel' 1 h1
    have h4 : Nat.ModEq M a b := Nat.ModEq.cancel_left_of_coprime h3 h2
    exact Nat.ModEq.eq_of_lt_of_lt h4 ha' hb'
  have himg : (range M).image (fun r => (3 * r + 1) % M) = range M := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (Nat.mod_lt _ hM)
    · exact (card_image_of_injOn hinj).ge
  have hcm : c ∈ (range M).image (fun r => (3 * r + 1) % M) := by
    rw [himg]
    exact mem_range.2 hc
  obtain ⟨r, hr, hrc⟩ := mem_image.1 hcm
  rw [card_eq_one]
  refine ⟨r, ?_⟩
  ext s
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hs, hsc⟩
    exact hinj (mem_coe.2 hs) (mem_coe.2 hr) (hsc.trans hrc.symm)
  · intro hsr
    rw [hsr]
    exact ⟨hr, hrc⟩

/-- **Exact equidistribution.** For `M` coprime to `6`, every class modulo `M` is the value of
`T^k n` for exactly `2^k` starts `n < 2^k M`. -/
theorem cnt_eq_two_pow {M : ℕ} (hM : M % 2 = 1) (h3 : Nat.Coprime M 3) (k : ℕ) :
    ∀ y, y < M → IterateOddModulusChain.cnt M k y = 2 ^ k := by
  have hM0 : 0 < M := by omega
  induction k with
  | zero =>
    intro y hy
    rw [IterateOddModulusChain.cnt_zero hy, pow_zero]
  | succ k ih =>
    intro y hy
    have hc : 2 * y % M < M := Nat.mod_lt _ hM0
    have hs : ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
        IterateOddModulusChain.cnt M k r =
        ∑ _r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M), 2 ^ k :=
      sum_congr rfl (fun r hr => ih r (mem_range.1 (mem_filter.1 hr).1))
    rw [IterateOddModulusChain.cnt_succ hM k hy, ih _ hc, hs, sum_const,
      card_odd_preimage hM0 h3 hc, pow_succ]
    first | ring | (simp; ring) | simp [mul_two]

/-- Over the double period, each pair (class modulo `M`, parity) of `T^k n` is taken exactly
`2^k` times. -/
theorem card_mod_and_parity {M : ℕ} (hM : M % 2 = 1) (h3 : Nat.Coprime M 3) (k : ℕ) {y : ℕ}
    (hy : y < M) {p : ℕ} (hp : p < 2) :
    ((range (2 ^ k * M + 2 ^ k * M)).filter fun n =>
      shortcutStep^[k] n % M = y ∧ shortcutStep^[k] n % 2 = p).card = 2 ^ k := by
  rw [IterateOddModulusChain.card_parity hM k y hp, cnt_eq_two_pow hM h3 k y hy]

open Filter Topology in
/-- For `M` coprime to `6`, the starts with `T^k n ≡ y (mod M)` have natural density `1 / M`. -/
theorem tendsto_fraction_uniform {M : ℕ} (hM : M % 2 = 1) (h3 : Nat.Coprime M 3) (k : ℕ)
    {y : ℕ} (hy : y < M) :
    Tendsto (positiveStartsFraction fun n => shortcutStep^[k] n % M = y) atTop
      (𝓝 (1 / (M : ℝ))) := by
  have hM0 : 0 < M := by omega
  have h := IterateOddModulusChain.tendsto_fraction hM0 k y
  rw [cnt_eq_two_pow hM h3 k y hy] at h
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ((2 ^ k : ℕ) : ℝ) / ((2 ^ k * M : ℕ) : ℝ) = 1 / (M : ℝ) := by
    push_cast
    first
      | (rw [div_eq_div_iff (mul_ne_zero h2 hMr) hMr]; ring)
      | (field_simp; ring)
      | field_simp
  rw [e] at h
  exact h

end CollatzConjecture.IterateCoprimeSixUniform
