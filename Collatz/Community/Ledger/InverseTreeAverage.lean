import Mathlib
import Collatz.Community.Ledger.KorecDensity

/-! # The inverse tree grows like `(4/3)^k` on average

For `T = shortcutStep`, the starts `n` with `T^k n < 3^k M` number exactly `4^k M`
(`card_iterate_lt`). Equivalently (`sum_card_preimage`), the numbers of `k`-step preimages
`#{n : T^k n = a}`, summed over the targets `a < 3^k M`, give `4^k M`: a target has `(4/3)^k`
preimages of depth `k` on average over any `3^k M` consecutive targets starting at `0`
(Lagarias–Weiss 1992; Applegate–Lagarias 1995).

Proof. On a class `r + 2^k q`, `r < 2^k`, with `e` odd steps among the first `k`,
`T^k (r + 2^k q) = T^k r + 3^e q` and `T^k r < 3^e` (`KorecDensity.iterate_lt`), so
`T^k (r + 2^k q) < 3^k M` iff `q < 3^(k-e) M` (`iterate_lt_iff`). Summing `3^(k-e) M` over the
classes gives `(1 + 3)^k M` (`KorecDensity.pair_weight_sum`). -/

namespace CollatzConjecture.InverseTreeAverage

open CollatzConjecture Finset TerrasBadCount

/-- `T^k` on a class modulo `2^k`, with the slope written as a power of `3`. -/
theorem iterate_add (k r q : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * q) = shortcutStep^[k] r + 3 ^ odd k r * q := by
  have h := shortcutIterate_add_pow k r q
  rw [ParityVectorBijection.slope_eq_three_pow_sum] at h
  exact h

/-- For `r < 2^k` with `e` odd steps, `T^k (r + 2^k q) < 3^k M` iff `q < 3^(k-e) M`. -/
theorem iterate_lt_iff {k r : ℕ} (hr : r < 2 ^ k) (M q : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * q) < 3 ^ k * M ↔ q < 3 ^ (k - odd k r) * M := by
  have h0 := KorecDensity.iterate_lt k r
  rw [Nat.div_eq_of_lt hr] at h0
  have he := odd_le k r
  have hsplit : 3 ^ k = 3 ^ odd k r * 3 ^ (k - odd k r) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  rw [iterate_add, hsplit, Nat.mul_assoc]
  constructor
  · intro h
    by_contra hq
    have h1 := Nat.mul_le_mul_left (3 ^ odd k r) (not_lt.1 hq)
    omega
  · intro h
    have h1 : 3 ^ odd k r * (q + 1) ≤ 3 ^ odd k r * (3 ^ (k - odd k r) * M) :=
      Nat.mul_le_mul_left _ h
    have h2 : 3 ^ odd k r * (q + 1) = 3 ^ odd k r * q + 3 ^ odd k r := by ring
    omega

/-- A start with `T^k n < 3^k M` is below `2^k 3^k M`. -/
theorem lt_of_iterate_lt {k M n : ℕ} (h : shortcutStep^[k] n < 3 ^ k * M) :
    n < 2 ^ k * (3 ^ k * M) := by
  have h1 := le_two_pow_mul_shortcutIterate k n
  have h2 : 2 ^ k * shortcutStep^[k] n < 2 ^ k * (3 ^ k * M) :=
    mul_lt_mul_of_pos_left h (by positivity)
  omega

/-- The starts in the class `r` modulo `2^k` with `T^k n < 3^k M` number `3^(k-e) M`. -/
theorem card_fiber {k r : ℕ} (hr : r < 2 ^ k) (M : ℕ) :
    (((range (2 ^ k * (3 ^ k * M))).filter fun n => shortcutStep^[k] n < 3 ^ k * M).filter
      fun n => n % 2 ^ k = r).card = 3 ^ (k - odd k r) * M := by
  have hP : 0 < 2 ^ k := by positivity
  have himg : ((range (2 ^ k * (3 ^ k * M))).filter
      fun n => shortcutStep^[k] n < 3 ^ k * M).filter (fun n => n % 2 ^ k = r) =
      (range (3 ^ (k - odd k r) * M)).image fun q => r + 2 ^ k * q := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨⟨_, hlt⟩, hmod⟩
      have hn : r + 2 ^ k * (n / 2 ^ k) = n := by
        have h := Nat.mod_add_div n (2 ^ k)
        rw [hmod] at h
        exact h
      have hlt' : shortcutStep^[k] (r + 2 ^ k * (n / 2 ^ k)) < 3 ^ k * M := by
        rw [hn]
        exact hlt
      exact ⟨n / 2 ^ k, (iterate_lt_iff hr M _).1 hlt', hn⟩
    · rintro ⟨q, hq, rfl⟩
      have hlt := (iterate_lt_iff hr M q).2 hq
      refine ⟨⟨lt_of_iterate_lt hlt, hlt⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hinj : Function.Injective (fun q : ℕ => r + 2 ^ k * q) := fun a b h => by
    have h' : r + 2 ^ k * a = r + 2 ^ k * b := h
    exact Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel h')
  rw [himg, card_image_of_injective _ hinj, card_range]

/-- **The inverse tree has `4^k M` nodes of depth `k` above the targets below `3^k M`.** -/
theorem card_iterate_lt (k M : ℕ) :
    ((range (2 ^ k * (3 ^ k * M))).filter fun n => shortcutStep^[k] n < 3 ^ k * M).card =
      4 ^ k * M := by
  have hP : 0 < 2 ^ k := by positivity
  have hmaps : ∀ n ∈ (range (2 ^ k * (3 ^ k * M))).filter
      (fun n => shortcutStep^[k] n < 3 ^ k * M), n % 2 ^ k ∈ range (2 ^ k) :=
    fun n _ => mem_range.2 (Nat.mod_lt n hP)
  have h4 : ∑ r ∈ range (2 ^ k), 3 ^ (k - odd k r) = 4 ^ k := by
    have h := KorecDensity.pair_weight_sum 1 3 k
    simp only [one_pow, one_mul] at h
    calc ∑ r ∈ range (2 ^ k), 3 ^ (k - odd k r) = (1 + 3) ^ k := h
      _ = 4 ^ k := by norm_num
  calc ((range (2 ^ k * (3 ^ k * M))).filter fun n => shortcutStep^[k] n < 3 ^ k * M).card
      = ∑ r ∈ range (2 ^ k), (((range (2 ^ k * (3 ^ k * M))).filter
          fun n => shortcutStep^[k] n < 3 ^ k * M).filter fun n => n % 2 ^ k = r).card :=
        card_eq_sum_card_fiberwise hmaps
    _ = ∑ r ∈ range (2 ^ k), 3 ^ (k - odd k r) * M :=
        sum_congr rfl fun r hr => card_fiber (mem_range.1 hr) M
    _ = (∑ r ∈ range (2 ^ k), 3 ^ (k - odd k r)) * M := (sum_mul _ _ _).symm
    _ = 4 ^ k * M := by rw [h4]

/-- The `k`-step preimages of a target `a < 3^k M` all lie below `2^k 3^k M`. -/
theorem lt_of_iterate_eq {k M a n : ℕ} (ha : a < 3 ^ k * M) (h : shortcutStep^[k] n = a) :
    n < 2 ^ k * (3 ^ k * M) :=
  lt_of_iterate_lt (by rw [h]; exact ha)

/-- **Average preimage count.** The numbers of `k`-step preimages of the targets `a < 3^k M`
sum to `4^k M`: on average a target has `(4/3)^k` preimages of depth `k`. -/
theorem sum_card_preimage (k M : ℕ) :
    ∑ a ∈ range (3 ^ k * M),
      ((range (2 ^ k * (3 ^ k * M))).filter fun n => shortcutStep^[k] n = a).card =
      4 ^ k * M := by
  have hmaps : ∀ n ∈ (range (2 ^ k * (3 ^ k * M))).filter
      (fun n => shortcutStep^[k] n < 3 ^ k * M), shortcutStep^[k] n ∈ range (3 ^ k * M) :=
    fun n hn => mem_range.2 (mem_filter.1 hn).2
  calc ∑ a ∈ range (3 ^ k * M),
        ((range (2 ^ k * (3 ^ k * M))).filter fun n => shortcutStep^[k] n = a).card
      = ∑ a ∈ range (3 ^ k * M), (((range (2 ^ k * (3 ^ k * M))).filter
          fun n => shortcutStep^[k] n < 3 ^ k * M).filter
            fun n => shortcutStep^[k] n = a).card := by
        refine sum_congr rfl fun a ha => ?_
        congr 1
        ext n
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [h2]; exact mem_range.1 ha⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
    _ = ((range (2 ^ k * (3 ^ k * M))).filter
          fun n => shortcutStep^[k] n < 3 ^ k * M).card :=
        (card_eq_sum_card_fiberwise hmaps).symm
    _ = 4 ^ k * M := card_iterate_lt k M

/-- The targets `a < 3^k` have `4^k` preimages of depth `k` in total. -/
theorem sum_card_preimage_one (k : ℕ) :
    ∑ a ∈ range (3 ^ k),
      ((range (2 ^ k * 3 ^ k)).filter fun n => shortcutStep^[k] n = a).card = 4 ^ k := by
  have h := sum_card_preimage k 1
  simp only [mul_one] at h
  exact h

end CollatzConjecture.InverseTreeAverage
