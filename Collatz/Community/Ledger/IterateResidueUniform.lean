import Mathlib
import Collatz.Community.Ledger.InverseTreeAverage
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # The iterates are equidistributed modulo powers of two

`T = shortcutStep`. A start `n` below `2^(k+j)` is determined by the pair
`(n mod 2^k, T^k n mod 2^j)`, and every pair occurs: for `m = n + 2^k d` the affine formula
`T^k m = T^k n + 3^e d` (`InverseTreeAverage.iterate_add`) and `gcd (3^e, 2^j) = 1` give
`2^j ∣ d` when the two iterates agree modulo `2^j`.

* `eq_of_mod_eq`: the pair determines the start;
* `card_fiber`: each residue `b` modulo `2^j` is the value of `T^k n mod 2^j` for exactly `2^k`
  starts `n < 2^(k+j)`, so `T^k` preserves the uniform distribution on residues;
* `exists_unique_start`: each pair `(r, b)` with `r < 2^k`, `b < 2^j` comes from exactly one
  start below `2^(k+j)`;
* `iterate_add_mod`: `T^k n mod 2^j` has period `2^(k+j)` in `n`;
* `tendsto_fraction`: each class `b` modulo `2^j` has natural density `1 / 2^j`;
* `card_fiber_inter`, `tendsto_fraction_inter`: for `i ≤ k` the residue of `n` modulo `2^i` and
  the residue of `T^k n` modulo `2^j` are independent (exact mixing at finite level). -/

namespace CollatzConjecture.IterateResidueUniform

open CollatzConjecture Finset TerrasBadCount

theorem iterate_add_mod (k j n : ℕ) :
    shortcutStep^[k] (n + 2 ^ (k + j)) % 2 ^ j = shortcutStep^[k] n % 2 ^ j := by
  have e : (2 : ℕ) ^ (k + j) = 2 ^ k * 2 ^ j := pow_add 2 k j
  rw [e, InverseTreeAverage.iterate_add, Nat.add_mul_mod_self_right]

theorem eq_of_le {k j n m : ℕ} (hm : m < 2 ^ (k + j)) (hle : n ≤ m)
    (h1 : n % 2 ^ k = m % 2 ^ k)
    (h2 : shortcutStep^[k] n % 2 ^ j = shortcutStep^[k] m % 2 ^ j) : n = m := by
  have h1' : Nat.ModEq (2 ^ k) n m := h1
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 h1'
  have hmd : m = n + 2 ^ k * d := by omega
  have hdlt : d < 2 ^ j := by
    have e : (2 : ℕ) ^ (k + j) = 2 ^ k * 2 ^ j := pow_add 2 k j
    rw [e, hmd] at hm
    have h3 : 2 ^ k * d < 2 ^ k * 2 ^ j := lt_of_le_of_lt (Nat.le_add_left _ _) hm
    exact Nat.lt_of_mul_lt_mul_left h3
  have hit := InverseTreeAverage.iterate_add k n d
  rw [← hmd] at hit
  rw [hit] at h2
  have h2' : Nat.ModEq (2 ^ j) (shortcutStep^[k] n) (shortcutStep^[k] n + 3 ^ odd k n * d) := h2
  have hdvd : 2 ^ j ∣ 3 ^ odd k n * d := by
    have h4 := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h2'
    rwa [Nat.add_sub_cancel_left] at h4
  have hcop : Nat.Coprime (2 ^ j) (3 ^ odd k n) := Nat.Coprime.pow j (odd k n) (by norm_num)
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) hdlt
  rw [hmd, hd0, Nat.mul_zero, Nat.add_zero]

/-- A start below `2^(k+j)` is determined by its residue modulo `2^k` and the residue of its
`k`-th iterate modulo `2^j`. -/
theorem eq_of_mod_eq {k j n m : ℕ} (hn : n < 2 ^ (k + j)) (hm : m < 2 ^ (k + j))
    (h1 : n % 2 ^ k = m % 2 ^ k)
    (h2 : shortcutStep^[k] n % 2 ^ j = shortcutStep^[k] m % 2 ^ j) : n = m := by
  rcases le_total n m with hle | hle
  · exact eq_of_le hm hle h1 h2
  · exact (eq_of_le hn hle h1.symm h2.symm).symm

/-- The starts below `2^(k+j)` whose `k`-th iterate is `b` modulo `2^j`. -/
def fiber (k j b : ℕ) : Finset ℕ :=
  (range (2 ^ (k + j))).filter fun n => shortcutStep^[k] n % 2 ^ j = b

theorem mem_fiber {k j b n : ℕ} :
    n ∈ fiber k j b ↔ n < 2 ^ (k + j) ∧ shortcutStep^[k] n % 2 ^ j = b := by
  unfold fiber
  rw [mem_filter, mem_range]

theorem injOn_fiber (k j b : ℕ) : Set.InjOn (fun n : ℕ => n % 2 ^ k) (fiber k j b : Set ℕ) := by
  intro n hn m hm h
  have hn' := mem_fiber.1 (mem_coe.1 hn)
  have hm' := mem_fiber.1 (mem_coe.1 hm)
  exact eq_of_mod_eq hn'.1 hm'.1 h (hn'.2.trans hm'.2.symm)

theorem card_fiber_le (k j b : ℕ) : (fiber k j b).card ≤ 2 ^ k := by
  have hP : 0 < 2 ^ k := by positivity
  calc (fiber k j b).card = ((fiber k j b).image fun n => n % 2 ^ k).card :=
        (card_image_of_injOn (injOn_fiber k j b)).symm
    _ ≤ (range (2 ^ k)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨n, _, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (Nat.mod_lt n hP)
    _ = 2 ^ k := card_range _

theorem sum_card_fiber (k j : ℕ) : ∑ b ∈ range (2 ^ j), (fiber k j b).card = 2 ^ (k + j) := by
  have hP : 0 < 2 ^ j := by positivity
  have h := card_eq_sum_card_fiberwise (s := range (2 ^ (k + j))) (t := range (2 ^ j))
    (f := fun n => shortcutStep^[k] n % 2 ^ j) (fun n _ => mem_range.2 (Nat.mod_lt _ hP))
  rw [card_range] at h
  exact h.symm

/-- **Equidistribution.** Each residue `b` modulo `2^j` is the value of `T^k n` modulo `2^j` for
exactly `2^k` of the starts `n < 2^(k+j)`. -/
theorem card_fiber (k j : ℕ) {b : ℕ} (hb : b < 2 ^ j) : (fiber k j b).card = 2 ^ k := by
  have hle : ∀ b ∈ range (2 ^ j), (fiber k j b).card ≤ 2 ^ k := fun b _ => card_fiber_le k j b
  have hsum : ∑ b ∈ range (2 ^ j), (fiber k j b).card = ∑ _b ∈ range (2 ^ j), 2 ^ k := by
    rw [sum_card_fiber, sum_const, card_range, smul_eq_mul]
    ring
  exact (sum_eq_sum_iff_of_le hle).1 hsum b (mem_range.2 hb)

/-- **The pair `(n mod 2^k, T^k n mod 2^j)` is a bijection.** Each `r < 2^k` and `b < 2^j` come
from exactly one start `n < 2^(k+j)`. -/
theorem exists_unique_start {k j r b : ℕ} (hr : r < 2 ^ k) (hb : b < 2 ^ j) :
    ∃! n, n < 2 ^ (k + j) ∧ n % 2 ^ k = r ∧ shortcutStep^[k] n % 2 ^ j = b := by
  have hP : 0 < 2 ^ k := by positivity
  have hcard : ((fiber k j b).image fun n => n % 2 ^ k).card = 2 ^ k := by
    rw [card_image_of_injOn (injOn_fiber k j b), card_fiber k j hb]
  have himg : ((fiber k j b).image fun n => n % 2 ^ k) = range (2 ^ k) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, _, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (Nat.mod_lt n hP)
    · rw [hcard, card_range]
  have hrmem : r ∈ (fiber k j b).image fun n => n % 2 ^ k := by
    rw [himg]
    exact mem_range.2 hr
  obtain ⟨n, hn, hnr⟩ := mem_image.1 hrmem
  have hnr' : n % 2 ^ k = r := hnr
  have hn' := mem_fiber.1 hn
  refine ⟨n, ⟨hn'.1, hnr', hn'.2⟩, ?_⟩
  rintro m ⟨hm1, hm2, hm3⟩
  exact eq_of_mod_eq hm1 hn'.1 (hm2.trans hnr'.symm) (hm3.trans hn'.2.symm)

/-! ## Natural density -/

open Filter Topology in
/-- **Density.** For `b < 2 ^ j` the positive `n` with `shortcutStep^[k] n ≡ b (mod 2 ^ j)` have
natural density `1 / 2 ^ j`. -/
theorem tendsto_fraction (k j : ℕ) {b : ℕ} (hb : b < 2 ^ j) :
    Tendsto (positiveStartsFraction fun n => shortcutStep^[k] n % 2 ^ j = b) atTop
      (𝓝 ((1 : ℝ) / 2 ^ j)) := by
  have hm : 0 < 2 ^ (k + j) := by positivity
  have h := StoppingTimeDensity.tendsto_of_periodic_range
    (fun n => shortcutStep^[k] n % 2 ^ j = b) (2 ^ (k + j)) hm
    (fun n => by
      show shortcutStep^[k] (n + 2 ^ (k + j)) % 2 ^ j = b ↔ shortcutStep^[k] n % 2 ^ j = b
      rw [iterate_add_mod k j n])
  have hc : ((range (2 ^ (k + j))).filter fun n => shortcutStep^[k] n % 2 ^ j = b).card =
      2 ^ k := card_fiber k j hb
  rw [hc] at h
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have e : (1 : ℝ) / 2 ^ j = ((2 ^ k : ℕ) : ℝ) / ((2 ^ (k + j) : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    first
      | (rw [div_eq_div_iff h2j (mul_ne_zero h2k h2j)]; ring)
      | field_simp
  rw [e]
  exact h

/-! ## Independence of the low bits of `n` and of `T^k n` -/

/-- **Exact independence.** For `i ≤ k`, `a < 2^i` and `b < 2^j`, exactly `2^(k-i)` starts
`n < 2^(k+j)` have `n ≡ a (mod 2^i)` and `T^k n ≡ b (mod 2^j)`. -/
theorem card_fiber_inter {i k : ℕ} (hik : i ≤ k) (j : ℕ) {a b : ℕ} (ha : a < 2 ^ i)
    (hb : b < 2 ^ j) : ((fiber k j b).filter fun n => n % 2 ^ i = a).card = 2 ^ (k - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Nat.add_sub_cancel_left]
  have hpi : 0 < 2 ^ i := by positivity
  have hsplit : 2 ^ (i + d) = 2 ^ i * 2 ^ d := pow_add 2 i d
  have hdvd : 2 ^ i ∣ 2 ^ (i + d) := ⟨2 ^ d, hsplit⟩
  have himg : ((fiber (i + d) j b).filter fun n => n % 2 ^ i = a).image
      (fun n => n % 2 ^ (i + d)) = (range (2 ^ d)).image fun q => a + 2 ^ i * q := by
    ext r
    rw [mem_image, mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn2 : n % 2 ^ i = a := (mem_filter.1 hn).2
      have h1 : n % 2 ^ (i + d) % 2 ^ i = a := by
        rw [Nat.mod_mod_of_dvd n hdvd]
        exact hn2
      have h2 : n % 2 ^ (i + d) < 2 ^ i * 2 ^ d := by
        rw [← hsplit]
        exact Nat.mod_lt n (by positivity)
      have h3 := Nat.mod_add_div (n % 2 ^ (i + d)) (2 ^ i)
      rw [h1] at h3
      exact ⟨n % 2 ^ (i + d) / 2 ^ i, mem_range.2 (Nat.div_lt_of_lt_mul h2), h3⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : q + 1 ≤ 2 ^ d := mem_range.1 hq
      have hlt : a + 2 ^ i * q < 2 ^ (i + d) := by
        have h1 : 2 ^ i * (q + 1) ≤ 2 ^ i * 2 ^ d := Nat.mul_le_mul_left _ hq'
        have h2 : 2 ^ i * (q + 1) = 2 ^ i * q + 2 ^ i := by ring
        rw [hsplit]
        omega
      obtain ⟨n, ⟨hn1, hn2, hn3⟩, -⟩ := exists_unique_start (k := i + d) (j := j) hlt hb
      have hmod : n % 2 ^ i = a := by
        rw [← Nat.mod_mod_of_dvd n hdvd, hn2, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt ha
      exact ⟨n, mem_filter.2 ⟨mem_fiber.2 ⟨hn1, hn3⟩, hmod⟩, hn2⟩
  have hinj : Set.InjOn (fun n : ℕ => n % 2 ^ (i + d))
      (((fiber (i + d) j b).filter fun n => n % 2 ^ i = a : Finset ℕ) : Set ℕ) :=
    (injOn_fiber (i + d) j b).mono (coe_subset.2 (filter_subset _ _))
  have hinj2 : Function.Injective fun q : ℕ => a + 2 ^ i * q := by
    intro q q' h
    have h' : a + 2 ^ i * q = a + 2 ^ i * q' := h
    exact Nat.eq_of_mul_eq_mul_left hpi (Nat.add_left_cancel h')
  rw [← card_image_of_injOn hinj, himg, card_image_of_injective _ hinj2, card_range]

open Filter Topology in
/-- Density form: for `i ≤ k` the positive `n` with `n ≡ a (mod 2^i)` and
`T^k n ≡ b (mod 2^j)` have natural density `1 / 2^(i+j)`, the product of the two densities. -/
theorem tendsto_fraction_inter {i k : ℕ} (hik : i ≤ k) (j : ℕ) {a b : ℕ} (ha : a < 2 ^ i)
    (hb : b < 2 ^ j) :
    Tendsto (positiveStartsFraction fun n => n % 2 ^ i = a ∧ shortcutStep^[k] n % 2 ^ j = b)
      atTop (𝓝 ((1 : ℝ) / 2 ^ (i + j))) := by
  have hcard := card_fiber_inter hik j ha hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Nat.add_sub_cancel_left] at hcard
  have hm : 0 < 2 ^ (i + d + j) := by positivity
  have hper1 : ∀ n, (n + 2 ^ (i + d + j)) % 2 ^ i = n % 2 ^ i := by
    intro n
    rw [show 2 ^ (i + d + j) = 2 ^ i * 2 ^ (d + j) by ring, Nat.add_mul_mod_self_left]
  have h := StoppingTimeDensity.tendsto_of_periodic_range
    (fun n => n % 2 ^ i = a ∧ shortcutStep^[i + d] n % 2 ^ j = b) (2 ^ (i + d + j)) hm
    (fun n => by
      show (n + 2 ^ (i + d + j)) % 2 ^ i = a ∧
          shortcutStep^[i + d] (n + 2 ^ (i + d + j)) % 2 ^ j = b ↔
        n % 2 ^ i = a ∧ shortcutStep^[i + d] n % 2 ^ j = b
      rw [iterate_add_mod (i + d) j n, hper1 n])
  have hc : ((range (2 ^ (i + d + j))).filter
      fun n => n % 2 ^ i = a ∧ shortcutStep^[i + d] n % 2 ^ j = b).card = 2 ^ d := by
    refine Eq.trans (congrArg Finset.card ?_) hcard
    ext n
    simp only [mem_filter, mem_fiber, mem_range]
    tauto
  rw [hc] at h
  have e : (1 : ℝ) / 2 ^ (i + j) = ((2 ^ d : ℕ) : ℝ) / ((2 ^ (i + d + j) : ℕ) : ℝ) := by
    push_cast
    have h1 : (2 : ℝ) ^ (i + j) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (i + d + j) ≠ 0 := by positivity
    first
      | (rw [div_eq_div_iff h1 h2]; ring)
      | (field_simp; ring)
      | field_simp
  rw [e]
  exact h

end CollatzConjecture.IterateResidueUniform
