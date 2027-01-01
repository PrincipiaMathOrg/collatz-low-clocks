import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity
import Collatz.Community.Ledger.IterateOddModulusChain

/-! # The iterates are equidistributed modulo every number coprime to `3`

`T = shortcutStep`, `N` coprime to `3` (even or odd). A start `n < 2^k N` is determined by the
pair `(n mod 2^k, T^k n mod N)`, and every pair occurs: for `m = n + 2^k d` the affine formula
`T^k m = T^k n + 3^e d` (`shortcutIterate_add_two_pow_mul`) and `gcd (3^e, N) = 1` give `N ∣ d`
when the two iterates agree modulo `N`.

* `eq_of_mod_eq`: the pair determines the start;
* `card_fiber`: each class `c` modulo `N` is the value of `T^k n mod N` for exactly `2^k` starts
  `n < 2^k N` (one full period);
* `cnt_eq_two_pow`: the same in terms of `IterateOddModulusChain.cnt`;
* `exists_unique_start`: each pair `(r, c)` with `r < 2^k`, `c < N` comes from exactly one start
  below `2^k N`;
* `tendsto_fraction`: each class modulo `N` has natural density `1 / N` among the values
  `T^k n`;
* `card_filter_pair`: exact independence. For sets `A` of residues modulo `2^k` and `C` of
  residues modulo `N`, exactly `|A| · |C|` starts `n < 2^k N` have `n mod 2^k ∈ A` and
  `T^k n mod N ∈ C`. The residue of `n` modulo `2^k` is the same as the parity word of its first
  `k` steps, so the first `k` parities are independent of `T^k n mod N`;
* `tendsto_fraction_pair`: the same as a natural density, `(|A| / 2^k) · (|C| / N)`.

This contains the case `N = 2^j` of `IterateResidueUniform` and the case `gcd (N, 6) = 1` of
`IterateCoprimeSixUniform`, which are proved there by other means (and with further statements
about independence and the Markov chain). The hypothesis on `3` cannot be dropped: modulo `3` the
distribution is not uniform (`IterateModThreeCount`). These are statements about each fixed `k`;
they say nothing about a single orbit. -/

namespace CollatzConjecture.IterateResidueEquidistribution

open CollatzConjecture Finset

theorem eq_of_le {k N n m : ℕ} (h3 : Nat.Coprime N 3) (hm : m < 2 ^ k * N) (hle : n ≤ m)
    (h1 : n % 2 ^ k = m % 2 ^ k)
    (h2 : shortcutStep^[k] n % N = shortcutStep^[k] m % N) : n = m := by
  have h1' : Nat.ModEq (2 ^ k) n m := h1
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 h1'
  have hmd : m = n + 2 ^ k * d := by omega
  have hdlt : d < N := by
    rw [hmd] at hm
    have h4 : 2 ^ k * d < 2 ^ k * N := lt_of_le_of_lt (Nat.le_add_left _ _) hm
    exact Nat.lt_of_mul_lt_mul_left h4
  have hit := shortcutIterate_add_two_pow_mul k n d
  rw [← hmd] at hit
  rw [hit] at h2
  have h2' : Nat.ModEq N (shortcutStep^[k] n)
      (shortcutStep^[k] n + 3 ^ shortcutOddCount k n * d) := h2
  have hdvd : N ∣ 3 ^ shortcutOddCount k n * d := by
    have h5 := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h2'
    rwa [Nat.add_sub_cancel_left] at h5
  have hcop : Nat.Coprime N (3 ^ shortcutOddCount k n) := Nat.Coprime.pow_right _ h3
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) hdlt
  rw [hmd, hd0, Nat.mul_zero, Nat.add_zero]

/-- A start below `2^k N` is determined by its residue modulo `2^k` and the residue of its
`k`-th iterate modulo `N`. -/
theorem eq_of_mod_eq {k N n m : ℕ} (h3 : Nat.Coprime N 3) (hn : n < 2 ^ k * N)
    (hm : m < 2 ^ k * N) (h1 : n % 2 ^ k = m % 2 ^ k)
    (h2 : shortcutStep^[k] n % N = shortcutStep^[k] m % N) : n = m := by
  rcases le_total n m with hle | hle
  · exact eq_of_le h3 hm hle h1 h2
  · exact (eq_of_le h3 hn hle h1.symm h2.symm).symm

/-- The starts below `2^k N` whose `k`-th iterate is `c` modulo `N`. -/
def fiber (k N c : ℕ) : Finset ℕ :=
  (range (2 ^ k * N)).filter fun n => shortcutStep^[k] n % N = c

theorem mem_fiber {k N c n : ℕ} :
    n ∈ fiber k N c ↔ n < 2 ^ k * N ∧ shortcutStep^[k] n % N = c := by
  unfold fiber
  rw [mem_filter, mem_range]

theorem injOn_fiber {N : ℕ} (h3 : Nat.Coprime N 3) (k c : ℕ) :
    Set.InjOn (fun n : ℕ => n % 2 ^ k) (fiber k N c : Set ℕ) := by
  intro n hn m hm h
  have hn' := mem_fiber.1 (mem_coe.1 hn)
  have hm' := mem_fiber.1 (mem_coe.1 hm)
  exact eq_of_mod_eq h3 hn'.1 hm'.1 h (hn'.2.trans hm'.2.symm)

theorem card_fiber_le {N : ℕ} (h3 : Nat.Coprime N 3) (k c : ℕ) : (fiber k N c).card ≤ 2 ^ k := by
  have hP : 0 < 2 ^ k := by positivity
  calc (fiber k N c).card = ((fiber k N c).image fun n => n % 2 ^ k).card :=
        (card_image_of_injOn (injOn_fiber h3 k c)).symm
    _ ≤ (range (2 ^ k)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨n, _, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (Nat.mod_lt n hP)
    _ = 2 ^ k := card_range _

theorem sum_card_fiber {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ∑ c ∈ range N, (fiber k N c).card = 2 ^ k * N := by
  have h := card_eq_sum_card_fiberwise (s := range (2 ^ k * N)) (t := range N)
    (f := fun n => shortcutStep^[k] n % N) (fun n _ => mem_range.2 (Nat.mod_lt _ hN))
  rw [card_range] at h
  exact h.symm

/-- **Equidistribution.** For `N` coprime to `3`, each class `c` modulo `N` is the value of
`T^k n` modulo `N` for exactly `2^k` of the starts `n < 2^k N`. -/
theorem card_fiber {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) {c : ℕ} (hc : c < N) :
    (fiber k N c).card = 2 ^ k := by
  have hN : 0 < N := by omega
  have hle : ∀ c ∈ range N, (fiber k N c).card ≤ 2 ^ k := fun c _ => card_fiber_le h3 k c
  have hsum : ∑ c ∈ range N, (fiber k N c).card = ∑ _c ∈ range N, 2 ^ k := by
    rw [sum_card_fiber hN, sum_const, card_range, smul_eq_mul]
    ring
  exact (sum_eq_sum_iff_of_le hle).1 hsum c (mem_range.2 hc)

/-- The same count in the notation of `IterateOddModulusChain`. -/
theorem cnt_eq_two_pow {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) {c : ℕ} (hc : c < N) :
    IterateOddModulusChain.cnt N k c = 2 ^ k :=
  card_fiber h3 k hc

/-- **The pair `(n mod 2^k, T^k n mod N)` is a bijection.** Each `r < 2^k` and `c < N` come from
exactly one start `n < 2^k N`. -/
theorem exists_unique_start {N : ℕ} (h3 : Nat.Coprime N 3) {k r c : ℕ} (hr : r < 2 ^ k)
    (hc : c < N) :
    ∃! n, n < 2 ^ k * N ∧ n % 2 ^ k = r ∧ shortcutStep^[k] n % N = c := by
  have hP : 0 < 2 ^ k := by positivity
  have hcard : ((fiber k N c).image fun n => n % 2 ^ k).card = 2 ^ k := by
    rw [card_image_of_injOn (injOn_fiber h3 k c), card_fiber h3 k hc]
  have himg : ((fiber k N c).image fun n => n % 2 ^ k) = range (2 ^ k) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, _, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (Nat.mod_lt n hP)
    · rw [hcard, card_range]
  have hrmem : r ∈ (fiber k N c).image fun n => n % 2 ^ k := by
    rw [himg]
    exact mem_range.2 hr
  obtain ⟨n, hn, hnr⟩ := mem_image.1 hrmem
  have hnr' : n % 2 ^ k = r := hnr
  have hn' := mem_fiber.1 hn
  refine ⟨n, ⟨hn'.1, hnr', hn'.2⟩, ?_⟩
  rintro m ⟨hm1, hm2, hm3⟩
  exact eq_of_mod_eq h3 hm1 hn'.1 (hm2.trans hnr'.symm) (hm3.trans hn'.2.symm)

open Filter Topology in
/-- **Density.** For `N` coprime to `3` and `c < N`, the positive `n` with `T^k n ≡ c (mod N)`
have natural density `1 / N`. -/
theorem tendsto_fraction {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) {c : ℕ} (hc : c < N) :
    Tendsto (positiveStartsFraction fun n => shortcutStep^[k] n % N = c) atTop
      (𝓝 (1 / (N : ℝ))) := by
  have hN : 0 < N := by omega
  have h := IterateOddModulusChain.tendsto_fraction hN k c
  rw [cnt_eq_two_pow h3 k hc] at h
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ((2 ^ k : ℕ) : ℝ) / ((2 ^ k * N : ℕ) : ℝ) = 1 / (N : ℝ) := by
    push_cast
    first
      | (rw [div_eq_div_iff (mul_ne_zero h2 hNr) hNr]; ring)
      | (field_simp; ring)
      | field_simp
  rw [e] at h
  exact h

/-! ## Exact independence -/

theorem injOn_pair {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) :
    Set.InjOn (fun n : ℕ => (n % 2 ^ k, shortcutStep^[k] n % N))
      (range (2 ^ k * N) : Set ℕ) := by
  intro n hn m hm h
  have hn' : n < 2 ^ k * N := mem_range.1 (mem_coe.1 hn)
  have hm' : m < 2 ^ k * N := mem_range.1 (mem_coe.1 hm)
  have h1 : n % 2 ^ k = m % 2 ^ k := congrArg Prod.fst h
  have h2 : shortcutStep^[k] n % N = shortcutStep^[k] m % N := congrArg Prod.snd h
  exact eq_of_mod_eq h3 hn' hm' h1 h2

/-- **Exact independence.** For `A ⊆ [0, 2^k)` and `C ⊆ [0, N)`, exactly `|A| · |C|` starts
`n < 2^k N` have `n mod 2^k ∈ A` and `T^k n mod N ∈ C`. -/
theorem card_filter_pair {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) (A C : Finset ℕ)
    (hA : A ⊆ range (2 ^ k)) (hC : C ⊆ range N) :
    ((range (2 ^ k * N)).filter fun n =>
      n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C).card = A.card * C.card := by
  have himg : ((range (2 ^ k * N)).filter fun n =>
      n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C).image
      (fun n : ℕ => (n % 2 ^ k, shortcutStep^[k] n % N)) = A ×ˢ C := by
    ext ⟨r, c⟩
    rw [mem_image, mem_product]
    constructor
    · rintro ⟨n, hn, hnp⟩
      have h1 : n % 2 ^ k = r := congrArg Prod.fst hnp
      have h2 : shortcutStep^[k] n % N = c := congrArg Prod.snd hnp
      have hf : n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C := (mem_filter.1 hn).2
      rw [h1, h2] at hf
      exact hf
    · rintro ⟨hr, hc⟩
      have hr' : r ∈ A := hr
      have hc' : c ∈ C := hc
      obtain ⟨n, ⟨hn1, hn2, hn3⟩, -⟩ :=
        exists_unique_start h3 (mem_range.1 (hA hr')) (mem_range.1 (hC hc'))
      refine ⟨n, mem_filter.2 ⟨mem_range.2 hn1, ?_, ?_⟩, Prod.ext hn2 hn3⟩
      · rw [hn2]
        exact hr'
      · rw [hn3]
        exact hc'
  rw [← card_product, ← himg]
  refine (card_image_of_injOn ?_).symm
  exact (injOn_pair h3 k).mono fun n hn => mem_coe.2 (mem_filter.1 (mem_coe.1 hn)).1

open Filter Topology in
/-- **Independence as a density.** For `A ⊆ [0, 2^k)` and `C ⊆ [0, N)`, the positive `n` with
`n mod 2^k ∈ A` and `T^k n mod N ∈ C` have natural density `(|A| / 2^k) · (|C| / N)`: the
product of the densities of the two conditions. -/
theorem tendsto_fraction_pair {N : ℕ} (h3 : Nat.Coprime N 3) (k : ℕ) (A C : Finset ℕ)
    (hA : A ⊆ range (2 ^ k)) (hC : C ⊆ range N) :
    Tendsto (positiveStartsFraction fun n => n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C) atTop
      (𝓝 ((A.card : ℝ) / 2 ^ k * ((C.card : ℝ) / N))) := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at h3
      exact absurd h3 (by decide)
    · exact h0
  have hm : 0 < 2 ^ k * N := Nat.mul_pos (by positivity) hN
  have hper : ∀ n, ((n + 2 ^ k * N) % 2 ^ k ∈ A ∧ shortcutStep^[k] (n + 2 ^ k * N) % N ∈ C) ↔
      (n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C) := by
    intro n
    rw [IterateOddModulusChain.iterate_add_period_mod N k n, Nat.add_mul_mod_self_left]
  have h := StoppingTimeDensity.tendsto_of_periodic_range
    (fun n => n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C) (2 ^ k * N) hm hper
  have hc : (((range (2 ^ k * N)).filter fun n =>
      n % 2 ^ k ∈ A ∧ shortcutStep^[k] n % N ∈ C).card : ℝ) / ((2 ^ k * N : ℕ) : ℝ) =
      (A.card : ℝ) / 2 ^ k * ((C.card : ℝ) / N) := by
    rw [card_filter_pair h3 k A C hA hC]
    push_cast
    ring
  first
    | (rw [hc] at h; exact h)
    | (convert h using 2; exact hc.symm)

end CollatzConjecture.IterateResidueEquidistribution
