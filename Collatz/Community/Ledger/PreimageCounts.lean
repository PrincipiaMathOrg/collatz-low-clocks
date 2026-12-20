import Mathlib
import Collatz.Community.Ledger.InverseTreeAverage

/-! # Depth-`k` preimage counts depend on the target modulo `3^k`

`preimages k a` is the finite set of starts `n` with `T^k n = a`, `T = shortcutStep`.

Forward, the first `k` parities of `n` depend on `n` modulo `2^k` (Terras). Backward, the number
of `k`-step preimages of `a` depends on `a` modulo `3^k`:

* `iterate_add_shift`: `T^k (n + 2^k 3^(k-e)) = T^k n + 3^k`, `e` the number of odd steps of
  `n` among the first `k`;
* `card_preimages_add`: `#preimages k (a + 3^k) = #preimages k a`, by the shift
  `n ↦ n + 2^k 3^(k-e)`, which is onto because a start with `T^k n ≥ 3^k` is at least
  `2^k 3^(k-e)` (`shift_le`);
* `card_preimages_mod`: `#preimages k a = #preimages k (a % 3^k)`;
* `card_preimages_le`: `#preimages k a ≤ 2^k` (one preimage per class modulo `2^k` at most), and
  `two_pow_mul_mem_preimages`: `2^k a` is a preimage;
* `sum_card_preimages`: the counts sum to `4^k M` over the targets `a < 3^k M`
  (`InverseTreeAverage.sum_card_preimage`), so over one period they average `(4/3)^k`;
* `exists_card_preimages_ge`: some target below `3^k` has at least `(4/3)^k` preimages;
* `card_preimages_succ`: the recursion over the parents `2a` and, for `a % 3 = 2`,
  `(2a - 1) / 3`;
* `preimages_three_mul`: a multiple of three has the single preimage `2^k a` at every depth;
* `three_pow_le_card_preimages`: off the multiples of three the levels grow exponentially,
  `3^(k/6) ≤ #preimages k a`. So for `a` prime to three `3^(k/6) ≤ #preimages k a ≤ 2^k`, with
  mean `(4/3)^k` over the targets modulo `3^k`. -/

namespace CollatzConjecture.PreimageCounts

open CollatzConjecture Finset TerrasBadCount

/-- The starts `n` with `T^k n = a`. -/
def preimages (k a : ℕ) : Finset ℕ :=
  (range (2 ^ k * a + 1)).filter fun n => shortcutStep^[k] n = a

theorem mem_preimages {k a n : ℕ} : n ∈ preimages k a ↔ shortcutStep^[k] n = a := by
  unfold preimages
  rw [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := le_two_pow_mul_shortcutIterate k n
    rw [h] at h1
    exact ⟨Nat.lt_succ_of_le h1, h⟩

theorem two_pow_mul_mem_preimages (k a : ℕ) : 2 ^ k * a ∈ preimages k a :=
  mem_preimages.2 (shortcutIterate_two_pow_mul k a)

/-- The number of odd steps among the first `k` depends on the start modulo `2^k`. -/
theorem odd_congr {k n m : ℕ} (h : n % 2 ^ k = m % 2 ^ k) : odd k n = odd k m := by
  have hpv := (ParityVectorBijection.pv_eq_iff k n m).mpr h
  refine sum_congr rfl fun i hi => ?_
  have h1 := congrArg Fin.val (congrFun hpv ⟨i, mem_range.1 hi⟩)
  exact h1

/-- Adding `2^k 3^(k-e)` to a start adds `3^k` to its `k`-th iterate. -/
theorem iterate_add_shift (k n : ℕ) :
    shortcutStep^[k] (n + 2 ^ k * 3 ^ (k - odd k n)) = shortcutStep^[k] n + 3 ^ k := by
  rw [InverseTreeAverage.iterate_add, ← pow_add, Nat.add_sub_cancel' (odd_le k n)]

/-- A start whose `k`-th iterate is at least `3^k` is at least `2^k 3^(k-e)`. -/
theorem shift_le {k n : ℕ} (h : 3 ^ k ≤ shortcutStep^[k] n) :
    2 ^ k * 3 ^ (k - odd k n) ≤ n := by
  have hP : 0 < 2 ^ k := by positivity
  have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hP
  have hn : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) = n := Nat.mod_add_div n (2 ^ k)
  have ho : odd k n = odd k (n % 2 ^ k) := odd_congr (Nat.mod_mod n (2 ^ k)).symm
  have hq : 3 ^ (k - odd k (n % 2 ^ k)) ≤ n / 2 ^ k := by
    by_contra hlt
    have hlt' : n / 2 ^ k < 3 ^ (k - odd k (n % 2 ^ k)) * 1 := by
      rw [mul_one]
      exact not_le.1 hlt
    have h1 := (InverseTreeAverage.iterate_lt_iff hr 1 (n / 2 ^ k)).2 hlt'
    rw [hn, mul_one] at h1
    exact absurd h (not_le.2 h1)
  rw [ho]
  have h2 : 2 ^ k * 3 ^ (k - odd k (n % 2 ^ k)) ≤ 2 ^ k * (n / 2 ^ k) :=
    Nat.mul_le_mul_left _ hq
  have h3 : 2 ^ k * (n / 2 ^ k) ≤ n := Nat.mul_div_le n (2 ^ k)
  exact le_trans h2 h3

/-- Undoing the shift: a start with `T^k n ≥ 3^k` is the shift of `m = n - 2^k 3^(k-e)`. -/
theorem exists_shift {k n : ℕ} (h : 3 ^ k ≤ shortcutStep^[k] n) :
    ∃ m, n = m + 2 ^ k * 3 ^ (k - odd k n) ∧ odd k m = odd k n ∧
      shortcutStep^[k] m + 3 ^ k = shortcutStep^[k] n ∧ n - 2 ^ k * 3 ^ (k - odd k n) = m := by
  have hle := shift_le h
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 ^ k * 3 ^ (k - odd k n) :=
    ⟨n - 2 ^ k * 3 ^ (k - odd k n), by omega⟩
  have hmod : m % 2 ^ k = n % 2 ^ k := by
    have h1 := Nat.add_mul_mod_self_left m (2 ^ k) (3 ^ (k - odd k n))
    rw [← hm] at h1
    exact h1.symm
  have ho : odd k m = odd k n := odd_congr hmod
  have hit := iterate_add_shift k m
  rw [ho, ← hm] at hit
  exact ⟨m, hm, ho, hit.symm, by omega⟩

/-- **Backward periodicity.** `a` and `a + 3^k` have equally many `k`-step preimages. -/
theorem card_preimages_add (k a : ℕ) :
    (preimages k (a + 3 ^ k)).card = (preimages k a).card := by
  symm
  refine card_nbij' (fun n => n + 2 ^ k * 3 ^ (k - odd k n))
    (fun n => n - 2 ^ k * 3 ^ (k - odd k n)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := mem_preimages.1 hn
    show n + 2 ^ k * 3 ^ (k - odd k n) ∈ preimages k (a + 3 ^ k)
    rw [mem_preimages, iterate_add_shift, hn']
  · intro n hn
    have hn' := mem_preimages.1 hn
    have hge : 3 ^ k ≤ shortcutStep^[k] n := by
      rw [hn']
      exact Nat.le_add_left _ _
    obtain ⟨m, _, _, hit, e⟩ := exists_shift hge
    show n - 2 ^ k * 3 ^ (k - odd k n) ∈ preimages k a
    rw [e, mem_preimages]
    omega
  · intro n _
    show n + 2 ^ k * 3 ^ (k - odd k n) -
      2 ^ k * 3 ^ (k - odd k (n + 2 ^ k * 3 ^ (k - odd k n))) = n
    rw [odd_congr (Nat.add_mul_mod_self_left n (2 ^ k) (3 ^ (k - odd k n))), Nat.add_sub_cancel]
  · intro n hn
    have hn' := mem_preimages.1 hn
    have hge : 3 ^ k ≤ shortcutStep^[k] n := by
      rw [hn']
      exact Nat.le_add_left _ _
    obtain ⟨m, hm, ho, _, e⟩ := exists_shift hge
    show n - 2 ^ k * 3 ^ (k - odd k n) +
      2 ^ k * 3 ^ (k - odd k (n - 2 ^ k * 3 ^ (k - odd k n))) = n
    rw [e, ho]
    exact hm.symm

theorem card_preimages_add_mul (k a t : ℕ) :
    (preimages k (a + 3 ^ k * t)).card = (preimages k a).card := by
  induction t with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ t ih => rw [mul_add_one, ← Nat.add_assoc, card_preimages_add, ih]

/-- The number of `k`-step preimages of `a` depends on `a` modulo `3^k` only. -/
theorem card_preimages_mod (k a : ℕ) :
    (preimages k a).card = (preimages k (a % 3 ^ k)).card := by
  have h := card_preimages_add_mul k (a % 3 ^ k) (a / 3 ^ k)
  rw [Nat.mod_add_div] at h
  exact h

/-- A target has at most `2^k` preimages of depth `k`: at most one per class modulo `2^k`. -/
theorem card_preimages_le (k a : ℕ) : (preimages k a).card ≤ 2 ^ k := by
  have hP : 0 < 2 ^ k := by positivity
  have hmaps : ∀ n ∈ preimages k a, n % 2 ^ k ∈ range (2 ^ k) :=
    fun n _ => mem_range.2 (Nat.mod_lt n hP)
  have hinj : ∀ n ∈ preimages k a, ∀ m ∈ preimages k a, n % 2 ^ k = m % 2 ^ k → n = m := by
    intro n hn m hm hmod
    have h1 := InverseTreeAverage.iterate_add k (n % 2 ^ k) (n / 2 ^ k)
    have h2 := InverseTreeAverage.iterate_add k (m % 2 ^ k) (m / 2 ^ k)
    rw [Nat.mod_add_div, mem_preimages.1 hn] at h1
    rw [Nat.mod_add_div, mem_preimages.1 hm, ← hmod] at h2
    have h3 : 3 ^ odd k (n % 2 ^ k) * (n / 2 ^ k) = 3 ^ odd k (n % 2 ^ k) * (m / 2 ^ k) := by
      omega
    have h4 : n / 2 ^ k = m / 2 ^ k := Nat.eq_of_mul_eq_mul_left (by positivity) h3
    have h5 := Nat.mod_add_div n (2 ^ k)
    have h6 := Nat.mod_add_div m (2 ^ k)
    rw [h4, hmod] at h5
    omega
  calc (preimages k a).card ≤ (range (2 ^ k)).card :=
        card_le_card_of_injOn (fun n => n % 2 ^ k) hmaps hinj
    _ = 2 ^ k := card_range _

/-- The preimage counts of the targets `a < 3^k M` sum to `4^k M`. -/
theorem sum_card_preimages (k M : ℕ) :
    ∑ a ∈ range (3 ^ k * M), (preimages k a).card = 4 ^ k * M := by
  rw [← InverseTreeAverage.sum_card_preimage k M]
  refine sum_congr rfl fun a ha => ?_
  congr 1
  ext n
  rw [mem_preimages, mem_filter, mem_range]
  constructor
  · intro h
    exact ⟨InverseTreeAverage.lt_of_iterate_eq (mem_range.1 ha) h, h⟩
  · exact fun h => h.2

/-- Some target below `3^k` has at least `(4/3)^k` preimages of depth `k`. -/
theorem exists_card_preimages_ge (k : ℕ) :
    ∃ a < 3 ^ k, 4 ^ k ≤ 3 ^ k * (preimages k a).card := by
  by_contra hcon
  push Not at hcon
  have hne : (range (3 ^ k)).Nonempty := nonempty_range_iff.2 (by positivity)
  have h1 : ∑ a ∈ range (3 ^ k), 3 ^ k * (preimages k a).card < ∑ _a ∈ range (3 ^ k), 4 ^ k :=
    sum_lt_sum_of_nonempty hne fun a ha => hcon a (mem_range.1 ha)
  have h2 := sum_card_preimages k 1
  rw [mul_one, mul_one] at h2
  have h3 : ∑ a ∈ range (3 ^ k), 3 ^ k * (preimages k a).card = 3 ^ k * 4 ^ k := by
    rw [← mul_sum, h2]
  have h4 : ∑ _a ∈ range (3 ^ k), 4 ^ k = 3 ^ k * 4 ^ k := by
    rw [sum_const, card_range, smul_eq_mul]
  rw [h3, h4] at h1
  exact lt_irrefl _ h1

theorem card_preimages_pos (k a : ℕ) : 0 < (preimages k a).card :=
  card_pos.2 ⟨_, two_pow_mul_mem_preimages k a⟩

/-- One level down the inverse tree: the depth-`k + 1` preimages of `a` are the depth-`k`
preimages of its parents `2a` and, when `a % 3 = 2`, `(2a - 1) / 3`. -/
theorem mem_preimages_succ {k a n : ℕ} :
    n ∈ preimages (k + 1) a ↔
      n ∈ preimages k (2 * a) ∨ (a % 3 = 2 ∧ n ∈ preimages k ((2 * a - 1) / 3)) := by
  have h1 : shortcutStep^[k + 1] n = shortcutStep (shortcutStep^[k] n) :=
    Function.iterate_succ_apply' shortcutStep k n
  have h2 := shortcutStep_eq_iff_parents (n := shortcutStep^[k] n) (m := a)
  rw [← h1] at h2
  constructor
  · intro h
    rcases h2.1 (mem_preimages.1 h) with h3 | ⟨h3, h4⟩
    · exact Or.inl (mem_preimages.2 h3)
    · exact Or.inr ⟨h3, mem_preimages.2 h4⟩
  · intro h
    rcases h with h3 | ⟨h3, h4⟩
    · exact mem_preimages.2 (h2.2 (Or.inl (mem_preimages.1 h3)))
    · exact mem_preimages.2 (h2.2 (Or.inr ⟨h3, mem_preimages.1 h4⟩))

/-- The recursion for the preimage counts. -/
theorem card_preimages_succ (k a : ℕ) :
    (preimages (k + 1) a).card = (preimages k (2 * a)).card +
      if a % 3 = 2 then (preimages k ((2 * a - 1) / 3)).card else 0 := by
  by_cases h : a % 3 = 2
  · rw [if_pos h]
    have hne : 2 * a ≠ (2 * a - 1) / 3 := by omega
    have hd : Disjoint (preimages k (2 * a)) (preimages k ((2 * a - 1) / 3)) := by
      rw [disjoint_left]
      intro n h1 h2
      exact hne ((mem_preimages.1 h1).symm.trans (mem_preimages.1 h2))
    rw [← card_union_of_disjoint hd]
    congr 1
    ext n
    rw [mem_preimages_succ, mem_union]
    constructor
    · rintro (h1 | ⟨_, h1⟩)
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
  · have e : preimages (k + 1) a = preimages k (2 * a) := by
      ext n
      rw [mem_preimages_succ]
      constructor
      · rintro (h1 | ⟨h2, _⟩)
        · exact h1
        · exact absurd h2 h
      · exact fun h1 => Or.inl h1
    rw [if_neg h]
    exact (congrArg Finset.card e).trans (Nat.add_zero _).symm

/-- A multiple of three has the single preimage `2^k a` at every depth: the inverse tree above
it is a bare chain of doublings. -/
theorem preimages_three_mul (k a : ℕ) : preimages k (3 * a) = {2 ^ k * (3 * a)} := by
  induction k generalizing a with
  | zero =>
    ext n
    rw [mem_preimages, mem_singleton, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
    ext n
    have h2 : 2 * (3 * a) = 3 * (2 * a) := by ring
    have h3 : 2 ^ (k + 1) * (3 * a) = 2 ^ k * (3 * (2 * a)) := by ring
    rw [mem_preimages_succ, mem_singleton, h3, h2, ih (2 * a), mem_singleton]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h (by omega)
    · exact fun h => Or.inl h

theorem card_preimages_of_three_dvd {k a : ℕ} (h : 3 ∣ a) : (preimages k a).card = 1 := by
  obtain ⟨b, rfl⟩ := h
  rw [preimages_three_mul, card_singleton]

/-- A level count `c` with the one-level recursion of `card_preimages_succ` that is at least `g`
on the levels `j, …, j + 5`, off the multiples of three, is at least `3 g` on level `j + 6`: the
doublings `a, 2a, …, 32a` meet the classes `2` and `8` modulo `9` once each, and each meeting adds
a parent `(2x - 1) / 3` that is not a multiple of three. -/
theorem three_mul_le_of_six_levels {c : ℕ → ℕ → ℕ} {g j : ℕ}
    (hrec : ∀ i x, c (i + 1) x = c i (2 * x) + if x % 3 = 2 then c i ((2 * x - 1) / 3) else 0)
    (hg : ∀ i, j ≤ i → i < j + 6 → ∀ b, b % 3 ≠ 0 → g ≤ c i b)
    {a : ℕ} (ha : a % 3 ≠ 0) : 3 * g ≤ c (j + 6) a := by
  have hs : ∀ i i' x, i' = i + 1 → c i (2 * x) ≤ c i' x := by
    intro i i' x hi
    subst hi
    have h := hrec i x
    split_ifs at h <;> omega
  have hb : ∀ i i' x, i' = i + 1 → j ≤ i → i < j + 6 → (x % 9 = 2 ∨ x % 9 = 8) →
      c i (2 * x) + g ≤ c i' x := by
    intro i i' x hi h1 h2 hx
    subst hi
    have h3 : x % 3 = 2 := by omega
    have h4 := hg i h1 h2 ((2 * x - 1) / 3) (by omega)
    have h5 := hrec i x
    rw [if_pos h3] at h5
    omega
  have s0 := hs (j + 5) (j + 6) a rfl
  have s1 := hs (j + 4) (j + 5) (2 * a) rfl
  have s2 := hs (j + 3) (j + 4) (2 * (2 * a)) rfl
  have s3 := hs (j + 2) (j + 3) (2 * (2 * (2 * a))) rfl
  have s4 := hs (j + 1) (j + 2) (2 * (2 * (2 * (2 * a)))) rfl
  have s5 := hs j (j + 1) (2 * (2 * (2 * (2 * (2 * a))))) rfl
  have f := hg j (le_refl j) (by omega) (2 * (2 * (2 * (2 * (2 * (2 * a)))))) (by omega)
  have h9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · have b1 := hb (j + 4) (j + 5) (2 * a) rfl (by omega) (by omega) (by omega)
    have b3 := hb (j + 2) (j + 3) (2 * (2 * (2 * a))) rfl (by omega) (by omega) (by omega)
    omega
  · have b0 := hb (j + 5) (j + 6) a rfl (by omega) (by omega) (by omega)
    have b2 := hb (j + 3) (j + 4) (2 * (2 * a)) rfl (by omega) (by omega) (by omega)
    omega
  · have b1 := hb (j + 4) (j + 5) (2 * a) rfl (by omega) (by omega) (by omega)
    have b5 := hb j (j + 1) (2 * (2 * (2 * (2 * (2 * a))))) rfl (by omega) (by omega) (by omega)
    omega
  · have b2 := hb (j + 3) (j + 4) (2 * (2 * a)) rfl (by omega) (by omega) (by omega)
    have b4 := hb (j + 1) (j + 2) (2 * (2 * (2 * (2 * a)))) rfl (by omega) (by omega) (by omega)
    omega
  · have b3 := hb (j + 2) (j + 3) (2 * (2 * (2 * a))) rfl (by omega) (by omega) (by omega)
    have b5 := hb j (j + 1) (2 * (2 * (2 * (2 * (2 * a))))) rfl (by omega) (by omega) (by omega)
    omega
  · have b0 := hb (j + 5) (j + 6) a rfl (by omega) (by omega) (by omega)
    have b4 := hb (j + 1) (j + 2) (2 * (2 * (2 * (2 * a)))) rfl (by omega) (by omega) (by omega)
    omega

/-- **Exponential growth of the levels.** A target that is not a multiple of three has at least
`3^(k/6)` preimages of depth `k`. -/
theorem three_pow_le_card_preimages (k : ℕ) :
    ∀ a, a % 3 ≠ 0 → 3 ^ (k / 6) ≤ (preimages k a).card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases Nat.lt_or_ge k 6 with hk | hk
    · rw [Nat.div_eq_of_lt hk, pow_zero]
      exact card_preimages_pos k a
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      have hdiv : (j + 6) / 6 = j / 6 + 1 := by omega
      rw [hdiv, pow_succ, mul_comm]
      refine three_mul_le_of_six_levels (c := fun i x => (preimages i x).card)
        (fun i x => card_preimages_succ i x) ?_ ha
      intro i h1 h2 b hb
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right h1))
        (ih i h2 b hb)

end CollatzConjecture.PreimageCounts
