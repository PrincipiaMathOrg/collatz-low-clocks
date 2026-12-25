import Collatz.Community.Ledger.CheapExpensiveTreeCount

/-!
# A Crandall-type power lower bound for Collatz predecessor trees

For every `a > 0` with `3 ∤ a`, the number of `k ∈ [1, x]` whose orbit passes
through `a` is at least `2^d` once `x ≥ 22^d · a`; hence `x ≤ treeCount a x ^ 6`
for all large `x` (a tree exponent of `1/6`; compare Crandall 1978, Krasikov 1989
`3/7`, Krasikov–Lagarias 2003 `0.84`).

Proof: every `y` with `3 ∤ y` has two odd predecessors `z` with
`3z + 1 = 2^j y`, `1 ≤ j ≤ 6`, one with `z ≡ 1` and one with `z ≡ 2 (mod 3)`
(because `2` generates the units mod `9`). Both satisfy `z ≤ 22 y` and are again
prime to `3`, so the tree branches twice per level. Nodes on one level are
distinct because the odd part of `3z + 1` recovers the parent.

Connection to Collatz: this supplies, unconditionally, the "expensive side"
hypothesis of `CheapExpensiveTree.collatz_of_cheap_expensive` with `p = 1`,
`q = 6`. So `collatz_of_sparse_escapers` reduces Collatz (hence
noNontrivialCycle and noDivergentOrbit) to: the count of escaping starts in
`[1, x]` is below `x^{1/6}` for infinitely many `x`; and
`escCount_power_of_escape` shows that one escaping start (a nontrivial cycle
or a divergent orbit) forces at least `x^{1/6}` escaping starts up to `x` for
all large `x`. Neither open step is proved here.
-/

namespace CollatzConjecture.CrandallTreeBound

open Classical CheapExpensiveTree

theorem collatzStep_two_mul (y : ℕ) : collatzStep (2 * y) = y := by
  unfold collatzStep
  rw [if_pos (even_two_mul y)]
  omega

theorem iterate_pow_two_mul (j y : ℕ) : collatzStep^[j] (2 ^ j * y) = y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ j) 2, mul_assoc,
      collatzStep_two_mul, ih]

theorem collatzStep_odd {z : ℕ} (hz : z % 2 = 1) : collatzStep z = 3 * z + 1 := by
  unfold collatzStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

/-- `2` generates the units mod `9`: each target `4, 7` is hit by `2^j y`, `1 ≤ j ≤ 6`. -/
theorem exists_pow_mod_nine {y : ℕ} (hy : y % 3 ≠ 0) (t : ℕ) (ht : t = 4 ∨ t = 7) :
    ∃ j, 1 ≤ j ∧ j ≤ 6 ∧ 2 ^ j * y % 9 = t := by
  have h9 : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by
    omega
  rcases ht with rfl | rfl <;> rcases h9 with h | h | h | h | h | h
  · exact ⟨2, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num; omega⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num; omega⟩

/-- `z` is an odd predecessor of `y` with `3z + 1 = 2^j y`, residue class `(t-1)/3`
mod `3`, and `z ≤ 22 y`. -/
def IsChild (y z t : ℕ) : Prop :=
  z % 3 = (t - 1) / 3 ∧ z % 2 = 1 ∧ 0 < z ∧ z ≤ 22 * y ∧
    (∃ i, collatzStep^[i] z = y) ∧ ∃ j, 3 * z + 1 = 2 ^ j * y

theorem exists_child {y : ℕ} (hy : y % 3 ≠ 0) (t : ℕ) (ht : t = 4 ∨ t = 7) :
    ∃ z, IsChild y z t := by
  obtain ⟨j, hj1, hj6, hmod⟩ := exists_pow_mod_nine hy t ht
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ j * y := ⟨_, rfl⟩
  rw [← hN] at hmod
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hNeven : N % 2 = 0 := by
    rw [hN, hpow, mul_assoc]; exact Nat.mul_mod_right 2 _
  have hNle : N ≤ 64 * y := by
    rw [hN]
    exact Nat.mul_le_mul_right y
      (le_trans (Nat.pow_le_pow_right (by norm_num) hj6) (by norm_num))
  have h3 : 3 * ((N - 1) / 3) + 1 = N := by rcases ht with rfl | rfl <;> omega
  refine ⟨(N - 1) / 3, ?_, ?_, ?_, ?_, ?_, ⟨j, by rw [h3, hN]⟩⟩
  · rcases ht with rfl | rfl <;> omega
  · omega
  · rcases ht with rfl | rfl <;> omega
  · omega
  · refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep_odd (by omega), h3, hN,
      iterate_pow_two_mul]

/-- The odd part of `2^j y` is `y`. -/
theorem odd_part_unique : ∀ j k y y' : ℕ, y % 2 = 1 → y' % 2 = 1 →
    2 ^ j * y = 2 ^ k * y' → y = y' := by
  intro j
  induction j with
  | zero =>
    intro k y y' hy hy' h
    cases k with
    | zero => simpa using h
    | succ k =>
      exfalso
      rw [pow_zero, one_mul, pow_succ, mul_comm (2 ^ k) 2, mul_assoc] at h
      generalize 2 ^ k * y' = m at h
      omega
  | succ j ih =>
    intro k y y' hy hy' h
    cases k with
    | zero =>
      exfalso
      rw [pow_zero, one_mul, pow_succ, mul_comm (2 ^ j) 2, mul_assoc] at h
      generalize 2 ^ j * y = m at h
      omega
    | succ k =>
      rw [pow_succ, pow_succ, mul_comm (2 ^ j) 2, mul_comm (2 ^ k) 2, mul_assoc,
        mul_assoc] at h
      exact ih k y y' hy hy' (Nat.eq_of_mul_eq_mul_left (by norm_num) h)

/-- **Levels of the tree.** Level `d` of the predecessor tree of `a` has `2^d`
distinct members, each `≤ 22^d a`, prime to `3`, and reaching `a`. -/
theorem levels (a : ℕ) (ha : 0 < a) (h3 : a % 3 ≠ 0) :
    ∀ d, ∃ L : Finset ℕ, L.card = 2 ^ d ∧ ∀ z ∈ L,
      z % 3 ≠ 0 ∧ 0 < z ∧ z ≤ 22 ^ d * a ∧ (∃ i, collatzStep^[i] z = a) ∧
        (0 < d → z % 2 = 1) := by
  have key : ∀ y, ∃ z4 z7 : ℕ, y % 3 ≠ 0 → IsChild y z4 4 ∧ IsChild y z7 7 := by
    intro y
    by_cases hy : y % 3 = 0
    · exact ⟨0, 0, fun h => absurd hy h⟩
    · obtain ⟨z4, h4⟩ := exists_child hy 4 (Or.inl rfl)
      obtain ⟨z7, h7⟩ := exists_child hy 7 (Or.inr rfl)
      exact ⟨z4, z7, fun _ => ⟨h4, h7⟩⟩
  choose f g hfg using key
  intro d
  induction d with
  | zero =>
    refine ⟨{a}, by simp, ?_⟩
    intro z hz
    rw [Finset.mem_singleton] at hz
    rw [hz]
    exact ⟨h3, ha, by simp, ⟨0, rfl⟩, fun h => absurd h (lt_irrefl 0)⟩
  | succ d ih =>
    obtain ⟨L, hcard, hL⟩ := ih
    refine ⟨L.biUnion (fun y => {f y, g y}), ?_, ?_⟩
    · rw [Finset.card_biUnion]
      · have hc2 : ∀ y ∈ L, ({f y, g y} : Finset ℕ).card = 2 := by
          intro y hy
          obtain ⟨h4, h7⟩ := hfg y (hL y hy).1
          rw [Finset.card_pair]
          intro he
          have a1 := h4.1
          have a2 := h7.1
          rw [he] at a1
          omega
        rw [Finset.sum_congr rfl hc2, Finset.sum_const, smul_eq_mul, hcard, pow_succ]
      · intro y hy y' hy' hne
        rw [Finset.mem_coe] at hy hy'
        show Disjoint ({f y, g y} : Finset ℕ) {f y', g y'}
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hp : ∀ w ∈ L, z ∈ ({f w, g w} : Finset ℕ) → ∃ j, 3 * z + 1 = 2 ^ j * w := by
          intro w hw hzw
          obtain ⟨h4, h7⟩ := hfg w (hL w hw).1
          rw [Finset.mem_insert, Finset.mem_singleton] at hzw
          rcases hzw with hzw | hzw
          · rw [hzw]; exact h4.2.2.2.2.2
          · rw [hzw]; exact h7.2.2.2.2.2
        obtain ⟨j, hj⟩ := hp y hy hz
        obtain ⟨k, hk⟩ := hp y' hy' hz'
        apply hne
        rcases Nat.eq_zero_or_pos d with hd | hd
        · rw [hd, pow_zero] at hcard
          exact Finset.card_le_one.mp (le_of_eq hcard) y hy y' hy'
        · exact odd_part_unique j k y y' ((hL y hy).2.2.2.2 hd) ((hL y' hy').2.2.2.2 hd)
            (hj.symm.trans hk)
    · intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨y, hy, hzy⟩ := hz
      obtain ⟨hy3, -, hyle, ⟨i, hi⟩, -⟩ := hL y hy
      obtain ⟨h4, h7⟩ := hfg y hy3
      have hc : ∃ t, IsChild y z t ∧ (t = 4 ∨ t = 7) := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hzy
        rcases hzy with hzy | hzy
        · rw [hzy]; exact ⟨4, h4, Or.inl rfl⟩
        · rw [hzy]; exact ⟨7, h7, Or.inr rfl⟩
      obtain ⟨t, ⟨hz3, hz2, hz0, hzle, ⟨i', hi'⟩, -⟩, ht⟩ := hc
      refine ⟨by rcases ht with rfl | rfl <;> omega, hz0, ?_, ⟨i + i', ?_⟩, fun _ => hz2⟩
      · calc z ≤ 22 * y := hzle
          _ ≤ 22 * (22 ^ d * a) := Nat.mul_le_mul_left 22 hyle
          _ = 22 ^ (d + 1) * a := by ring
      · rw [Function.iterate_add_apply, hi', hi]

/-- **Tree levels count.** `22^d a ≤ x` gives `2^d ≤ treeCount a x`. -/
theorem treeCount_levels {a : ℕ} (ha : 0 < a) (h3 : a % 3 ≠ 0) (d x : ℕ)
    (hx : 22 ^ d * a ≤ x) : 2 ^ d ≤ treeCount a x := by
  obtain ⟨L, hcard, hL⟩ := levels a ha h3 d
  rw [← hcard]
  unfold treeCount
  apply Finset.card_le_card
  intro z hz
  obtain ⟨-, hz0, hzle, hreach, -⟩ := hL z hz
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hz0, le_trans hzle hx⟩, hreach⟩

/-- **Crandall-type power bound.** For `3 ∤ a`, eventually `x ≤ treeCount a x ^ 6`. -/
theorem treeCount_power {a : ℕ} (ha : 0 < a) (h3 : a % 3 ≠ 0) :
    ∃ x₀, ∀ x, x₀ ≤ x → x ≤ treeCount a x ^ 6 := by
  refine ⟨a * 32 ^ (32 * a), fun x hx => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x / a := ⟨_, rfl⟩
  have hmle : 32 ^ (32 * a) ≤ m := by
    rw [hm]; exact (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hx)
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by positivity) hmle).ne'
  obtain ⟨d, hd'⟩ : ∃ d, d = Nat.log 32 m := ⟨_, rfl⟩
  have hlo : 32 ^ d ≤ m := by rw [hd']; exact Nat.pow_log_le_self 32 hm0
  have hhi : m < 32 ^ (d + 1) := by rw [hd']; exact Nat.lt_pow_succ_log_self (by norm_num) m
  have hd : 32 * a ≤ d := by
    rw [hd']; exact Nat.le_log_of_pow_le (by norm_num) hmle
  have hT : 2 ^ d ≤ treeCount a x := treeCount_levels ha h3 d x (by
    calc 22 ^ d * a ≤ 32 ^ d * a := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by norm_num) d)
      _ ≤ m * a := Nat.mul_le_mul_right a hlo
      _ ≤ x := by rw [hm]; exact Nat.div_mul_le_self x a)
  have hx1 : x < a * 32 ^ (d + 1) := by
    have h1 : x < a * (m + 1) := by rw [hm]; exact Nat.lt_mul_div_succ x ha
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hhi)
  have h5 : ((2 : ℕ) ^ d) ^ 5 = 32 ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : 32 * a ≤ 2 ^ d := le_trans hd (Nat.lt_two_pow_self).le
  set T := treeCount a x
  calc x ≤ a * 32 ^ (d + 1) := hx1.le
    _ = (32 * a) * (2 ^ d) ^ 5 := by rw [h5, pow_succ]; ring
    _ ≤ T * T ^ 5 := Nat.mul_le_mul (le_trans h2 hT) (Nat.pow_le_pow_left hT 5)
    _ = T ^ 6 := by ring

/-- One escaping start (nontrivial cycle or divergent orbit) forces at least
`x^{1/6}` escaping starts in `[1, x]` for all large `x`. -/
theorem escCount_power_of_escape {n : ℕ} (hn : 0 < n) (he : Escapes n) :
    ∃ x₀, ∀ x, x₀ ≤ x → x ≤ escCount x ^ 6 := by
  obtain ⟨a, ha, h3, hea⟩ := exists_escaping_unit hn he
  obtain ⟨x₀, h⟩ := treeCount_power ha h3
  exact ⟨x₀, fun x hx => le_trans (h x hx)
    (Nat.pow_le_pow_left (treeCount_le_escCount hea x) 6)⟩

/-- **Collatz from sparse escapers.** If the escaping starts in `[1, x]` number
fewer than `x^{1/6}` for infinitely many `x`, every orbit reaches `1`. -/
theorem collatz_of_sparse_escapers
    (hcheap : ∀ x₀, ∃ x, x₀ ≤ x ∧ escCount x ^ 6 < x ^ 1) :
    ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_cheap_expensive 1 6 (fun _ ha h3 _ => by
    obtain ⟨x₀, h⟩ := treeCount_power ha h3
    exact ⟨x₀, fun x hx => by rw [pow_one]; exact h x hx⟩) hcheap

/-- Both open steps from sparse escapers. -/
theorem open_steps_of_sparse_escapers
    (hcheap : ∀ x₀, ∃ x, x₀ ≤ x ∧ escCount x ^ 6 < x ^ 1) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_cheap_expensive 1 6 (fun _ ha h3 _ => by
    obtain ⟨x₀, h⟩ := treeCount_power ha h3
    exact ⟨x₀, fun x hx => by rw [pow_one]; exact h x hx⟩) hcheap

end CollatzConjecture.CrandallTreeBound
