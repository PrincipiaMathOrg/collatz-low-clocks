import Mathlib
import Collatz.Community.Ledger.RecurrentTernaryStrips

/-!
# The two short-reversal strip families: exact valuation, disjointness and count

Source: findings note n-153e886136 (loop `j = 2`).  For `a = 476` (family A) or `a = 66` (family B),
`v a n` is the least CRT representative of `2^n v ≡ a (mod 6561)`, `3^n v ≡ 3 (mod 32)`,
`b a n = (9 * 3^n * v a n + 5)/32`, and the strip of index `n` is the class `B ≡ b a n (mod 3^(n+10))`.

* `strip_valuation_A`: `32 B - 5 = 3^(n+2) u`, `3 ∤ u`;  `strip_valuation_B`: `32 B - 5 = 3^(n+3) u`, `3 ∤ u`.
* `disjoint_AA`, `disjoint_BB`, `disjoint_AB`: all strips of the two families are pairwise disjoint.
* `strip_mod81`: every member is `28 mod 81`; `landed_mod81`: every member of the landed recurrent
  family (`RecurrentTernaryStrips`) is `10 mod 81`.
* `shortUnion_card`: for `N ≥ 5` the strips `5 ≤ n ≤ N` of both families have exactly `3^(N-4) - 1`
  members below `3^(N+10)`.
* `allUnion_card`: for `N ≥ 9`, together with the landed recurrent strips `10 ≤ n ≤ N+1`, exactly
  `3^(N-4) - 1 + (3^(N-8) - 1)/2` members below `3^(N+10)`.
-/

namespace ShortReversalStrips

/-- Least CRT representative of `2^n v ≡ a (mod 6561)`, `3^n v ≡ 3 (mod 32)`.
`3281 = 2⁻¹ mod 6561`, `11 = 3⁻¹ mod 32`; `203392 ≡ (1,0)` and `6561 ≡ (0,1)` mod `(6561,32)`. -/
def v (a n : ℕ) : ℕ := (a * 3281 ^ n * 203392 + 3 * 11 ^ n * 6561) % 209952

/-- The strip base point. -/
def b (a n : ℕ) : ℕ := (9 * 3 ^ n * v a n + 5) / 32

/-- `B` lies in the strip of index `n` of the family with residue `a`. -/
def InStrip (a n B : ℕ) : Prop := B % 3 ^ (n + 10) = b a n % 3 ^ (n + 10)

theorem v_lt (a n : ℕ) : v a n < 209952 := Nat.mod_lt _ (by norm_num)

theorem v_modEq_6561 (a n : ℕ) : v a n ≡ a * 3281 ^ n [MOD 6561] := by
  have h1 : v a n ≡ a * 3281 ^ n * 203392 + 3 * 11 ^ n * 6561 [MOD 6561] :=
    (Nat.mod_modEq _ 209952).of_dvd (by norm_num)
  have hA : (203392 : ℕ) ≡ 1 [MOD 6561] := by norm_num [Nat.ModEq]
  have hB : (6561 : ℕ) ≡ 0 [MOD 6561] := by norm_num [Nat.ModEq]
  have h2 : a * 3281 ^ n * 203392 + 3 * 11 ^ n * 6561
      ≡ a * 3281 ^ n * 1 + 3 * 11 ^ n * 0 [MOD 6561] :=
    (hA.mul_left _).add (hB.mul_left _)
  have e : a * 3281 ^ n * 1 + 3 * 11 ^ n * 0 = a * 3281 ^ n := by ring
  rw [e] at h2
  exact h1.trans h2

theorem v_modEq_32 (a n : ℕ) : v a n ≡ 3 * 11 ^ n [MOD 32] := by
  have h1 : v a n ≡ a * 3281 ^ n * 203392 + 3 * 11 ^ n * 6561 [MOD 32] :=
    (Nat.mod_modEq _ 209952).of_dvd (by norm_num)
  have hA : (203392 : ℕ) ≡ 0 [MOD 32] := by norm_num [Nat.ModEq]
  have hB : (6561 : ℕ) ≡ 1 [MOD 32] := by norm_num [Nat.ModEq]
  have h2 : a * 3281 ^ n * 203392 + 3 * 11 ^ n * 6561
      ≡ a * 3281 ^ n * 0 + 3 * 11 ^ n * 1 [MOD 32] :=
    (hA.mul_left _).add (hB.mul_left _)
  have e : a * 3281 ^ n * 0 + 3 * 11 ^ n * 1 = 3 * 11 ^ n := by ring
  rw [e] at h2
  exact h1.trans h2

theorem two_pow_mul_v (a n : ℕ) : 2 ^ n * v a n ≡ a [MOD 6561] := by
  have h1 : 2 ^ n * v a n ≡ 2 ^ n * (a * 3281 ^ n) [MOD 6561] := (v_modEq_6561 a n).mul_left _
  have e : 2 ^ n * (a * 3281 ^ n) = a * 6562 ^ n := by
    rw [show (6562 : ℕ) = 2 * 3281 by norm_num, mul_pow]; ring
  have h6562 : (6562 : ℕ) ≡ 1 [MOD 6561] := by norm_num [Nat.ModEq]
  have h2 : a * 6562 ^ n ≡ a * 1 ^ n [MOD 6561] := (h6562.pow n).mul_left _
  rw [e] at h1
  have e2 : a * 1 ^ n = a := by rw [one_pow, mul_one]
  rw [e2] at h2
  exact h1.trans h2

theorem three_pow_mul_v (a n : ℕ) : 3 ^ n * v a n ≡ 3 [MOD 32] := by
  have h1 : 3 ^ n * v a n ≡ 3 ^ n * (3 * 11 ^ n) [MOD 32] := (v_modEq_32 a n).mul_left _
  have e : 3 ^ n * (3 * 11 ^ n) = 3 * 33 ^ n := by
    rw [show (33 : ℕ) = 3 * 11 by norm_num, mul_pow]; ring
  have h33 : (33 : ℕ) ≡ 1 [MOD 32] := by norm_num [Nat.ModEq]
  have h2 : 3 * 33 ^ n ≡ 3 * 1 ^ n [MOD 32] := (h33.pow n).mul_left _
  rw [e] at h1
  have e2 : 3 * 1 ^ n = 3 := by rw [one_pow, mul_one]
  rw [e2] at h2
  exact h1.trans h2

/-- Any solution of the two congruences agrees with `v a n` modulo `6561 * 32 = 209952`. -/
theorem v_unique (a n x : ℕ) (h1 : 2 ^ n * x ≡ a [MOD 6561]) (h2 : 3 ^ n * x ≡ 3 [MOD 32]) :
    x ≡ v a n [MOD 209952] := by
  have c1 : Nat.gcd 6561 (2 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  have c2 : Nat.gcd 32 (3 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  have a1 : x ≡ v a n [MOD 6561] :=
    Nat.ModEq.cancel_left_of_coprime c1 (h1.trans (two_pow_mul_v a n).symm)
  have a2 : x ≡ v a n [MOD 32] :=
    Nat.ModEq.cancel_left_of_coprime c2 (h2.trans (three_pow_mul_v a n).symm)
  have hc : Nat.Coprime 6561 32 := by norm_num
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨a1, a2⟩
  have e : 6561 * 32 = 209952 := by norm_num
  rw [e] at h
  exact h

theorem b_spec (a n : ℕ) : 32 * b a n = 9 * 3 ^ n * v a n + 5 := by
  have h := three_pow_mul_v a n
  have h2 : 9 * 3 ^ n * v a n + 5 = 9 * (3 ^ n * v a n) + 5 := by ring
  have h3 : 9 * (3 ^ n * v a n) + 5 ≡ 9 * 3 + 5 [MOD 32] := (h.mul_left 9).add_right 5
  have h4 : (9 * 3 + 5 : ℕ) ≡ 0 [MOD 32] := by norm_num [Nat.ModEq]
  have h5 : 9 * 3 ^ n * v a n + 5 ≡ 0 [MOD 32] := by
    rw [h2]; exact h3.trans h4
  have hd : 32 ∣ 9 * 3 ^ n * v a n + 5 := (Nat.modEq_zero_iff_dvd).1 h5
  unfold b
  exact Nat.mul_div_cancel' hd

/-- On a strip, `32 B - 5 = 3^(n+2) (v + 209952 k)`. -/
theorem strip_form {a n B : ℕ} (h : InStrip a n B) :
    ∃ k : ℤ, 32 * (B : ℤ) - 5 = 3 ^ (n + 2) * ((v a n : ℤ) + 209952 * k) := by
  have h' : B ≡ b a n [MOD 3 ^ (n + 10)] := h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 h'
  push_cast at hk
  have hbz : (32 : ℤ) * (b a n : ℤ) = 9 * 3 ^ n * (v a n : ℤ) + 5 := by
    exact_mod_cast b_spec a n
  refine ⟨-k, ?_⟩
  linear_combination hbz - 32 * hk

/-- `2^n * v a n = a + 6561 s` over `ℤ`. -/
theorem two_pow_mul_v_int (a n : ℕ) : ∃ s : ℤ, (2 : ℤ) ^ n * (v a n : ℤ) = (a : ℤ) + 6561 * s := by
  obtain ⟨s, hs⟩ := Nat.modEq_iff_dvd.1 (two_pow_mul_v a n)
  push_cast at hs
  exact ⟨-s, by linear_combination -hs⟩

/-- Family A: `32 B - 5 = 3^(n+2) u` with `2^n u ≡ 476 (mod 2187)`. -/
theorem strip_cofactor_A {n B : ℕ} (h : InStrip 476 n B) :
    ∃ u s : ℤ, 32 * (B : ℤ) - 5 = 3 ^ (n + 2) * u ∧ (2 : ℤ) ^ n * u = 476 + 2187 * s := by
  obtain ⟨k, hk⟩ := strip_form h
  obtain ⟨s, hs⟩ := two_pow_mul_v_int 476 n
  push_cast at hs
  refine ⟨(v 476 n : ℤ) + 209952 * k, 3 * s + 96 * 2 ^ n * k, hk, ?_⟩
  linear_combination hs

/-- Family B: `32 B - 5 = 3^(n+3) u` with `2^n u ≡ 22 (mod 2187)`. -/
theorem strip_cofactor_B {n B : ℕ} (h : InStrip 66 n B) :
    ∃ u s : ℤ, 32 * (B : ℤ) - 5 = 3 ^ (n + 3) * u ∧ (2 : ℤ) ^ n * u = 22 + 2187 * s := by
  obtain ⟨k, hk⟩ := strip_form h
  obtain ⟨s, hs⟩ := two_pow_mul_v_int 66 n
  push_cast at hs
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 (v_modEq_6561 66 n)
  push_cast at ht
  -- `v = 3 w` with `w = 22 * 3281^n - 2187 t`
  have hv : (v 66 n : ℤ) = 3 * (22 * 3281 ^ n - 2187 * t) := by linear_combination -ht
  refine ⟨(22 * 3281 ^ n - 2187 * t) + 69984 * k, s + 32 * 2 ^ n * k, ?_, ?_⟩
  · rw [hk, hv]; ring
  · have h3 : (3 : ℤ) * ((2 : ℤ) ^ n * (22 * 3281 ^ n - 2187 * t)) = 3 * (22 + 2187 * s) := by
      rw [hv] at hs
      linear_combination hs
    have h4 : (2 : ℤ) ^ n * (22 * 3281 ^ n - 2187 * t) = 22 + 2187 * s :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h3
    linear_combination h4

/-- If `2^n u = c + 2187 s` and `3 ∤ c` then `3 ∤ u`. -/
theorem not_three_dvd {n : ℕ} {u s c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) (h : (2 : ℤ) ^ n * u = c + 2187 * s) :
    ¬ (3 : ℤ) ∣ u := by
  rintro ⟨d, rfl⟩
  apply hc
  exact ⟨2 ^ n * d - 729 * s, by linear_combination (-1 : ℤ) * h⟩

/-- Exact 3-adic valuation on a strip of family A: `v₃(32 B - 5) = n + 2`. -/
theorem strip_valuation_A {n B : ℕ} (h : InStrip 476 n B) :
    ∃ u : ℤ, 32 * (B : ℤ) - 5 = 3 ^ (n + 2) * u ∧ ¬ (3 : ℤ) ∣ u := by
  obtain ⟨u, s, hu, hs⟩ := strip_cofactor_A h
  exact ⟨u, hu, not_three_dvd (by norm_num) hs⟩

/-- Exact 3-adic valuation on a strip of family B: `v₃(32 B - 5) = n + 3`. -/
theorem strip_valuation_B {n B : ℕ} (h : InStrip 66 n B) :
    ∃ u : ℤ, 32 * (B : ℤ) - 5 = 3 ^ (n + 3) * u ∧ ¬ (3 : ℤ) ∣ u := by
  obtain ⟨u, s, hu, hs⟩ := strip_cofactor_B h
  exact ⟨u, hu, not_three_dvd (by norm_num) hs⟩

/-- Two exact valuations of the same integer agree. -/
theorem exponent_unique {X u w : ℤ} {i j : ℕ} (h1 : X = 3 ^ i * u) (hu : ¬ (3 : ℤ) ∣ u)
    (h2 : X = 3 ^ j * w) (hw : ¬ (3 : ℤ) ∣ w) : i = j := by
  have key : ∀ (i j : ℕ) (u w : ℤ), i < j → (3 : ℤ) ^ i * u = 3 ^ j * w → (3 : ℤ) ∣ u := by
    intro i j u w hij h
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    have e : (3 : ℤ) ^ (i + 1 + d) * w = 3 ^ i * (3 * (3 ^ d * w)) := by ring
    rw [e] at h
    have h' := mul_left_cancel₀ (pow_ne_zero i (by norm_num : (3 : ℤ) ≠ 0)) h
    exact ⟨3 ^ d * w, h'⟩
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (key i j u w hlt (h1.symm.trans h2)) hu
  · exact heq
  · exact absurd (key j i w u hgt (h2.symm.trans h1)) hw

theorem disjoint_AA {n m B : ℕ} (hnm : n ≠ m) (hn : InStrip 476 n B) : ¬ InStrip 476 m B := by
  intro hm
  obtain ⟨u, hu, hu3⟩ := strip_valuation_A hn
  obtain ⟨w, hw, hw3⟩ := strip_valuation_A hm
  have := exponent_unique hu hu3 hw hw3
  omega

theorem disjoint_BB {n m B : ℕ} (hnm : n ≠ m) (hn : InStrip 66 n B) : ¬ InStrip 66 m B := by
  intro hm
  obtain ⟨u, hu, hu3⟩ := strip_valuation_B hn
  obtain ⟨w, hw, hw3⟩ := strip_valuation_B hm
  have := exponent_unique hu hu3 hw hw3
  omega

/-- No strip of family A meets a strip of family B (any indices). -/
theorem disjoint_AB {n m B : ℕ} (hn : InStrip 476 n B) : ¬ InStrip 66 m B := by
  intro hm
  obtain ⟨u, s, hu, hs⟩ := strip_cofactor_A hn
  obtain ⟨w, t, hw, ht⟩ := strip_cofactor_B hm
  have hu3 : ¬ (3 : ℤ) ∣ u := not_three_dvd (by norm_num) hs
  have hw3 : ¬ (3 : ℤ) ∣ w := not_three_dvd (by norm_num) ht
  have he : n + 2 = m + 3 := exponent_unique hu hu3 hw hw3
  obtain rfl : n = m + 1 := by omega
  have e : m + 1 + 2 = m + 3 := by ring
  rw [e] at hu
  have huw : u = w := mul_left_cancel₀ (pow_ne_zero (m + 3) (by norm_num : (3 : ℤ) ≠ 0))
    (hu.symm.trans hw)
  subst huw
  -- `2^(m+1) u = 476 + 2187 s` and `2^m u = 22 + 2187 t`
  have h2 : (2 : ℤ) * (22 + 2187 * t) = 476 + 2187 * s := by
    rw [← ht, ← hs]; ring
  omega

/-- Every member of a strip of either family (index `n ≥ 2`) is `28 mod 81`. -/
theorem strip_mod81 {a n B : ℕ} (hn : 2 ≤ n) (h : InStrip a n B) : B % 81 = 28 := by
  obtain ⟨k, hk⟩ := strip_form h
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  have e : 32 * (B : ℤ) - 5 = 81 * (3 ^ d * ((v a (2 + d) : ℤ) + 209952 * k)) := by
    rw [hk]; ring
  generalize (3 : ℤ) ^ d * ((v a (2 + d) : ℤ) + 209952 * k) = c at e
  omega

/-- Every member of a landed recurrent strip is `10 mod 81`. -/
theorem landed_mod81 {n B : ℕ} (h : RecurrentTernaryStrips.InStrip n B) : B % 81 = 10 := by
  obtain ⟨u, hu, _⟩ := RecurrentTernaryStrips.strip_valuation h
  have e : 256 * (B : ℤ) - 49 = 81 * (3 ^ (n + 1) * u) := by
    rw [hu]; ring
  generalize (3 : ℤ) ^ (n + 1) * u = c at e
  omega

theorem disjoint_landed {a n m B : ℕ} (hn : 2 ≤ n) (h : InStrip a n B) :
    ¬ RecurrentTernaryStrips.InStrip m B := by
  intro hm
  have h1 := strip_mod81 hn h
  have h2 := landed_mod81 hm
  omega

/-- The strip of index `n ≤ N` has exactly `3^(N-n)` members below `3^(N+10)`. -/
theorem strip_card (a n N : ℕ) (h : n ≤ N) :
    ((Finset.range (3 ^ (N + 10))).filter
      (fun B => B % 3 ^ (n + 10) = b a n % 3 ^ (n + 10))).card = 3 ^ (N - n) := by
  have e : 3 ^ (N + 10) = 3 ^ (n + 10) * 3 ^ (N - n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  exact RecurrentTernaryStrips.card_mod_class _ _ _ (Nat.mod_lt _ (by positivity))

/-- The union of the strips `5 ≤ n ≤ N` of one family inside the block `[0, 3^(N+10))`. -/
def familyUnion (a N : ℕ) : Finset ℕ :=
  (Finset.Icc 5 N).biUnion (fun n =>
    (Finset.range (3 ^ (N + 10))).filter (fun B => B % 3 ^ (n + 10) = b a n % 3 ^ (n + 10)))

theorem mem_familyUnion (a N B : ℕ) :
    B ∈ familyUnion a N ↔ B < 3 ^ (N + 10) ∧ ∃ n, 5 ≤ n ∧ n ≤ N ∧ InStrip a n B := by
  unfold familyUnion InStrip
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3, n, h1, h2, h4⟩
  · rintro ⟨h3, n, h1, h2, h4⟩
    exact ⟨n, ⟨h1, h2⟩, h3, h4⟩

theorem geom_sum (N : ℕ) (hN : 5 ≤ N) :
    2 * (∑ n ∈ Finset.Icc 5 N, 3 ^ (N - n)) + 1 = 3 ^ (N - 4) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have hs : ∑ n ∈ Finset.Icc 5 N, 3 ^ (N + 1 - n) = 3 * ∑ n ∈ Finset.Icc 5 N, 3 ^ (N - n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hle := (Finset.mem_Icc.1 hn).2
      rw [show N + 1 - n = (N - n) + 1 by omega, pow_succ]
      ring
    rw [hs, show N + 1 - 4 = (N - 4) + 1 by omega, pow_succ]
    linarith

/-- One family: `2 * card + 1 = 3^(N-4)`. -/
theorem familyUnion_card (a N : ℕ) (ha : a = 476 ∨ a = 66) (hN : 5 ≤ N) :
    2 * (familyUnion a N).card + 1 = 3 ^ (N - 4) := by
  have hcard : (familyUnion a N).card = ∑ n ∈ Finset.Icc 5 N, 3 ^ (N - n) := by
    unfold familyUnion
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro n hn
      exact strip_card a n N (Finset.mem_Icc.1 hn).2
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 ?_
      intro B hB1 hB2
      have h1 : InStrip a x B := (Finset.mem_filter.1 hB1).2
      have h2 : InStrip a y B := (Finset.mem_filter.1 hB2).2
      rcases ha with rfl | rfl
      · exact disjoint_AA hxy h1 h2
      · exact disjoint_BB hxy h1 h2
  rw [hcard]
  exact geom_sum N hN

/-- Both short-reversal families, strips `5 ≤ n ≤ N`, inside `[0, 3^(N+10))`. -/
def shortUnion (N : ℕ) : Finset ℕ := familyUnion 476 N ∪ familyUnion 66 N

theorem families_disjoint (N : ℕ) : Disjoint (familyUnion 476 N) (familyUnion 66 N) := by
  refine Finset.disjoint_left.2 ?_
  intro B h1 h2
  obtain ⟨_, n, _, _, hn⟩ := (mem_familyUnion 476 N B).1 h1
  obtain ⟨_, m, _, _, hm⟩ := (mem_familyUnion 66 N B).1 h2
  exact disjoint_AB hn hm

/-- **Exact count.** For `N ≥ 5` the strips `5 ≤ n ≤ N` of both families (pairwise disjoint) have
exactly `3^(N-4) - 1` members in the block `[0, 3^(N+10))`. -/
theorem shortUnion_card (N : ℕ) (hN : 5 ≤ N) : (shortUnion N).card = 3 ^ (N - 4) - 1 := by
  have h1 := familyUnion_card 476 N (Or.inl rfl) hN
  have h2 := familyUnion_card 66 N (Or.inr rfl) hN
  have h3 : (shortUnion N).card = (familyUnion 476 N).card + (familyUnion 66 N).card := by
    unfold shortUnion
    rw [← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 (families_disjoint N),
      Finset.card_empty, Nat.add_zero]
  omega

theorem short_landed_disjoint (N : ℕ) :
    Disjoint (shortUnion N) (RecurrentTernaryStrips.stripUnion (N + 1)) := by
  refine Finset.disjoint_left.2 ?_
  intro B h1 h2
  obtain ⟨_, m, _, _, hm⟩ := (RecurrentTernaryStrips.mem_stripUnion (N + 1) B).1 h2
  unfold shortUnion at h1
  rcases Finset.mem_union.1 h1 with h | h
  · obtain ⟨_, n, hn5, _, hn⟩ := (mem_familyUnion 476 N B).1 h
    exact disjoint_landed (by omega) hn hm
  · obtain ⟨_, n, hn5, _, hn⟩ := (mem_familyUnion 66 N B).1 h
    exact disjoint_landed (by omega) hn hm

/-- **Exact count of all three families.** For `N ≥ 9`, in the block `[0, 3^(N+10))` the two
short-reversal families (`5 ≤ n ≤ N`) together with the landed recurrent strips (`10 ≤ n ≤ N+1`)
are pairwise disjoint and have exactly `3^(N-4) - 1 + (3^(N-8) - 1)/2` members. -/
theorem allUnion_card (N : ℕ) (hN : 9 ≤ N) :
    (shortUnion N ∪ RecurrentTernaryStrips.stripUnion (N + 1)).card
      = 3 ^ (N - 4) - 1 + (3 ^ (N - 8) - 1) / 2 := by
  have h1 := shortUnion_card N (by omega)
  have h2 := RecurrentTernaryStrips.stripUnion_card (N + 1) (by omega)
  have e : N + 1 - 9 = N - 8 := by omega
  rw [e] at h2
  have h3 : (shortUnion N ∪ RecurrentTernaryStrips.stripUnion (N + 1)).card
      = (shortUnion N).card + (RecurrentTernaryStrips.stripUnion (N + 1)).card := by
    have h4 := Finset.card_union_add_card_inter (shortUnion N) (RecurrentTernaryStrips.stripUnion (N + 1))
    rw [Finset.disjoint_iff_inter_eq_empty.1 (short_landed_disjoint N), Finset.card_empty] at h4
    omega
  rw [h3, h1, h2]

end ShortReversalStrips
