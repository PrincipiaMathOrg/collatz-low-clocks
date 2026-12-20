import Collatz.Ledger.CycleRealization

/-!
# A proper zero sum of the cycle weights gives a cycle with a smaller odd term

A formalization of the "proper zero sum" lemma of @anton's n-6d381b7f74 (pp. 5-9 of the attached
paper). It is a paper lemma about one cycle. It does not prove `NoNontrivialCycle`.

A cycle is given by its gap word `e 0, …, e (K-1)` at an odd term `m`: odd terms
`x 0 = m, …, x (K-1)` with `2^(e i) x (i+1) = 3 x i + 1` cyclically, which is the ledger's
`AffineWord (gapWord K e) m m`. Put `s i = pos e i = e 0 + … + e (i-1)`, `P = s K`,
`D = 2^P - 3^K` and `w i = (2^(e i - 1) - 1) 2^(s i) 3^(K-1-i)`.

If `J ⊆ {0, …, K-2}` (it avoids the last gap) and `∑_{i ∈ J} w i = a D`, place the odd step of
the `i`-th interval `[s i, s (i+1))` at its first position `s i` for `i ∈ J` and at its last
position `s (i+1) - 1` otherwise. Read from the odd input at the last position `P - 1`, the moved
word `movedWord K e J` has gaps `c 0 + 1, c 1 - c 0, …, c (K-1) - c (K-2)`, where `c = movedPos`.

* `zero_sum_descent`: `3 ∣ a`, and the moved word is realised by a positive integer cycle with
  `K` odd terms and total `P` from `z` with `3 z + 2 a = 3 m`, that is `z = m - 2a/3`.
* `zero_sum_descent_lt`: if `J` contains an index with a positive weight, then `z < m`, and
  `collatzStep^[K + P] z = z`.
* `two_mul_sum_weight`: `2 ∑_{i<K} w i = (m + 1) D`.
-/

namespace CollatzConjecture.CycleZeroSum

open Finset

/-- `pos e i = e 0 + … + e (i-1)`: the shortcut time of the `i`-th odd term. -/
def pos (e : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, e j

/-- The gap word `e 0, …, e (K-1)`. -/
def gapWord (K : ℕ) (e : ℕ → ℕ) : List ℕ := (List.range K).map e

/-- The weight `w i = (2^(e i - 1) - 1) 2^(s i) 3^(K-1-i)`. -/
def weight (K : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ := (2 ^ (e i - 1) - 1) * 2 ^ pos e i * 3 ^ (K - 1 - i)

/-- The odd position in `[s i, s (i+1))`: the first on `J`, the last elsewhere. -/
def movedPos (e : ℕ → ℕ) (J : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ J then pos e i else pos e (i + 1) - 1

/-- The gaps of the moved word, read from the odd input at the last position `P - 1`. -/
def movedGap (e : ℕ → ℕ) (J : Finset ℕ) (i : ℕ) : ℕ :=
  if i = 0 then movedPos e J 0 + 1 else movedPos e J i - movedPos e J (i - 1)

/-- The moved word `c 0 + 1, c 1 - c 0, …, c (K-1) - c (K-2)`. -/
def movedWord (K : ℕ) (e : ℕ → ℕ) (J : Finset ℕ) : List ℕ := gapWord K (movedGap e J)

theorem pos_zero (e : ℕ → ℕ) : pos e 0 = 0 := Finset.sum_range_zero e

theorem pos_succ (e : ℕ → ℕ) (i : ℕ) : pos e (i + 1) = pos e i + e i := Finset.sum_range_succ e i

theorem gapWord_succ (K : ℕ) (e : ℕ → ℕ) : gapWord (K + 1) e = gapWord K e ++ [e K] := by
  simp [gapWord, List.range_succ]

theorem gapWord_length (K : ℕ) (e : ℕ → ℕ) : (gapWord K e).length = K := by
  simp [gapWord]

theorem gapWord_sum (K : ℕ) (e : ℕ → ℕ) : (gapWord K e).sum = pos e K := by
  induction K with
  | zero => simp [gapWord, pos]
  | succ K ih =>
    rw [gapWord_succ, List.sum_append, ih, pos_succ]
    simp

theorem mem_gapWord {K : ℕ} {e : ℕ → ℕ} {g : ℕ} : g ∈ gapWord K e ↔ ∃ i < K, e i = g := by
  simp [gapWord]

theorem gapWord_ne_nil {K : ℕ} (hK : 0 < K) (e : ℕ → ℕ) : gapWord K e ≠ [] := by
  intro h
  have h' := congrArg List.length h
  rw [gapWord_length] at h'
  simp at h'
  omega

/-- The word numerator of a gap word in position form. -/
theorem wordNumerator_gapWord (K : ℕ) (e : ℕ → ℕ) :
    wordNumerator (gapWord K e) = ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ pos e i := by
  induction K with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ K ih =>
    have h1 : wordNumerator [e K] = 1 := rfl
    rw [gapWord_succ, wordNumerator_append, ih, h1, gapWord_sum, Finset.sum_range_succ,
      Finset.mul_sum]
    have h2 : K + 1 - 1 - K = 0 := by omega
    rw [h2, pow_zero, one_mul, List.length_singleton, pow_one, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show K + 1 - 1 - i = (K - 1 - i) + 1 by omega, pow_succ]
    ring

/-- Shifting the all-last word by one place: `2 L + 3^K = 3 N + 2^P`. -/
theorem last_shift (K : ℕ) (e : ℕ → ℕ) (he : ∀ i < K, 1 ≤ e i) :
    2 * ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ (pos e (i + 1) - 1) + 3 ^ K =
      3 * ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ pos e i + 2 ^ pos e K := by
  have h1 := Finset.sum_range_succ (fun i => 3 ^ (K - i) * 2 ^ pos e i) K
  have h2 := Finset.sum_range_succ' (fun i => 3 ^ (K - i) * 2 ^ pos e i) K
  have h3 : ∑ i ∈ range K, 3 ^ (K - i) * 2 ^ pos e i =
      3 * ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ pos e i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show K - i = (K - 1 - i) + 1 by omega, pow_succ]
    ring
  have h4 : ∑ i ∈ range K, 3 ^ (K - (i + 1)) * 2 ^ pos e (i + 1) =
      2 * ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ (pos e (i + 1) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hp : 1 ≤ pos e (i + 1) := by
      rw [pos_succ]
      have := he i hi
      omega
    obtain ⟨t, ht⟩ : ∃ t, pos e (i + 1) = t + 1 := ⟨pos e (i + 1) - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel, pow_succ, show K - (i + 1) = K - 1 - i by omega]
    ring
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, pos_zero, mul_one] at h1 h2
  rw [h3] at h1
  rw [h4] at h2
  omega

theorem movedPos_of_mem {e : ℕ → ℕ} {J : Finset ℕ} {i : ℕ} (h : i ∈ J) :
    movedPos e J i = pos e i := by
  unfold movedPos
  simp [h]

theorem movedPos_of_not_mem {e : ℕ → ℕ} {J : Finset ℕ} {i : ℕ} (h : i ∉ J) :
    movedPos e J i = pos e (i + 1) - 1 := by
  unfold movedPos
  simp [h]

/-- The odd position `c i` lies in `[s i, s (i+1))`. -/
theorem movedPos_bounds {e : ℕ → ℕ} (J : Finset ℕ) {i : ℕ} (he : 1 ≤ e i) :
    pos e i ≤ movedPos e J i ∧ movedPos e J i + 1 ≤ pos e (i + 1) := by
  have hp := pos_succ e i
  unfold movedPos
  split_ifs <;> omega

/-- Moving the odd step to the first position of `[s i, s (i+1))` lowers the numerator by the
weight: `ρ(c) + ∑_{i ∈ J} w i = L`. -/
theorem moved_add_weight {K : ℕ} {e : ℕ → ℕ} {J : Finset ℕ} (he : ∀ i < K, 1 ≤ e i)
    (hJ : J ⊆ range K) :
    ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ movedPos e J i + ∑ i ∈ J, weight K e i =
      ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ (pos e (i + 1) - 1) := by
  have hJsum : ∑ i ∈ J, weight K e i = ∑ i ∈ range K, if i ∈ J then weight K e i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Finset.mem_range.1 (hJ h), h⟩, fun h => h.2⟩
  rw [hJsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hp := pos_succ e i
  have hei := he i hi
  unfold movedPos
  split_ifs with hiJ
  · unfold weight
    obtain ⟨v, hv⟩ : ∃ v, e i - 1 = v := ⟨_, rfl⟩
    rw [show pos e (i + 1) - 1 = pos e i + v by omega, hv, pow_add]
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ v = u + 1 := ⟨2 ^ v - 1, by have := @Nat.one_le_two_pow v; omega⟩
    rw [hu, Nat.add_sub_cancel]
    ring
  · rw [add_zero]

/-- The partial sums of the moved word are `c i + 1`. -/
theorem pos_movedGap {K : ℕ} {e : ℕ → ℕ} (J : Finset ℕ) (he : ∀ i < K, 1 ≤ e i) :
    ∀ i < K, pos (movedGap e J) (i + 1) = movedPos e J i + 1 := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [pos_succ, pos_zero]
    simp [movedGap]
  | succ i ih =>
    intro hi
    rw [pos_succ, ih (by omega)]
    have h1 := movedPos_bounds J (he i (by omega))
    have h2 := movedPos_bounds J (he (i + 1) hi)
    have h3 : movedGap e J (i + 1) = movedPos e J (i + 1) - movedPos e J i := by
      simp [movedGap]
    rw [h3]
    omega

theorem movedGap_pos {K : ℕ} {e : ℕ → ℕ} (J : Finset ℕ) (he : ∀ i < K, 1 ≤ e i) :
    ∀ i < K, 0 < movedGap e J i := by
  intro i hi
  rcases i with _ | i
  · simp [movedGap]
  · have h1 := movedPos_bounds J (he i (by omega))
    have h2 := movedPos_bounds J (he (i + 1) hi)
    have h3 : movedGap e J (i + 1) = movedPos e J (i + 1) - movedPos e J i := by
      simp [movedGap]
    rw [h3]
    omega

/-- The moved word's numerator: `N' = 3^(K-1) + 2 A`. -/
theorem moved_numerator {K' : ℕ} {e : ℕ → ℕ} (J : Finset ℕ) (he : ∀ i < K' + 1, 1 ≤ e i) :
    wordNumerator (movedWord (K' + 1) e J) =
      3 ^ K' + 2 * ∑ i ∈ range K', 3 ^ (K' - 1 - i) * 2 ^ movedPos e J i := by
  rw [movedWord, wordNumerator_gapWord, Finset.sum_range_succ', pos_zero, Finset.mul_sum,
    pow_zero, mul_one, show K' + 1 - 1 - 0 = K' by omega, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [pos_movedGap J he i (by omega), pow_succ, show K' + 1 - 1 - (i + 1) = K' - 1 - i by omega]
  ring

/-- The moved numerator before the last position `P - 1`: `ρ(c) = 3 A + 2^(P-1)`. -/
theorem moved_rho {K' : ℕ} {e : ℕ → ℕ} {J : Finset ℕ} (hJ : J ⊆ range K') :
    ∑ i ∈ range (K' + 1), 3 ^ (K' + 1 - 1 - i) * 2 ^ movedPos e J i =
      3 * ∑ i ∈ range K', 3 ^ (K' - 1 - i) * 2 ^ movedPos e J i + 2 ^ (pos e (K' + 1) - 1) := by
  have hK' : K' ∉ J := fun h => by
    have := Finset.mem_range.1 (hJ h)
    omega
  have hlast : movedPos e J K' = pos e (K' + 1) - 1 := movedPos_of_not_mem hK'
  rw [Finset.sum_range_succ, Finset.mul_sum, hlast, show K' + 1 - 1 - K' = 0 by omega, pow_zero,
    one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show K' + 1 - 1 - i = (K' - 1 - i) + 1 by omega, pow_succ]
  ring

/-- The proper zero sum lemma. -/
theorem zero_sum_descent {K m a : ℕ} {e : ℕ → ℕ} {J : Finset ℕ} (hK : 0 < K)
    (he : ∀ i < K, 1 ≤ e i) (hcyc : AffineWord (gapWord K e) m m)
    (hJ : J ⊆ range (K - 1)) (ha : ∑ i ∈ J, weight K e i = a * (2 ^ pos e K - 3 ^ K)) :
    3 ∣ a ∧ ∃ z, 3 * z + 2 * a = 3 * m ∧ 0 < z ∧ AffineWord (movedWord K e J) z z ∧
      (movedWord K e J).length = K ∧ (movedWord K e J).sum = pos e K ∧
      ∀ g ∈ movedWord K e J, 0 < g := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hJ
  have hJ' : J ⊆ range (K' + 1) := fun i hi => by
    have := Finset.mem_range.1 (hJ hi)
    exact Finset.mem_range.2 (by omega)
  have hNpos := wordNumerator_pos (gapWord_ne_nil (K := K' + 1) (by omega) e)
  have hform := affineWord_formula hcyc
  rw [gapWord_sum, gapWord_length] at hform
  rw [wordNumerator_gapWord] at hform hNpos
  have hD : 3 ^ (K' + 1) < 2 ^ pos e (K' + 1) := by
    have : 3 ^ (K' + 1) * m < 2 ^ pos e (K' + 1) * m := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hP1 : 1 ≤ pos e (K' + 1) := by
    have h0 := he 0 (by omega)
    have : e 0 ≤ pos e (K' + 1) := by
      unfold pos
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  have hlast := last_shift (K' + 1) e he
  have hF := moved_add_weight he hJ'
  have hrho := moved_rho (e := e) hJ
  have hnum := moved_numerator J he
  have hN'pos : 0 < wordNumerator (movedWord (K' + 1) e J) :=
    wordNumerator_pos (gapWord_ne_nil (K := K' + 1) (by omega) (movedGap e J))
  have hlen : (movedWord (K' + 1) e J).length = K' + 1 := gapWord_length _ _
  have hsum : (movedWord (K' + 1) e J).sum = pos e (K' + 1) := by
    rw [movedWord, gapWord_sum, pos_movedGap J he K' (by omega)]
    have hK' : K' ∉ J := fun h => by
      have := Finset.mem_range.1 (hJ h)
      omega
    rw [movedPos_of_not_mem hK']
    omega
  have hgpos : ∀ g ∈ movedWord (K' + 1) e J, 0 < g := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_gapWord.1 hg
    exact movedGap_pos J he i hi
  generalize hP : pos e (K' + 1) = P at hform hD hP1 hlast hF hrho hsum ha
  generalize hN : ∑ i ∈ range (K' + 1), 3 ^ (K' + 1 - 1 - i) * 2 ^ pos e i = N at hform hlast hNpos
  generalize hL : ∑ i ∈ range (K' + 1), 3 ^ (K' + 1 - 1 - i) * 2 ^ (pos e (i + 1) - 1) = L
    at hlast hF
  generalize hR : ∑ i ∈ range (K' + 1), 3 ^ (K' + 1 - 1 - i) * 2 ^ movedPos e J i = R at hF hrho
  generalize hA : ∑ i ∈ range K', 3 ^ (K' - 1 - i) * 2 ^ movedPos e J i = A at hrho hnum
  generalize hW : ∑ i ∈ J, weight (K' + 1) e i = W at hF ha
  generalize hN' : wordNumerator (movedWord (K' + 1) e J) = N' at hnum hN'pos
  have hpow : 2 * 2 ^ (P - 1) = 2 ^ P := by
    rw [← pow_succ']
    congr 1
    omega
  zify [hD.le] at ha
  have key : (3 : ℤ) * N' = ((2 : ℤ) ^ P - 3 ^ (K' + 1)) * (3 * m - 2 * a) := by
    have e1 : (N' : ℤ) = 3 ^ K' + 2 * A := by exact_mod_cast hnum
    have e2 : (R : ℤ) = 3 * A + 2 ^ (P - 1) := by exact_mod_cast hrho
    have e3 : (R : ℤ) + W = L := by exact_mod_cast hF
    have e4 : 2 * (L : ℤ) + 3 ^ (K' + 1) = 3 * N + 2 ^ P := by exact_mod_cast hlast
    have e5 : (2 : ℤ) * 2 ^ (P - 1) = 2 ^ P := by exact_mod_cast hpow
    have e6 : (2 : ℤ) ^ P * m = 3 ^ (K' + 1) * m + N := by exact_mod_cast hform
    linear_combination 3 * e1 - 2 * e2 + 2 * e3 + e4 - e5 - 3 * e6 - 2 * ha
  have hD3 : ¬(3 : ℤ) ∣ (2 : ℤ) ^ P - 3 ^ (K' + 1) := by
    intro h
    have h2 : (3 : ℤ) ∣ 2 ^ P := by
      have h3 : (3 : ℤ) ∣ 3 ^ (K' + 1) := dvd_pow_self 3 (by omega)
      have := dvd_add h h3
      rwa [sub_add_cancel] at this
    have := Int.prime_three.dvd_of_dvd_pow h2
    norm_num at this
  have h3m : (3 : ℤ) ∣ 3 * m - 2 * a := by
    have : (3 : ℤ) ∣ ((2 : ℤ) ^ P - 3 ^ (K' + 1)) * (3 * m - 2 * a) := ⟨N', by rw [← key]⟩
    exact (Int.prime_three.dvd_or_dvd this).resolve_left hD3
  have h3a : (3 : ℤ) ∣ a := by
    have h2a : (3 : ℤ) ∣ 2 * a := by
      have := dvd_sub (dvd_mul_right (3 : ℤ) m) h3m
      rwa [sub_sub_cancel] at this
    exact (Int.prime_three.dvd_or_dvd h2a).resolve_left (by norm_num)
  have ha3 : 3 ∣ a := by exact_mod_cast h3a
  obtain ⟨b, rfl⟩ := ha3
  have key2 : (N' : ℤ) = ((2 : ℤ) ^ P - 3 ^ (K' + 1)) * (m - 2 * b) := by
    have h : (3 : ℤ) * N' = 3 * (((2 : ℤ) ^ P - 3 ^ (K' + 1)) * (m - 2 * b)) := by
      rw [key]
      push_cast
      ring
    exact mul_left_cancel₀ (by norm_num) h
  have hDpos : (0 : ℤ) < (2 : ℤ) ^ P - 3 ^ (K' + 1) := by
    have : ((3 ^ (K' + 1) : ℕ) : ℤ) < ((2 ^ P : ℕ) : ℤ) := by exact_mod_cast hD
    push_cast at this
    linarith
  have hmb : (0 : ℤ) < m - 2 * b := by
    have : (0 : ℤ) < ((2 : ℤ) ^ P - 3 ^ (K' + 1)) * (m - 2 * b) := by
      rw [← key2]
      exact_mod_cast hN'pos
    exact pos_of_mul_pos_right this hDpos.le
  have hmb' : 2 * b < m := by
    have : (2 * b : ℤ) < m := by linarith
    exact_mod_cast this
  refine ⟨⟨b, rfl⟩, m - 2 * b, by omega, by omega, ?_, hlen, hsum, hgpos⟩
  apply affineWord_of_formula
  rw [hsum, hlen, hN']
  have hz : ((m - 2 * b : ℕ) : ℤ) = m - 2 * b := by
    push_cast [hmb'.le]
    ring
  have : ((2 ^ P * (m - 2 * b) : ℕ) : ℤ) = ((3 ^ (K' + 1) * (m - 2 * b) + N' : ℕ) : ℤ) := by
    push_cast [hz]
    rw [key2]
    ring
  exact_mod_cast this

/-- With a positive weight in `J`, the new cycle has the odd term `z = m - 2a/3 < m`. -/
theorem zero_sum_descent_lt {K m a : ℕ} {e : ℕ → ℕ} {J : Finset ℕ} (hK : 0 < K)
    (he : ∀ i < K, 1 ≤ e i) (hcyc : AffineWord (gapWord K e) m m)
    (hJ : J ⊆ range (K - 1)) (hpos : ∃ i ∈ J, 2 ≤ e i)
    (ha : ∑ i ∈ J, weight K e i = a * (2 ^ pos e K - 3 ^ K)) :
    ∃ z, 3 * z + 2 * a = 3 * m ∧ 0 < z ∧ z < m ∧ AffineWord (movedWord K e J) z z ∧
      (movedWord K e J).length = K ∧ (movedWord K e J).sum = pos e K ∧
      collatzStep^[K + pos e K] z = z := by
  obtain ⟨_, z, hz, hz0, hw, hlen, hsum, hg⟩ := zero_sum_descent hK he hcyc hJ ha
  have ha0 : 0 < a := by
    obtain ⟨i, hiJ, hei⟩ := hpos
    have hwi : 0 < weight K e i := by
      unfold weight
      have h2 : 2 ≤ 2 ^ (e i - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (e i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ (e i - 1) - 1 := by omega
      positivity
    have hle : weight K e i ≤ ∑ j ∈ J, weight K e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiJ
    rw [ha] at hle
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, zero_mul] at hle
      omega
    · exact h
  refine ⟨z, hz, hz0, by omega, hw, hlen, hsum, ?_⟩
  have := iterate_of_affineWord hw hg
  rwa [hlen, hsum] at this

/-- The weights sum to `(m + 1) D / 2`. -/
theorem two_mul_sum_weight {K m : ℕ} {e : ℕ → ℕ} (he : ∀ i < K, 1 ≤ e i)
    (hcyc : AffineWord (gapWord K e) m m) :
    2 * ∑ i ∈ range K, weight K e i = (m + 1) * (2 ^ pos e K - 3 ^ K) := by
  have hF := moved_add_weight (J := range K) he (subset_refl _)
  have hR : ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ movedPos e (range K) i =
      ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ pos e i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [movedPos_of_mem hi]
  rw [hR] at hF
  have hlast := last_shift K e he
  have hform := affineWord_formula hcyc
  rw [gapWord_sum, gapWord_length, wordNumerator_gapWord] at hform
  have hle : 3 ^ K ≤ 2 ^ pos e K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      simpa using @Nat.one_le_two_pow (pos e 0)
    · have hNpos := wordNumerator_pos (gapWord_ne_nil h e)
      rw [wordNumerator_gapWord] at hNpos
      have : 3 ^ K * m < 2 ^ pos e K * m := by omega
      exact (Nat.lt_of_mul_lt_mul_right this).le
  generalize hP : pos e K = P at hform hlast hle ⊢
  generalize hN : ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ pos e i = N at hF hlast hform
  generalize hL : ∑ i ∈ range K, 3 ^ (K - 1 - i) * 2 ^ (pos e (i + 1) - 1) = L at hF hlast
  generalize hW : ∑ i ∈ range K, weight K e i = W at hF ⊢
  zify [hle]
  have e1 : (N : ℤ) + W = L := by exact_mod_cast hF
  have e2 : 2 * (L : ℤ) + 3 ^ K = 3 * N + 2 ^ P := by exact_mod_cast hlast
  have e3 : (2 : ℤ) ^ P * m = 3 ^ K * m + N := by exact_mod_cast hform
  linear_combination 2 * e1 + e2 - e3

#print axioms CollatzConjecture.CycleZeroSum.wordNumerator_gapWord
#print axioms CollatzConjecture.CycleZeroSum.last_shift
#print axioms CollatzConjecture.CycleZeroSum.moved_add_weight
#print axioms CollatzConjecture.CycleZeroSum.zero_sum_descent
#print axioms CollatzConjecture.CycleZeroSum.zero_sum_descent_lt
#print axioms CollatzConjecture.CycleZeroSum.two_mul_sum_weight

end CollatzConjecture.CycleZeroSum
