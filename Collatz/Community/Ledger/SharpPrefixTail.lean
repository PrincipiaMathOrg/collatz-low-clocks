import Mathlib

namespace CollatzConjecture.SharpPrefixTail

/-- Binary binPrefix value of a letter sequence `a` (letters at positions
`1, 2, …`): `binPrefix a i = Σ_{j=1}^{i} a_j * 2 ^ j`, defined
recursively.  This is the part of a word constant
`C(w) = Σ_{odd p} 3 ^ (k-1-rank p) * 2 ^ p` that survives modulo
`2 ^ (i+1)`, since `3 ^ t` is odd and terms at positions `> i`
vanish modulo `2 ^ (i+1)`. -/
def binPrefix (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => binPrefix a i + a (i + 1) * 2 ^ (i + 1)

theorem prefix_zero (a : ℕ → ℕ) : binPrefix a 0 = 0 := rfl

theorem prefix_succ (a : ℕ → ℕ) (i : ℕ) :
    binPrefix a (i + 1) = binPrefix a i + a (i + 1) * 2 ^ (i + 1) := rfl

theorem prefix_nonneg (a : ℕ → ℕ) (i : ℕ) : 0 ≤ binPrefix a i := by
  induction i with
  | zero => simp [prefix_zero]
  | succ i ih =>
    rw [prefix_succ]
    exact add_nonneg ih (by positivity)

theorem prefix_lt {a : ℕ → ℕ} (ha : ∀ i, a i ≤ 1) (i : ℕ) :
    binPrefix a i < 2 ^ (i + 1) := by
  induction i with
  | zero => simp [prefix_zero]
  | succ i ih =>
    rw [prefix_succ]
    have hX : (0 : ℤ) ≤ 2 ^ (i + 1) := by positivity
    have ha' : (a (i + 1) : ℤ) ≤ 1 := by exact_mod_cast ha (i + 1)
    have hterm : (a (i + 1) : ℤ) * 2 ^ (i + 1) ≤ 2 ^ (i + 1) :=
      mul_le_of_le_one_left hX ha'
    have hpow : (2 : ℤ) ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by
      rw [pow_succ]; ring
    omega

/-- The tail of a binPrefix beyond position `i` is divisible by
`2 ^ (i+1)`. -/
theorem prefix_tail_dvd (a : ℕ → ℕ) (i k : ℕ) :
    (2 : ℤ) ^ (i + 1) ∣ binPrefix a (i + k) - binPrefix a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : binPrefix a (i + (k + 1)) - binPrefix a i =
        (binPrefix a (i + k) - binPrefix a i) +
          a (i + k + 1) * 2 ^ (i + k + 1) := by
      have h1 : i + (k + 1) = (i + k) + 1 := by ring
      rw [h1, prefix_succ]
      ring
    rw [hstep]
    apply dvd_add ih
    apply Dvd.dvd.mul_left
    exact pow_dvd_pow 2 (by omega)

/-- Two integers in `[0, n)` congruent modulo `n` are equal. -/
theorem eq_of_modEq_of_bounds {x y n : ℤ} (hn : 0 < n)
    (h : x ≡ y [ZMOD n]) (hx0 : 0 ≤ x) (hxn : x < n)
    (hy0 : 0 ≤ y) (hyn : y < n) : x = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  -- `hk : y - x = n * k`, with `|y - x| < n`, so `k = 0`.
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : n * k ≤ -n := by
      have h1 : n * k ≤ n * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (le_of_lt hn)
      linarith
    omega
  · rw [hk0] at hk
    simp at hk
    omega
  · have : n ≤ n * k := by
      have h1 : n * 1 ≤ n * k :=
        mul_le_mul_of_nonneg_left (by omega) (le_of_lt hn)
      linarith
    omega

/-- `81 ^ k ≡ 1 [MOD 16]`, in `%` form. -/
theorem eightyone_pow_mod_sixteen (k : ℕ) : (81 : ℤ) ^ k % 16 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih]
    norm_num

/-- Sharp 2-adic valuation of `3 ^ d - 1` for even `d`, in odd-factor
form: if `d = 2 ^ m * u` with `m ≥ 1` and `u` odd, then
`3 ^ d - 1 = 2 ^ (m+2) * (1 + 2t)` for some `t`, i.e.
`v2 (3 ^ d - 1) = m + 2`. -/
theorem three_pow_sub_one_odd_factor {m u : ℕ} (hm : 1 ≤ m)
    (hu : Odd u) :
    ∃ t : ℤ, (3 : ℤ) ^ (2 ^ m * u) - 1 = 2 ^ (m + 2) * (1 + 2 * t) := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨k, hk⟩ := hu
    -- `3 ^ (2 * u) = 9 ^ u ≡ 9 [MOD 16]` since `u` is odd.
    have h9 : (3 : ℤ) ^ (2 ^ 1 * u) = 9 * 81 ^ k := by
      have e1 : 2 ^ 1 * u = 2 * (2 * k + 1) := by rw [hk]; ring
      rw [e1, pow_mul, show (3 : ℤ) ^ 2 = 9 by norm_num, pow_succ, pow_mul,
        show (9 : ℤ) ^ 2 = 81 by norm_num]
      ring
    have hmod : (9 * 81 ^ k : ℤ) % 16 = 9 := by
      rw [Int.mul_emod, eightyone_pow_mod_sixteen]
      norm_num
    obtain ⟨q, hq⟩ : ∃ q : ℤ, 9 * 81 ^ k = 16 * q + 9 :=
      ⟨(9 * 81 ^ k) / 16, by omega⟩
    refine ⟨q, ?_⟩
    rw [h9, hq, show (2 : ℤ) ^ (1 + 2) = 8 by norm_num]
    ring
  | succ m hm ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2 ^ m * (1 + 2 * t) ^ 2, ?_⟩
    have hexp : 2 ^ (m + 1) * u = 2 * (2 ^ m * u) := by
      rw [pow_succ]; ring
    have hx : (3 : ℤ) ^ (2 ^ m * u) = 1 + 2 ^ (m + 2) * (1 + 2 * t) := by
      linarith [ht]
    rw [hexp, mul_comm 2 (2 ^ m * u), pow_mul, hx]
    have h2a : (2 : ℤ) ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, pow_succ]; ring
    have h2b : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by
      rw [pow_add]; norm_num; ring
    rw [h2a, h2b]
    ring

/-- Sharp 2-adic binPrefix theorem, abstract conditional form.

`a, b` are letter sequences (values `0` or `1`, position `0` even is
not needed beyond the binPrefix congruence), `Ca, Cb` the word
constants with `Cb - Ca = 3 ^ oa * (3 ^ d - 1)`, `d = 2 ^ m * u`,
`m ≥ 1`, `u` odd (so `d` is even and `v2 d = m`).  The link between
the constants and the letters is the explicit hypothesis that each
constant is congruent modulo `2 ^ (m+3)` to its binary binPrefix value
`binPrefix a (m+2)` resp. `binPrefix b (m+2)` — this is what
`C(w) = Σ_{odd p} 3 ^ (k-1-rank p) * 2 ^ p` gives modulo
`2 ^ (m+3)`, since `3 ^ t` is odd and terms at positions `> m+2`
vanish there.

Conclusion: `a i = b i` for `1 ≤ i ≤ m+1`, and
`a (m+2) ≠ b (m+2)` (the sharp first difference; in the word
setting this needs length `L > m+2`). -/
theorem sharp_prefix {Ca Cb : ℤ} {oa m u : ℕ} {a b : ℕ → ℕ}
    (hm : 1 ≤ m) (hu : Odd u)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ (2 ^ m * u) - 1))
    (hCa : Ca ≡ binPrefix a (m + 2) [ZMOD 2 ^ (m + 3)])
    (hCb : Cb ≡ binPrefix b (m + 2) [ZMOD 2 ^ (m + 3)]) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → a i = b i) ∧ a (m + 2) ≠ b (m + 2) := by
  obtain ⟨t, ht⟩ := three_pow_sub_one_odd_factor hm hu
  -- `Cb - Ca = 2 ^ (m+2) * (1 + 2t')`: the factor `3 ^ oa` is odd.
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (3 : ℤ) ^ oa = 2 * s + 1 := by
    have hodd : Odd ((3 : ℤ) ^ oa) := Odd.pow (by norm_num)
    obtain ⟨s, hs⟩ := hodd
    exact ⟨s, by linarith [hs]⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℤ, Cb - Ca = 2 ^ (m + 2) * (1 + 2 * t') := by
    refine ⟨s + t + 2 * s * t, ?_⟩
    rw [hdiff, ht, hs]
    ring
  -- Hence `binPrefix b (m+2) ≡ binPrefix a (m+2) + 2 ^ (m+2) [ZMOD 2 ^ (m+3)]`.
  have hmod : binPrefix b (m + 2) ≡ binPrefix a (m + 2) + 2 ^ (m + 2)
      [ZMOD 2 ^ (m + 3)] := by
    calc binPrefix b (m + 2) ≡ Cb [ZMOD 2 ^ (m + 3)] := hCb.symm
      _ = Ca + 2 ^ (m + 2) * (1 + 2 * t') := by linarith [ht']
      _ ≡ binPrefix a (m + 2) + 2 ^ (m + 2) [ZMOD 2 ^ (m + 3)] := by
        apply Int.ModEq.add hCa
        rw [Int.modEq_iff_dvd]
        refine ⟨-t', ?_⟩
        have h2 : (2 : ℤ) ^ (m + 3) = 2 * 2 ^ (m + 2) := by
          rw [show m + 3 = (m + 2) + 1 by ring, pow_succ]; ring
        rw [h2]
        ring
  -- Prefix values agree up to position `m+1`.
  have hprefix : ∀ i, i ≤ m + 1 → binPrefix a i = binPrefix b i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [prefix_zero]
    · -- `2 ^ (i+1)` divides `binPrefix b (m+2) - binPrefix a (m+2)`, since
      -- it divides `2 ^ (m+2)` and the difference is
      -- `2 ^ (m+2)` modulo `2 ^ (m+3)`.
      have hdvd : (2 : ℤ) ^ (i + 1) ∣ binPrefix b (m + 2) - binPrefix a (m + 2) := by
        have h1 : (2 : ℤ) ^ (m + 3) ∣
            (binPrefix a (m + 2) + 2 ^ (m + 2)) - binPrefix b (m + 2) :=
          Int.modEq_iff_dvd.mp hmod
        have h2 : (2 : ℤ) ^ (i + 1) ∣ (2 : ℤ) ^ (m + 2) :=
          pow_dvd_pow 2 (by omega)
        have h3 : (2 : ℤ) ^ (i + 1) ∣ (2 : ℤ) ^ (m + 3) :=
          pow_dvd_pow 2 (by omega)
        have h4 := dvd_trans h3 h1
        -- `binPrefix b - binPrefix a = 2 ^ (m+2) - ((binPrefix a + 2 ^ (m+2)) - binPrefix b)`
        have heq : binPrefix b (m + 2) - binPrefix a (m + 2) =
            2 ^ (m + 2) - ((binPrefix a (m + 2) + 2 ^ (m + 2)) -
              binPrefix b (m + 2)) := by ring
        rw [heq]
        exact dvd_sub h2 h4
      -- Reduce both prefixes modulo `2 ^ (i+1)` via the tail lemma.
      have hmodi : binPrefix b i ≡ binPrefix a i [ZMOD 2 ^ (i + 1)] := by
        have htail_b : (2 : ℤ) ^ (i + 1) ∣ binPrefix b (m + 2) - binPrefix b i := by
          have h := prefix_tail_dvd b i (m + 2 - i)
          rwa [show i + (m + 2 - i) = m + 2 by omega] at h
        have htail_a : (2 : ℤ) ^ (i + 1) ∣ binPrefix a (m + 2) - binPrefix a i := by
          have h := prefix_tail_dvd a i (m + 2 - i)
          rwa [show i + (m + 2 - i) = m + 2 by omega] at h
        rw [Int.modEq_iff_dvd]
        have heq : binPrefix a i - binPrefix b i =
            -(binPrefix a (m + 2) - binPrefix a i) -
              (binPrefix b (m + 2) - binPrefix a (m + 2)) +
              (binPrefix b (m + 2) - binPrefix b i) := by ring
        rw [heq]
        exact dvd_add (dvd_sub (dvd_neg.mpr htail_a) hdvd) htail_b
      exact (eq_of_modEq_of_bounds (by positivity) hmodi
        (prefix_nonneg b i) (prefix_lt hb i)
        (prefix_nonneg a i) (prefix_lt ha i)).symm
  constructor
  · intro i hi1 hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 := hprefix (j + 1) hi2
    have h0 := hprefix j (by omega)
    rw [prefix_succ, prefix_succ, h0] at h1
    have h2 : (a (j + 1) : ℤ) * 2 ^ (j + 1) = (b (j + 1) : ℤ) * 2 ^ (j + 1) := by
      linarith [h1]
    have h3 : (a (j + 1) : ℤ) = (b (j + 1) : ℤ) :=
      mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) h2
    exact_mod_cast h3
  · -- First difference at position `m+2`.
    intro hEq
    have h1 := hprefix (m + 1) le_rfl
    have hexp_a : binPrefix a (m + 2) =
        binPrefix a (m + 1) + a (m + 2) * 2 ^ (m + 2) := by
      have h : m + 2 = (m + 1) + 1 := by ring
      rw [h, prefix_succ]
    have hexp_b : binPrefix b (m + 2) =
        binPrefix b (m + 1) + b (m + 2) * 2 ^ (m + 2) := by
      have h : m + 2 = (m + 1) + 1 := by ring
      rw [h, prefix_succ]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    rw [hexp_a, hexp_b, ← h1, ← hEq] at hk
    have h2 : (2 : ℤ) ^ (m + 3) = 2 * 2 ^ (m + 2) := by
      rw [show m + 3 = (m + 2) + 1 by ring, pow_succ]; ring
    rw [h2] at hk
    -- `hk : 2 ^ (m+2) = 2 * 2 ^ (m+2) * k`, impossible.
    have hpos : (0 : ℤ) < 2 ^ (m + 2) := by positivity
    have hfact : (1 : ℤ) * 2 ^ (m + 2) = (2 * k) * 2 ^ (m + 2) := by
      linear_combination hk
    have : (1 : ℤ) = 2 * k :=
      mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) hfact
    omega

/-- Tail-quadruple counting, abstract conditional form.

`T d L` is the tail-quadruple count at class `d` and length `L`,
`C d L` the class count.  Toggling position `1` (explicit
hypotheses `hCeven`, `hCodd`) gives
`C (2k) L = 2 * T (2k) L` and
`C (2k+1) L = T (2k) L + T (2k+2) L`.  Append `(0,0)`/`(1,1)`
embeddings give positivity upward in `L` (`hup`).  Then positivity
of the odd class is the union of the two neighbouring even
positivities, at every length. -/
theorem tail_count_pos_iff {T C : ℕ → ℕ → ℕ} (k L : ℕ)
    (hCeven : ∀ L, C (2 * k) L = 2 * T (2 * k) L)
    (hCeven2 : ∀ L, C (2 * k + 2) L = 2 * T (2 * k + 2) L)
    (hCodd : ∀ L, C (2 * k + 1) L = T (2 * k) L + T (2 * k + 2) L) :
    (0 < C (2 * k + 1) L) ↔ (0 < C (2 * k) L) ∨ (0 < C (2 * k + 2) L) := by
  rw [hCodd L, hCeven L, hCeven2 L]
  omega

/-- Positivity upward in length transfers from tails to classes:
append `(0,0)`/`(1,1)` embeddings (`hup` for tails) give upward
positivity for the even and odd classes. -/
theorem tail_pos_upward {T C : ℕ → ℕ → ℕ} (k L : ℕ)
    (hCeven : ∀ L, C (2 * k) L = 2 * T (2 * k) L)
    (hCeven2 : ∀ L, C (2 * k + 2) L = 2 * T (2 * k + 2) L)
    (hCodd : ∀ L, C (2 * k + 1) L = T (2 * k) L + T (2 * k + 2) L)
    (hup : ∀ d L, 0 < T d L → 0 < T d (L + 1)) :
    (0 < C (2 * k) L → 0 < C (2 * k) (L + 1)) ∧
    (0 < C (2 * k + 2) L → 0 < C (2 * k + 2) (L + 1)) ∧
    (0 < C (2 * k + 1) L → 0 < C (2 * k + 1) (L + 1)) := by
  have h1 : 0 < T (2 * k) L → 0 < T (2 * k) (L + 1) := hup _ _
  have h2 : 0 < T (2 * k + 2) L → 0 < T (2 * k + 2) (L + 1) := hup _ _
  rw [hCeven L, hCeven (L + 1), hCeven2 L, hCeven2 (L + 1),
    hCodd L, hCodd (L + 1)]
  omega

/-- Odd-reduction for minimal lengths: with `Lmin d` the least length
at which class `d` is nonempty (`Nat.sInf` of the positivity set),
the tail-quadruple count identities give
`Lmin (2k+1) = min (Lmin (2k)) (Lmin (2k+2))`.  Existence of a
nonempty length for both neighbouring even classes is the explicit
finiteness hypothesis (`hne`, `hne2`); without it `Nat.sInf` of an
empty positivity set is `0` and the formula is meaningless. -/
theorem lmin_odd_eq_min {T C : ℕ → ℕ → ℕ} (k : ℕ)
    (hCeven : ∀ L, C (2 * k) L = 2 * T (2 * k) L)
    (hCeven2 : ∀ L, C (2 * k + 2) L = 2 * T (2 * k + 2) L)
    (hCodd : ∀ L, C (2 * k + 1) L = T (2 * k) L + T (2 * k + 2) L)
    (hne : ∃ L, 0 < C (2 * k) L) (hne2 : ∃ L, 0 < C (2 * k + 2) L) :
    sInf {L | 0 < C (2 * k + 1) L} =
      min (sInf {L | 0 < C (2 * k) L})
        (sInf {L | 0 < C (2 * k + 2) L}) := by
  have hset : {L | 0 < C (2 * k + 1) L} =
      {L | 0 < C (2 * k) L} ∪ {L | 0 < C (2 * k + 2) L} := by
    ext L
    simp only [Set.mem_setOf_eq, Set.mem_union]
    exact tail_count_pos_iff k L hCeven hCeven2 hCodd
  rw [hset]
  apply le_antisymm
  · -- The side attaining the minimum has its `sInf` in the union.
    rcases le_total (sInf {L | 0 < C (2 * k) L})
        (sInf {L | 0 < C (2 * k + 2) L}) with hle | hle
    · rw [min_eq_left hle]
      exact Nat.sInf_le (Or.inl (Nat.sInf_mem hne))
    · rw [min_eq_right hle]
      exact Nat.sInf_le (Or.inr (Nat.sInf_mem hne2))
  · -- Every member of the union is at least the minimum infimum.
    have hne' : ({L | 0 < C (2 * k) L} ∪
        {L | 0 < C (2 * k + 2) L}).Nonempty := by
      obtain ⟨L, hL⟩ := hne
      exact ⟨L, Or.inl hL⟩
    have hmem := Nat.sInf_mem hne'
    rcases hmem with hx | hx
    · exact le_trans (min_le_left _ _) (Nat.sInf_le hx)
    · exact le_trans (min_le_right _ _) (Nat.sInf_le hx)

end CollatzConjecture.SharpPrefixTail
