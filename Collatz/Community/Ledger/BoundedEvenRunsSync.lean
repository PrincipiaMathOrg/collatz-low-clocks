import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.BoundedEvenRunsPayment

/-!
# Shifted-arm synchronization for the bounded-even-run family (lean-26dbba438a31)

The merger test of n-0aa4d8554e. For `X = 3 ^ E * w - 1` with `E = h + 2`, the prefix `(001)^a`
(`5 X = 4 + 8 ^ a y`) and one-odd triples after it, and `x = 3 ^ (E - j) * w - 1` with `j ≤ E`:
if `T^i x = T^l X` with `i, l ≤ n = 3 (a + b)` and `2 ^ (n + 3) ≤ w`, then `i = l` and the shifted
arm has exactly `j` more odd steps.

Integer form of the affine iterate: `2 ^ k (T^k a + 1) = 3 ^ o (a + 1) + K`, with `K ↦ 3 K` on an
odd step and `K ↦ K + 2 ^ k` on an even step. On any start `2 ^ o K ≤ 3 ^ o 2 ^ k`; on `X` the
triple residues `4, 2, 5 (mod 8)` keep `5 K ≤ 9 * 2 ^ (3 t)` at triple boundaries and
`K ≤ 3 * 2 ^ l` everywhere. Clearing the smaller power of two leaves `A w + K = B w + K'` with
`3 ^ min(o, E)` dividing `A` and `B` and both offsets below `3 ^ min(o, E) * w`, so `A = B`.

A triple of three steps from `y` has exactly one odd step iff `y % 8 ∈ {4, 2, 5}` (patterns
`001`, `010`, `100`); `oneOdd_of_mod` connects this to `BoundedEvenRunsPayment.OneOddTriple`.
-/

namespace CollatzConjecture.BoundedEvenRunsSync

open Function

/-- Odd counts are at most the number of steps. -/
theorem oddCount_le (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [shortcutOddCount_succ_last]
    have := Nat.mod_lt (shortcutStep^[k] n) (by norm_num : 0 < 2)
    omega

/-- An odd step multiplies the offset by 3. -/
theorem step_odd {k a K : ℕ}
    (h : 2 ^ k * (shortcutStep^[k] a + 1) = 3 ^ shortcutOddCount k a * (a + 1) + K)
    (hb : shortcutStep^[k] a % 2 = 1) :
    2 ^ (k + 1) * (shortcutStep^[k + 1] a + 1)
      = 3 ^ shortcutOddCount (k + 1) a * (a + 1) + 3 * K := by
  rw [iterate_succ_apply', shortcutOddCount_succ_last, hb]
  set b := shortcutStep^[k] a with hbdef
  have hc : b = 2 * (b / 2) + 1 := by omega
  rw [hc, shortcutStep_two_mul_add_one]
  rw [hc] at h
  rw [pow_succ, pow_succ]
  calc 2 ^ k * 2 * (3 * (b / 2) + 2 + 1) = 3 * (2 ^ k * (2 * (b / 2) + 1 + 1)) := by ring
    _ = 3 * (3 ^ shortcutOddCount k a * (a + 1) + K) := by rw [h]
    _ = _ := by ring

/-- An even step adds `2 ^ k` to the offset. -/
theorem step_even {k a K : ℕ}
    (h : 2 ^ k * (shortcutStep^[k] a + 1) = 3 ^ shortcutOddCount k a * (a + 1) + K)
    (hb : shortcutStep^[k] a % 2 = 0) :
    2 ^ (k + 1) * (shortcutStep^[k + 1] a + 1)
      = 3 ^ shortcutOddCount (k + 1) a * (a + 1) + (K + 2 ^ k) := by
  rw [iterate_succ_apply', shortcutOddCount_succ_last, hb, Nat.add_zero]
  set b := shortcutStep^[k] a with hbdef
  have hc : b = 2 * (b / 2) := by omega
  rw [hc, shortcutStep_two_mul]
  rw [hc] at h
  rw [pow_succ]
  calc 2 ^ k * 2 * (b / 2 + 1) = 2 ^ k * (2 * (b / 2) + 1) + 2 ^ k := by ring
    _ = _ := by rw [h]; ring

/-- The affine form on any start, with `2 ^ o K ≤ 3 ^ o 2 ^ k`. -/
theorem affine (a : ℕ) : ∀ k, ∃ K, 2 ^ k * (shortcutStep^[k] a + 1)
    = 3 ^ shortcutOddCount k a * (a + 1) + K ∧
    2 ^ shortcutOddCount k a * K ≤ 3 ^ shortcutOddCount k a * 2 ^ k := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp [shortcutOddCount], by simp⟩
  | succ k ih =>
    obtain ⟨K, hK, hb⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] a) with he | ho
    · refine ⟨K + 2 ^ k, step_even hK he, ?_⟩
      rw [shortcutOddCount_succ_last, he, Nat.add_zero]
      have : 2 ^ shortcutOddCount k a ≤ 3 ^ shortcutOddCount k a :=
        Nat.pow_le_pow_left (by norm_num) _
      have : 2 ^ shortcutOddCount k a * 2 ^ k ≤ 3 ^ shortcutOddCount k a * 2 ^ k :=
        Nat.mul_le_mul_right _ this
      rw [pow_succ]; nlinarith
    · refine ⟨3 * K, step_odd hK ho, ?_⟩
      rw [shortcutOddCount_succ_last, ho, pow_succ, pow_succ, pow_succ]
      nlinarith

/-- Parities inside a triple from `y ≡ 4 (mod 8)`: pattern `001`. -/
theorem par4 {y : ℕ} (h : y % 8 = 4) :
    y % 2 = 0 ∧ shortcutStep y % 2 = 0 ∧ shortcutStep (shortcutStep y) % 2 = 1 := by
  have hy : y = 2 * (2 * (2 * (y / 8) + 1)) := by omega
  rw [hy, shortcutStep_two_mul, shortcutStep_two_mul]; omega

/-- Pattern `010` from `y ≡ 2 (mod 8)`. -/
theorem par2 {y : ℕ} (h : y % 8 = 2) :
    y % 2 = 0 ∧ shortcutStep y % 2 = 1 ∧ shortcutStep (shortcutStep y) % 2 = 0 := by
  have hy : y = 2 * (2 * (2 * (y / 8)) + 1) := by omega
  rw [hy, shortcutStep_two_mul, shortcutStep_two_mul_add_one]; omega

/-- Pattern `100` from `y ≡ 5 (mod 8)`. -/
theorem par5 {y : ℕ} (h : y % 8 = 5) :
    y % 2 = 1 ∧ shortcutStep y % 2 = 0 ∧ shortcutStep (shortcutStep y) % 2 = 0 := by
  have hy : y = 2 * (4 * (y / 8) + 2) + 1 := by omega
  rw [hy, shortcutStep_two_mul_add_one,
    show 3 * (4 * (y / 8) + 2) + 2 = 2 * (2 * (3 * (y / 8) + 2)) by ring,
    shortcutStep_two_mul]; omega

/-- Residues `4, 2, 5 (mod 8)` give the one-odd triple relation used for payment. -/
theorem oneOdd_of_mod {y : ℕ} (h : y % 8 = 4 ∨ y % 8 = 2 ∨ y % 8 = 5) :
    8 * shortcutStep^[3] y = 3 * y + 4 ∨ 8 * shortcutStep^[3] y = 3 * y + 2 ∨
      8 * shortcutStep^[3] y = 3 * y + 1 := by
  rcases h with h | h | h
  · left
    have hy : y = 2 * (2 * (2 * (y / 8) + 1)) := by omega
    rw [hy]; simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]; ring
  · right; left
    have hy : y = 2 * (2 * (2 * (y / 8)) + 1) := by omega
    rw [hy]; simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]
    rw [show 3 * (2 * (y / 8)) + 2 = 2 * (3 * (y / 8) + 1) by ring, shortcutStep_two_mul]; ring
  · right; right
    have hy : y = 2 * (4 * (y / 8) + 2) + 1 := by omega
    rw [hy]; simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul_add_one]
    rw [show 3 * (4 * (y / 8) + 2) + 2 = 2 * (2 * (3 * (y / 8) + 2)) by ring,
      shortcutStep_two_mul, shortcutStep_two_mul]; ring

/-- One triple on the `X` side: from a boundary offset with `5 K ≤ 9 * 2 ^ k` and a residue in
`{4, 2, 5}`, every offset inside stays `≤ 3 * 2 ^ k'` and the next boundary offset satisfies the
same `5 K ≤ 9 * 2 ^ (k + 3)`. -/
theorem triple {X k K : ℕ}
    (hK : 2 ^ k * (shortcutStep^[k] X + 1) = 3 ^ shortcutOddCount k X * (X + 1) + K)
    (hb : 5 * K ≤ 9 * 2 ^ k)
    (hr : shortcutStep^[k] X % 8 = 4 ∨ shortcutStep^[k] X % 8 = 2 ∨ shortcutStep^[k] X % 8 = 5) :
    (∃ K1, 2 ^ (k + 1) * (shortcutStep^[k + 1] X + 1)
        = 3 ^ shortcutOddCount (k + 1) X * (X + 1) + K1 ∧ K1 ≤ 3 * 2 ^ (k + 1)) ∧
    (∃ K2, 2 ^ (k + 2) * (shortcutStep^[k + 2] X + 1)
        = 3 ^ shortcutOddCount (k + 2) X * (X + 1) + K2 ∧ K2 ≤ 3 * 2 ^ (k + 2)) ∧
    (∃ K3, 2 ^ (k + 3) * (shortcutStep^[k + 3] X + 1)
        = 3 ^ shortcutOddCount (k + 3) X * (X + 1) + K3 ∧ 5 * K3 ≤ 9 * 2 ^ (k + 3)) := by
  have e1 : shortcutStep^[k + 1] X = shortcutStep (shortcutStep^[k] X) := iterate_succ_apply' _ _ _
  have e2 : shortcutStep^[k + 2] X = shortcutStep (shortcutStep (shortcutStep^[k] X)) := by
    rw [show k + 2 = (k + 1) + 1 by ring, iterate_succ_apply', e1]
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
  rcases hr with hr | hr | hr
  · obtain ⟨q0, q1, q2⟩ := par4 hr
    have s1 := step_even hK q0
    have s2 := step_even s1 (by rw [e1]; exact q1)
    have s3 := step_odd s2 (by rw [e2]; exact q2)
    refine ⟨⟨_, s1, ?_⟩, ⟨_, s2, ?_⟩, ⟨_, s3, ?_⟩⟩ <;> rw [← p1] at * <;> omega
  · obtain ⟨q0, q1, q2⟩ := par2 hr
    have s1 := step_even hK q0
    have s2 := step_odd s1 (by rw [e1]; exact q1)
    have s3 := step_even s2 (by rw [e2]; exact q2)
    refine ⟨⟨_, s1, ?_⟩, ⟨_, s2, ?_⟩, ⟨_, s3, ?_⟩⟩ <;> omega
  · obtain ⟨q0, q1, q2⟩ := par5 hr
    have s1 := step_odd hK q0
    have s2 := step_even s1 (by rw [e1]; exact q1)
    have s3 := step_even s2 (by rw [e2]; exact q2)
    refine ⟨⟨_, s1, ?_⟩, ⟨_, s2, ?_⟩, ⟨_, s3, ?_⟩⟩ <;> omega

/-- The `X` side: offsets stay `≤ 3 * 2 ^ l` for `l ≤ 3 N`, given residues on every triple. -/
theorem X_side {X N : ℕ}
    (hr : ∀ t < N, shortcutStep^[3 * t] X % 8 = 4 ∨ shortcutStep^[3 * t] X % 8 = 2 ∨
      shortcutStep^[3 * t] X % 8 = 5) :
    ∀ l, l ≤ 3 * N → ∃ K, 2 ^ l * (shortcutStep^[l] X + 1)
      = 3 ^ shortcutOddCount l X * (X + 1) + K ∧ K ≤ 3 * 2 ^ l := by
  have bd : ∀ t, t ≤ N → ∃ K, 2 ^ (3 * t) * (shortcutStep^[3 * t] X + 1)
      = 3 ^ shortcutOddCount (3 * t) X * (X + 1) + K ∧ 5 * K ≤ 9 * 2 ^ (3 * t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, by simp [shortcutOddCount], by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨K, hK, hb⟩ := ih (by omega)
      obtain ⟨-, -, K3, h3, b3⟩ := triple hK hb (hr t (by omega))
      exact ⟨K3, by rw [show 3 * (t + 1) = 3 * t + 3 by ring]; exact h3,
        by rw [show 3 * (t + 1) = 3 * t + 3 by ring]; exact b3⟩
  intro l hl
  rcases Nat.lt_or_ge l (3 * N) with hlt | hge
  · obtain ⟨K, hK, hb⟩ := bd (l / 3) (by omega)
    obtain ⟨⟨K1, h1, b1⟩, ⟨K2, h2, b2⟩, -⟩ := triple hK hb (hr (l / 3) (by omega))
    rcases (by omega : l = 3 * (l / 3) ∨ l = 3 * (l / 3) + 1 ∨ l = 3 * (l / 3) + 2)
      with e | e | e
    · refine ⟨K, by rw [e]; exact hK, ?_⟩
      have : 5 * K ≤ 15 * 2 ^ (3 * (l / 3)) := by omega
      rw [e]; omega
    · exact ⟨K1, by rw [e]; exact h1, by rw [e]; exact b1⟩
    · exact ⟨K2, by rw [e]; exact h2, by rw [e]; exact b2⟩
  · have e : l = 3 * N := by omega
    obtain ⟨K, hK, hb⟩ := bd N le_rfl
    exact ⟨K, by rw [e]; exact hK, by rw [e]; omega⟩

/-- Two affine values that agree, with slopes divisible by `M` and offsets below `M * w`,
have equal slopes. -/
theorem eq_of_close {A B K K' w M : ℕ} (_hM : 0 < M) (hA : M ∣ A) (hB : M ∣ B)
    (hK : K < M * w) (hK' : K' < M * w) (h : A * w + K = B * w + K') : A = B := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have d : M ∣ B - A := Nat.dvd_sub hB hA
    have : M ≤ B - A := Nat.le_of_dvd (by omega) d
    have : (A + M) * w ≤ B * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have d : M ∣ A - B := Nat.dvd_sub hA hB
    have : M ≤ A - B := Nat.le_of_dvd (by omega) d
    have : (B + M) * w ≤ A * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- `3 ^ o ≤ 2 ^ o * 3 ^ min o E` when `o ≤ 2 E`. -/
theorem three_pow_le {o E : ℕ} (h : o ≤ 2 * E) : 3 ^ o ≤ 2 ^ o * 3 ^ min o E := by
  rcases le_total o E with hoE | hoE
  · rw [min_eq_left hoE]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [min_eq_right hoE]
    calc 3 ^ o = 3 ^ (o - E) * 3 ^ E := by rw [← pow_add]; congr 1; omega
      _ ≤ 4 ^ (o - E) * 3 ^ E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (2 * (o - E)) * 3 ^ E := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ o * 3 ^ E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Synchronization.** -/
theorem sync {h w y j i l : ℕ} (_hh : 400 ≤ h)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (free : ∀ t, h / 3 ≤ t → t < h / 3 + 2 * h / 15 →
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 4 ∨
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 2 ∨
      shortcutStep^[3 * t] (3 ^ (h + 2) * w - 1) % 8 = 5)
    (mlo : 3 * (h / 3 + 2 * h / 15) + 4 ≤ Nat.log2 w + 1)
    (hj : j ≤ h + 2) (hi : i ≤ 3 * (h / 3 + 2 * h / 15)) (hl : l ≤ 3 * (h / 3 + 2 * h / 15))
    (meet : shortcutStep^[i] (3 ^ (h + 2 - j) * w - 1)
      = shortcutStep^[l] (3 ^ (h + 2) * w - 1)) :
    i = l ∧ shortcutOddCount i (3 ^ (h + 2 - j) * w - 1)
      = shortcutOddCount l (3 ^ (h + 2) * w - 1) + j := by
  set n := 3 * (h / 3 + 2 * h / 15) with hn
  set E := h + 2 with hE
  set X := 3 ^ E * w - 1 with hX
  set x := 3 ^ (E - j) * w - 1 with hx
  have wne : w ≠ 0 := by rintro rfl; simp at mlo
  have wbig : 2 ^ (n + 3) ≤ w :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le wne)
  have wpos : 0 < w := Nat.pos_of_ne_zero wne
  have X1 : X + 1 = 3 ^ E * w := by
    have : 0 < 3 ^ E * w := by positivity
    omega
  have x1 : x + 1 = 3 ^ (E - j) * w := by
    have : 0 < 3 ^ (E - j) * w := by positivity
    omega
  -- residues on every triple of X
  have hr : ∀ t < h / 3 + 2 * h / 15, shortcutStep^[3 * t] X % 8 = 4 ∨
      shortcutStep^[3 * t] X % 8 = 2 ∨ shortcutStep^[3 * t] X % 8 = 5 := by
    intro t ht
    rcases Nat.lt_or_ge t (h / 3) with hta | hta
    · left
      have p := BoundedEvenRunsPayment.prefix_form pre t hta.le
      set D := 3 ^ t * 8 ^ (h / 3 - t - 1) * y
      have e8 : 3 ^ t * 8 ^ (h / 3 - t) * y = 8 * D := by
        rw [show h / 3 - t = (h / 3 - t - 1) + 1 by omega, pow_succ]; ring
      rw [e8] at p
      omega
    · exact free t hta ht
  obtain ⟨K', hK', bK'⟩ := X_side hr l hl
  obtain ⟨K, hK, bK⟩ := affine x i
  set o := shortcutOddCount i x
  set u := shortcutOddCount l X
  set V := shortcutStep^[i] x
  have hV : shortcutStep^[l] X = V := meet.symm
  rw [hV, X1] at hK'
  rw [x1] at hK
  have ho : o ≤ i := oddCount_le i x
  set μ := min o E
  have tp := three_pow_le (o := o) (E := E) (by omega)
  -- K ≤ 3^μ 2^i
  have Kle : K ≤ 3 ^ μ * 2 ^ i := by
    have : 2 ^ o * K ≤ 2 ^ o * (3 ^ μ * 2 ^ i) := by
      calc 2 ^ o * K ≤ 3 ^ o * 2 ^ i := bK
        _ ≤ 2 ^ o * 3 ^ μ * 2 ^ i := Nat.mul_le_mul_right _ tp
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have M1 : 1 ≤ 3 ^ μ := Nat.one_le_pow _ _ (by norm_num)
  have wn : 3 * 2 ^ n < w := by
    have : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
    omega
  have dA : 3 ^ μ ∣ 3 ^ (o + (E - j)) := pow_dvd_pow 3 (by omega)
  have dB : 3 ^ μ ∣ 3 ^ (u + E) := pow_dvd_pow 3 (by omega)
  have pin : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi
  have pln : 2 ^ l ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hl
  rcases le_total l i with hli | hil
  · -- clear 2^l: multiply the X equation by 2^(i-l)
    set d := i - l
    have e : 3 ^ (o + (E - j)) * w + K = (2 ^ d * 3 ^ (u + E)) * w + 2 ^ d * K' := by
      have h1 : 2 ^ i * (V + 1) = 2 ^ d * (2 ^ l * (V + 1)) := by
        rw [← mul_assoc, ← pow_add, show d + l = i by omega]
      rw [hK, hK'] at h1
      rw [pow_add, pow_add]
      calc 3 ^ o * 3 ^ (E - j) * w + K = 3 ^ o * (3 ^ (E - j) * w) + K := by ring
        _ = 2 ^ d * (3 ^ u * (3 ^ E * w) + K') := h1
        _ = _ := by ring
    have dB' : 3 ^ μ ∣ 2 ^ d * 3 ^ (u + E) := Dvd.dvd.mul_left dB _
    have c1 : K < 3 ^ μ * w := by
      calc K ≤ 3 ^ μ * 2 ^ i := Kle
        _ ≤ 3 ^ μ * 2 ^ n := Nat.mul_le_mul_left _ pin
        _ < 3 ^ μ * w := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have c2 : 2 ^ d * K' < 3 ^ μ * w := by
      have : 2 ^ d * K' ≤ 3 * 2 ^ i := by
        calc 2 ^ d * K' ≤ 2 ^ d * (3 * 2 ^ l) := Nat.mul_le_mul_left _ bK'
          _ = 3 * (2 ^ d * 2 ^ l) := by ring
          _ = 3 * 2 ^ i := by rw [← pow_add, show d + l = i by omega]
      have : 3 * 2 ^ i ≤ 3 * 2 ^ n := Nat.mul_le_mul_left _ pin
      have : w ≤ 3 ^ μ * w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have AB := eq_of_close (by omega) dA dB' c1 c2 e
    have d0 : d = 0 := by
      by_contra hd
      have : 2 ∣ 3 ^ (o + (E - j)) := by
        rw [AB]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hd) _
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)
      omega
    rw [d0, pow_zero, one_mul] at AB
    have ex : o + (E - j) = u + E := Nat.pow_right_injective (by norm_num : 2 ≤ 3) AB
    exact ⟨by omega, by omega⟩
  · -- clear 2^i: multiply the x equation by 2^(l-i)
    set d := l - i
    have e : (2 ^ d * 3 ^ (o + (E - j))) * w + 2 ^ d * K = 3 ^ (u + E) * w + K' := by
      have h1 : 2 ^ l * (V + 1) = 2 ^ d * (2 ^ i * (V + 1)) := by
        rw [← mul_assoc, ← pow_add, show d + i = l by omega]
      rw [hK, hK'] at h1
      rw [pow_add, pow_add]
      calc 2 ^ d * (3 ^ o * 3 ^ (E - j)) * w + 2 ^ d * K
          = 2 ^ d * (3 ^ o * (3 ^ (E - j) * w) + K) := by ring
        _ = 3 ^ u * (3 ^ E * w) + K' := h1.symm
        _ = _ := by ring
    have dA' : 3 ^ μ ∣ 2 ^ d * 3 ^ (o + (E - j)) := Dvd.dvd.mul_left dA _
    have c1 : 2 ^ d * K < 3 ^ μ * w := by
      calc 2 ^ d * K ≤ 2 ^ d * (3 ^ μ * 2 ^ i) := Nat.mul_le_mul_left _ Kle
        _ = 3 ^ μ * 2 ^ l := by rw [← show 2 ^ d * 2 ^ i = 2 ^ l by
              rw [← pow_add, show d + i = l by omega]]; ring
        _ ≤ 3 ^ μ * 2 ^ n := Nat.mul_le_mul_left _ pln
        _ < 3 ^ μ * w := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have c2 : K' < 3 ^ μ * w := by
      have : 3 * 2 ^ l ≤ 3 * 2 ^ n := Nat.mul_le_mul_left _ pln
      have : w ≤ 3 ^ μ * w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have AB := eq_of_close (by omega) dA' dB c1 c2 e
    have d0 : d = 0 := by
      by_contra hd
      have : 2 ∣ 3 ^ (u + E) := by
        rw [← AB]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hd) _
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)
      omega
    rw [d0, pow_zero, one_mul] at AB
    have ex : o + (E - j) = u + E := Nat.pow_right_injective (by norm_num : 2 ≤ 3) AB
    exact ⟨by omega, by omega⟩

#print axioms sync

end CollatzConjecture.BoundedEvenRunsSync
