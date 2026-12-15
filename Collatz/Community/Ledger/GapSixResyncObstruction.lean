import Collatz.Ledger.OddMergerObstruction

/-! Relation-graph obstruction cylinders for the gap-six pair `(X, X-6)` (n-be4ec75c53 §4).
`T = shortcutStep`, `o_n(x) = shortcutOddCount n x`. A contracting resync of `(x, y)` at
clock `n` is `o_n x = o_n y` with slope `3^(o_n x)/2^n < 1`.
* `all_odd`: `X+1 = 2^n m` forces `n` odd steps, with `T^n X + 1 = 3^n m`.
* `no_resync_neg1`, `no_resync_five`: if `X ≡ -1` or `X ≡ 5 (mod 2^H)` then `(X, X-6)` has no
  contracting resync at any clock `n ≤ H`.
* `drift_neg1`, `drift_five`: the odd-count difference `D = o(X) - o(X-6)` equals `j` at clock
  `3j` on `X ≡ -1 (mod 2^(3j))`, and `-(3+j)` at clock `4+2j` on `X ≡ 5 (mod 2^(4+2j))`.
* `loop28`, `loop29`: the gap-six self-loop of length 5 and slope `27/32` on `28, 29 (mod 32)`:
  `32 T^5 X = 27 X + 76` (resp. `+ 49`), `T^5 (X-6) + 6 = T^5 X`, both odd counts `3`.
* `no_short_loop`: no contracting gap-six self-loop has length `n < 5`. -/
namespace CollatzConjecture.GapSixResyncObstruction
open Function

/-- Contracting resync of `(x, y)` at clock `n`. -/
def Resync (n x y : ℕ) : Prop :=
  shortcutOddCount n x = shortcutOddCount n y ∧ 3 ^ shortcutOddCount n x < 2 ^ n

private theorem step_odd {X q : ℕ} (h : X + 1 = 2 * q) : shortcutStep X = 3 * q - 1 ∧ ¬ Even X := by
  have hn : ¬ Even X := by rw [Nat.even_iff]; omega
  refine ⟨?_, hn⟩
  simp only [shortcutStep, hn, if_false]
  omega

private theorem step_even {X q : ℕ} (h : X = 2 * q) : shortcutStep X = q ∧ Even X := by
  have he : Even X := by rw [Nat.even_iff]; omega
  refine ⟨?_, he⟩
  simp only [shortcutStep, he, if_true]
  omega

theorem all_odd : ∀ n X m : ℕ, X + 1 = 2 ^ n * m →
    shortcutStep^[n] X + 1 = 3 ^ n * m ∧ shortcutOddCount n X = n := by
  intro n
  induction n with
  | zero => intro X m h; simp only [pow_zero, one_mul, Function.iterate_zero, id] at h ⊢; exact ⟨by omega, rfl⟩
  | succ n ih =>
    intro X m h
    have h' : X + 1 = 2 * (2 ^ n * m) := by rw [h, pow_succ]; ring
    obtain ⟨st, odd⟩ := step_odd h'
    have hnext : shortcutStep X + 1 = 2 ^ n * (3 * m) := by
      have : 1 ≤ 2 ^ n * m := by omega
      rw [st]
      have e : 2 ^ n * (3 * m) = 3 * (2 ^ n * m) := by ring
      omega
    obtain ⟨a, b⟩ := ih (shortcutStep X) (3 * m) hnext
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply, a, pow_succ]; ring
    · rw [shortcutOddCount, b, if_neg odd]

theorem oddCount_of_dvd {n X : ℕ} (h : 2 ^ n ∣ X + 1) : shortcutOddCount n X = n := by
  obtain ⟨m, hm⟩ := h
  exact (all_odd n X m hm).2

private theorem not_contract (n : ℕ) : ¬ 3 ^ n < 2 ^ n :=
  Nat.not_lt.mpr (Nat.pow_le_pow_left (by decide) n)

/-- An arm with `n` leading odd steps never resyncs contractingly at clock `n`. -/
theorem no_resync_of_dvd {n X Y : ℕ} (h : 2 ^ n ∣ X + 1) : ¬ Resync n X Y ∧ ¬ Resync n Y X := by
  have o := oddCount_of_dvd h
  constructor
  · rintro ⟨_, c⟩; rw [o] at c; exact not_contract n c
  · rintro ⟨e, c⟩; rw [e, o] at c; exact not_contract n c

theorem no_resync_neg1 {H X : ℕ} (hX : (X + 1) % 2 ^ H = 0) {n : ℕ} (hn : n ≤ H) :
    ¬ Resync n X (X - 6) ∧ ¬ Resync n (X - 6) X :=
  no_resync_of_dvd ((Nat.pow_dvd_pow 2 hn).trans (Nat.dvd_of_mod_eq_zero hX))

theorem no_resync_five {H X : ℕ} (hX : X % 2 ^ H = 5) (big : 6 ≤ X) {n : ℕ} (hn : n ≤ H) :
    ¬ Resync n X (X - 6) ∧ ¬ Resync n (X - 6) X := by
  have d : 2 ^ H ∣ X - 6 + 1 := ⟨X / 2 ^ H, by have := Nat.mod_add_div X (2 ^ H); omega⟩
  have := no_resync_of_dvd (Y := X) ((Nat.pow_dvd_pow 2 hn).trans d)
  exact ⟨this.2, this.1⟩

/-- The `-7` arm follows the 2-adic cycle `-7 → -10 → -5 → -7`: two odd steps in three. -/
theorem minus_seven : ∀ j y m : ℕ, y + 7 = 2 ^ (3 * j) * m →
    shortcutStep^[3 * j] y + 7 = 9 ^ j * m ∧ shortcutOddCount (3 * j) y = 2 * j := by
  intro j
  induction j with
  | zero => intro y m h; simp only [Nat.mul_zero, pow_zero, one_mul, Function.iterate_zero, id] at h ⊢; exact ⟨by omega, rfl⟩
  | succ j ih =>
    intro y m h
    set q := 2 ^ (3 * j) * m with hq
    have h8 : y + 7 = 8 * q := by rw [h, hq, show 3 * (j + 1) = 3 * j + 3 by ring, pow_add]; ring
    have q1 : 1 ≤ q := by omega
    obtain ⟨s1, o1⟩ := step_odd (X := y) (q := 4 * q - 3) (by omega)
    obtain ⟨s2, e2⟩ := step_even (X := shortcutStep y) (q := 6 * q - 5) (by omega)
    obtain ⟨s3, o3⟩ := step_odd (X := shortcutStep (shortcutStep y)) (q := 3 * q - 2) (by omega)
    have three : shortcutStep (shortcutStep (shortcutStep y)) + 7 = 2 ^ (3 * j) * (9 * m) := by
      have e : 2 ^ (3 * j) * (9 * m) = 9 * q := by rw [hq]; ring
      omega
    obtain ⟨a, b⟩ := ih _ (9 * m) three
    have it : shortcutStep^[3 * (j + 1)] y =
        shortcutStep^[3 * j] (shortcutStep (shortcutStep (shortcutStep y))) := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply]; rfl
    refine ⟨?_, ?_⟩
    · rw [it, a, pow_succ]; ring
    · rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring, shortcutOddCount, shortcutOddCount,
        shortcutOddCount, b, if_neg o1, if_pos e2, if_neg o3]
      ring

/-- The `1` arm follows the cycle `1 → 2 → 1`: one odd step in two. -/
theorem one_cycle : ∀ j y m : ℕ, y = 1 + 2 ^ (2 * j) * m →
    shortcutStep^[2 * j] y = 1 + 3 ^ j * m ∧ shortcutOddCount (2 * j) y = j := by
  intro j
  induction j with
  | zero => intro y m h; simp only [Nat.mul_zero, pow_zero, one_mul, Function.iterate_zero, id] at h ⊢; exact ⟨by omega, rfl⟩
  | succ j ih =>
    intro y m h
    set q := 2 ^ (2 * j) * m with hq
    have h4 : y = 1 + 4 * q := by rw [h, hq, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; ring
    obtain ⟨s1, o1⟩ := step_odd (X := y) (q := 1 + 2 * q) (by omega)
    obtain ⟨s2, e2⟩ := step_even (X := shortcutStep y) (q := 1 + 3 * q) (by omega)
    have two : shortcutStep (shortcutStep y) = 1 + 2 ^ (2 * j) * (3 * m) := by
      have e : 2 ^ (2 * j) * (3 * m) = 3 * q := by rw [hq]; ring
      omega
    obtain ⟨a, b⟩ := ih _ (3 * m) two
    have it : shortcutStep^[2 * (j + 1)] y = shortcutStep^[2 * j] (shortcutStep (shortcutStep y)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, iterate_add_apply]; rfl
    refine ⟨?_, ?_⟩
    · rw [it, a, pow_succ]; ring
    · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, shortcutOddCount, shortcutOddCount, b,
        if_neg o1, if_pos e2]

/-- The `5` arm: `5 → 8 → 4 → 2 → 1`, then the `1 → 2` cycle. -/
theorem five_arm (j m : ℕ) :
    shortcutOddCount (2 * j + 4) (5 + 2 ^ (2 * j + 4) * m) = j + 1 := by
  set q := 2 ^ (2 * j) * m with hq
  have hX : 5 + 2 ^ (2 * j + 4) * m = 5 + 16 * q := by rw [hq, pow_add]; ring
  rw [hX]
  obtain ⟨s1, o1⟩ := step_odd (X := 5 + 16 * q) (q := 3 + 8 * q) (by omega)
  obtain ⟨s2, e2⟩ := step_even (X := shortcutStep (5 + 16 * q)) (q := 4 + 12 * q) (by omega)
  obtain ⟨s3, e3⟩ := step_even (X := shortcutStep (shortcutStep (5 + 16 * q))) (q := 2 + 6 * q)
    (by omega)
  obtain ⟨s4, e4⟩ := step_even (X := shortcutStep (shortcutStep (shortcutStep (5 + 16 * q))))
    (q := 1 + 3 * q) (by omega)
  have four : shortcutStep (shortcutStep (shortcutStep (shortcutStep (5 + 16 * q)))) =
      1 + 2 ^ (2 * j) * (3 * m) := by
    have e : 2 ^ (2 * j) * (3 * m) = 3 * q := by rw [hq]; ring
    omega
  rw [show 2 * j + 4 = 2 * j + 1 + 1 + 1 + 1 by ring, shortcutOddCount, shortcutOddCount,
    shortcutOddCount, shortcutOddCount, four, (one_cycle j _ (3 * m) rfl).2,
    if_neg o1, if_pos e2, if_pos e3, if_pos e4]

/-- `D_{3j} = j` on `X ≡ -1 (mod 2^(3j))`: the pair `(-1, -7)` drifts to `+∞`. -/
theorem drift_neg1 {j X : ℕ} (hX : (X + 1) % 2 ^ (3 * j) = 0) (big : 6 ≤ X) :
    shortcutOddCount (3 * j) X = 3 * j ∧ shortcutOddCount (3 * j) (X - 6) = 2 * j := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hX
  exact ⟨(all_odd _ X m hm).2, (minus_seven j (X - 6) m (by omega)).2⟩

/-- `D_{4+2j} = -(3+j)` on `X ≡ 5 (mod 2^(4+2j))`: the pair `(5, -1)` drifts to `-∞`. -/
theorem drift_five {j X : ℕ} (hX : X % 2 ^ (2 * j + 4) = 5) (big : 6 ≤ X) :
    shortcutOddCount (2 * j + 4) X = j + 1 ∧
      shortcutOddCount (2 * j + 4) (X - 6) = 2 * j + 4 := by
  have hd := Nat.mod_add_div X (2 ^ (2 * j + 4))
  refine ⟨?_, ?_⟩
  · have e : X = 5 + 2 ^ (2 * j + 4) * (X / 2 ^ (2 * j + 4)) := by omega
    rw [e]; exact five_arm j _
  · exact (all_odd _ (X - 6) (X / 2 ^ (2 * j + 4)) (by omega)).2

theorem oddCount_add_pow : ∀ k r t : ℕ,
    shortcutOddCount k (r + 2 ^ k * t) = shortcutOddCount k r := by
  intro k
  induction k with
  | zero => intro r t; rfl
  | succ k ih =>
    intro r t
    have e : r + 2 ^ (k + 1) * t = r + 2 * (2 ^ k * t) := by rw [pow_succ]; ring
    rw [e, shortcutOddCount, shortcutOddCount]
    by_cases hr : Even r
    · have he : Even (r + 2 * (2 ^ k * t)) := by
        rw [Nat.even_iff] at hr ⊢; omega
      have s : shortcutStep (r + 2 * (2 ^ k * t)) = shortcutStep r + 2 ^ k * t := by
        simp only [shortcutStep, he, hr, if_true]; omega
      rw [s, ih, if_pos he, if_pos hr]
    · have he : ¬ Even (r + 2 * (2 ^ k * t)) := by
        rw [Nat.even_iff] at hr ⊢; omega
      have s : shortcutStep (r + 2 * (2 ^ k * t)) = shortcutStep r + 2 ^ k * (3 * t) := by
        simp only [shortcutStep, he, hr, if_false]
        have : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by ring
        omega
      rw [s, ih, if_neg he, if_neg hr]

theorem loop28 {X : ℕ} (hX : X % 32 = 28) :
    32 * shortcutStep^[5] X = 27 * X + 76 ∧ shortcutStep^[5] (X - 6) + 6 = shortcutStep^[5] X ∧
      shortcutOddCount 5 X = 3 ∧ shortcutOddCount 5 (X - 6) = 3 ∧ Resync 5 X (X - 6) := by
  obtain ⟨t, rfl⟩ : ∃ t, X = 28 + 2 ^ 5 * t := ⟨X / 32, by have := Nat.mod_add_div X 32; omega⟩
  have e6 : 28 + 2 ^ 5 * t - 6 = 22 + 2 ^ 5 * t := by omega
  have a := shortcutIterate_add_pow 5 28 t
  have b := shortcutIterate_add_pow 5 22 t
  have sa : shortcutSlope 5 28 = 27 := by decide
  have sb : shortcutSlope 5 22 = 27 := by decide
  have va : shortcutStep^[5] 28 = 26 := by decide
  have vb : shortcutStep^[5] 22 = 20 := by decide
  have oa : shortcutOddCount 5 (28 + 2 ^ 5 * t) = 3 := by rw [oddCount_add_pow]; decide
  have ob : shortcutOddCount 5 (22 + 2 ^ 5 * t) = 3 := by rw [oddCount_add_pow]; decide
  rw [e6, a, b, sa, sb, va, vb, oa, ob]
  exact ⟨by omega, by omega, rfl, rfl, by rw [oa, ob], by rw [oa]; decide⟩

theorem loop29 {X : ℕ} (hX : X % 32 = 29) :
    32 * shortcutStep^[5] X = 27 * X + 49 ∧ shortcutStep^[5] (X - 6) + 6 = shortcutStep^[5] X ∧
      shortcutOddCount 5 X = 3 ∧ shortcutOddCount 5 (X - 6) = 3 ∧ Resync 5 X (X - 6) := by
  obtain ⟨t, rfl⟩ : ∃ t, X = 29 + 2 ^ 5 * t := ⟨X / 32, by have := Nat.mod_add_div X 32; omega⟩
  have e6 : 29 + 2 ^ 5 * t - 6 = 23 + 2 ^ 5 * t := by omega
  have a := shortcutIterate_add_pow 5 29 t
  have b := shortcutIterate_add_pow 5 23 t
  have sa : shortcutSlope 5 29 = 27 := by decide
  have sb : shortcutSlope 5 23 = 27 := by decide
  have va : shortcutStep^[5] 29 = 26 := by decide
  have vb : shortcutStep^[5] 23 = 20 := by decide
  have oa : shortcutOddCount 5 (29 + 2 ^ 5 * t) = 3 := by rw [oddCount_add_pow]; decide
  have ob : shortcutOddCount 5 (23 + 2 ^ 5 * t) = 3 := by rw [oddCount_add_pow]; decide
  rw [e6, a, b, sa, sb, va, vb, oa, ob]
  exact ⟨by omega, by omega, rfl, rfl, by rw [oa, ob], by rw [oa]; decide⟩

/-- Finite core of minimality: no residue `s < 16` gives a contracting gap-six self-loop of
length `n < 5`. -/
theorem no_short_core : ∀ n < 5, ∀ s < 16,
    ¬ (shortcutOddCount n (s + 6) = shortcutOddCount n s ∧
      3 ^ shortcutOddCount n s < 2 ^ n ∧ shortcutStep^[n] s + 6 = shortcutStep^[n] (s + 6)) := by
  decide

/-- No contracting gap-six self-loop has length `n < 5`: there is no `X ≥ 6` with equal odd
counts, slope `3^o/2^n < 1` and `T^n (X-6) + 6 = T^n X`. -/
theorem no_short_loop {n X : ℕ} (hn : n < 5) (big : 6 ≤ X) :
    ¬ (Resync n X (X - 6) ∧ shortcutStep^[n] (X - 6) + 6 = shortcutStep^[n] X) := by
  rintro ⟨⟨eo, c⟩, g⟩
  set s := (X - 6) % 16
  set t := (X - 6) / 16
  have hs : s < 16 := Nat.mod_lt _ (by decide)
  have d : 16 = 2 ^ n * 2 ^ (4 - n) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]; rfl
  have hy : X - 6 = s + 2 ^ n * (2 ^ (4 - n) * t) := by
    have := Nat.mod_add_div (X - 6) 16
    rw [← mul_assoc, ← d]; omega
  have hx : X = (s + 6) + 2 ^ n * (2 ^ (4 - n) * t) := by omega
  rw [hy] at eo g
  rw [hx] at eo c g
  rw [oddCount_add_pow, oddCount_add_pow] at eo
  rw [oddCount_add_pow] at c
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, shortcutSlope_eq_three_pow,
    shortcutSlope_eq_three_pow, eo] at g
  exact no_short_core n hn s hs ⟨eo, by rw [← eo]; exact c, by omega⟩

#print axioms no_resync_neg1
#print axioms no_resync_five
#print axioms drift_neg1
#print axioms drift_five
#print axioms loop28
#print axioms loop29
#print axioms no_short_loop
end CollatzConjecture.GapSixResyncObstruction
