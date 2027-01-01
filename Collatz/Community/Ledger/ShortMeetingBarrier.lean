import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.LockedTernaryCore
import Collatz.Community.Ledger.GapSixMergerCylinders

/-!
# No uniform clock for ordinary meetings below a doubly congruent target

Paper source: the S43 review `docs/lean/s43.md` of the collatz-approach-rating
repository, which extends P049 page 2. Write `T` for `shortcutStep`.

* `meet_ge`: let `2^(K+1) ∣ H+1`, `3^(K+1) ∣ H-a` with `a = 1` or `a = 3` and
  `a ≤ H`. If `T^j y = T^i H` with `i, j ≤ K+1`, then `H ≤ y`.
* `four_targets`: if `2^(K+1) ∣ m+1` and `3^(K+1) ∣ m-1`, no `y < m` meets any of
  `m, 2m+1, 3m+1, 3m+2` with both clocks at most `K`.
* `exists_family`: such `m` exist above every bound (Chinese remainders).
* `no_uniform_clock`: for every clock bound `K` there are arbitrarily large `m` with
  no ordinary meeting below `m` at clocks `≤ K`.

The `-1` line is `LockedTernaryCore.odd_run` and the slope form is
`GapSixMergerCylinders.slope_pow3`.

Proof (the companion argument of the review). The word of `y` is run backwards from
`T^i H`. The same inverse moves applied to `-1` stay `≤ -1`, so the composed affine map
has slope at least one once its value at `a` is at least `a`. Up to backward step `i`
the value at `a` is at least `(3/2)^(i-k)(a+1) - 1`; from step `i` on it is an integer,
because `3^(K+1) ∣ H - a`, and integral inverse moves keep it `≥ a` for `a = 1, 3`.

Relation to the ledger: for `a = 3` (targets `2m+1`, `3m+2`) the projection theorem
`OddForkProjection.shifted` (ChristianKudeba; `c = 3`, `3^K ∣ n - 3`, `2^h ∣ n + 1`)
already gives the stronger `h + K < shortcutOddCount j m`. It needs `3 ∣ n`, so it does
not reach the `a = 1` targets `m`, `3m+1`; here both cases use one companion argument.

Scope: arithmetic only. That this family lies inside the D84 residual products (all
fixed P041 contacts use clocks `≤ 23`) is the review's claim and is not formalized here.
-/

namespace CollatzConjecture.ShortMeetingBarrier

open Function
open LockedTernaryCore (odd_run)
open GapSixMergerCylinders (slope_pow3)

theorem step_def (x : ℕ) :
    shortcutStep x = if Even x then x / 2 else (3 * x + 1) / 2 := rfl

theorem slope_succ (n x : ℕ) :
    shortcutSlope (n + 1) x =
      (if Even x then 1 else 3) * shortcutSlope n (shortcutStep x) := rfl

theorem slope_zero (x : ℕ) : shortcutSlope 0 x = 1 := rfl

/-- The companion slope `(3/2)^i · 2^n / slope`. -/
noncomputable def lam (i n x : ℕ) : ℚ := (3 : ℚ) ^ i * 2 ^ n / (2 ^ i * shortcutSlope n x)

/-- The companion of `x` through the value `Q`. -/
noncomputable def U (i n x : ℕ) (Q : ℚ) : ℚ := x - lam i n x * Q

theorem U_sub (i n x : ℕ) (Q₁ Q₂ : ℚ) :
    U i n x Q₁ = U i n x Q₂ + lam i n x * (Q₂ - Q₁) := by
  unfold U; ring

/-- One forward step of `x` is one inverse move of the companion. -/
theorem U_succ (i n x : ℕ) (Q : ℚ) :
    U i (n + 1) x Q = if Even x then 2 * U i n (shortcutStep x) Q
      else (2 * U i n (shortcutStep x) Q - 1) / 3 := by
  obtain ⟨r, -, e⟩ := slope_pow3 n (shortcutStep x)
  have hstep := step_def x
  simp only [U, lam, slope_succ, e]
  push_cast
  generalize shortcutStep x = y at hstep ⊢
  split_ifs at hstep ⊢ with h
  · rw [Nat.even_iff] at h
    have hx : (x : ℚ) = 2 * y := by
      have : x = 2 * y := by omega
      exact_mod_cast this
    rw [hx]
    field_simp
    ring
  · rw [Nat.even_iff] at h
    have hx : (x : ℚ) = (2 * y - 1) / 3 := by
      have : 3 * x + 1 = 2 * y := by omega
      have h' : (3 : ℚ) * x + 1 = 2 * y := by exact_mod_cast this
      linarith
    rw [hx]
    field_simp
    ring

section Companion

variable {K H a i c d : ℕ}

/-- The target value on the `-1` line. -/
theorem target_cast (hc : H + 1 = 2 ^ (K + 1) * c) (hi : i ≤ K + 1) :
    ((shortcutStep^[i] H : ℕ) : ℚ) + 1 = (3 / 2 : ℚ) ^ i * ((H : ℚ) + 1) := by
  have hpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  have hsplit : 2 ^ (K + 1) = 2 ^ i * 2 ^ (K + 1 - i) := by
    rw [← pow_add]; congr 1; omega
  have hH : H = 2 ^ i * (2 ^ (K + 1 - i) * c) - 1 := by
    rw [← mul_assoc, ← hsplit]; omega
  have hpc : 0 < 2 ^ (K + 1 - i) * c := Nat.mul_pos (by positivity) hpos
  rw [hH, odd_run i _ hpc]
  have h3 : 1 ≤ 3 ^ i * (2 ^ (K + 1 - i) * c) := Nat.mul_pos (by positivity) hpc
  have h2 : 1 ≤ 2 ^ i * (2 ^ (K + 1 - i) * c) := Nat.mul_pos (by positivity) hpc
  rw [Nat.cast_sub h3, Nat.cast_sub h2]
  push_cast
  rw [div_pow]
  field_simp
  ring

/-- From clock `i` on, the companion at `a` is an integer. -/
theorem U_int (hd : H = a + 3 ^ (K + 1) * d) {n x : ℕ} (hin : i ≤ n) (hn : n ≤ K + 1) :
    ∃ q : ℤ, (q : ℚ) = U i n x ((H : ℚ) - a) := by
  obtain ⟨r, hr, e⟩ := slope_pow3 n x
  have hHa : (H : ℚ) - a = 3 ^ (K + 1) * d := by
    rw [hd]; push_cast; ring
  refine ⟨x - 2 ^ (n - i) * 3 ^ i * 3 ^ (K + 1 - r) * d, ?_⟩
  simp only [U, lam, e, hHa]
  have h1 : (2 : ℚ) ^ n = 2 ^ i * 2 ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (3 : ℚ) ^ (K + 1) = 3 ^ r * 3 ^ (K + 1 - r) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [h1, h2]
  field_simp

theorem companion (hc : H + 1 = 2 ^ (K + 1) * c) (hd : H = a + 3 ^ (K + 1) * d)
    (ha : a = 1 ∨ a = 3) (hi : i ≤ K + 1) :
    ∀ n x, n ≤ K + 1 → shortcutStep^[n] x = shortcutStep^[i] H →
      U i n x ((H : ℚ) + 1) ≤ -1 ∧
      (n ≤ i → (3 / 2 : ℚ) ^ (i - n) * ((a : ℚ) + 1) - 1 ≤ U i n x ((H : ℚ) - a)) ∧
      (i ≤ n → ∃ q : ℤ, (a : ℤ) ≤ q ∧ (q : ℚ) = U i n x ((H : ℚ) - a)) := by
  have tz := target_cast hc hi
  intro n
  induction n with
  | zero =>
    intro x _ hx
    simp only [iterate_zero, id_eq] at hx
    subst hx
    have hl : lam i 0 (shortcutStep^[i] H) = (3 / 2 : ℚ) ^ i := by
      simp only [lam, slope_zero, pow_zero, Nat.cast_one, mul_one]
      rw [div_pow]
    have hU1 : U i 0 (shortcutStep^[i] H) ((H : ℚ) + 1) = -1 := by
      simp only [U, hl]; linarith
    refine ⟨hU1.le, fun _ => ?_, fun h => ?_⟩
    · rw [U_sub i 0 _ _ ((H : ℚ) + 1), hU1, hl, Nat.sub_zero]
      apply le_of_eq; ring
    · have hi0 : i = 0 := by omega
      refine ⟨a, le_rfl, ?_⟩
      subst hi0
      simp only [U, lam, slope_zero, pow_zero, iterate_zero, id_eq]
      push_cast
      ring
  | succ n ih =>
    intro x hn hx
    rw [iterate_succ_apply] at hx
    obtain ⟨A, B, C⟩ := ih (shortcutStep x) (by omega) hx
    have hA : U i (n + 1) x ((H : ℚ) + 1) ≤ -1 := by
      rw [U_succ]
      split_ifs
      · linarith
      · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]; linarith
    have hB : n + 1 ≤ i →
        (3 / 2 : ℚ) ^ (i - (n + 1)) * ((a : ℚ) + 1) - 1 ≤ U i (n + 1) x ((H : ℚ) - a) := by
      intro h
      have B' := B (by omega)
      have hp : (3 / 2 : ℚ) ^ (i - n) = 3 / 2 * (3 / 2 : ℚ) ^ (i - (n + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hp] at B'
      have one : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (i - (n + 1)) := one_le_pow₀ (by norm_num)
      have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
      set X := (3 / 2 : ℚ) ^ (i - (n + 1)) * ((a : ℚ) + 1) with hX
      have hX1 : 1 ≤ X := by nlinarith
      have B'' : 3 / 2 * X - 1 ≤ U i n (shortcutStep x) ((H : ℚ) - a) := by
        rw [hX]; linarith
      rw [U_succ]
      split_ifs
      · linarith
      · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]; linarith
    refine ⟨hA, hB, fun h => ?_⟩
    obtain ⟨q, hq⟩ := U_int (i := i) (x := x) hd h hn
    refine ⟨q, ?_, hq⟩
    rcases Nat.lt_or_ge n i with hlt | hge
    · have hb := hB (by omega)
      rw [show i - (n + 1) = 0 by omega, pow_zero, one_mul] at hb
      have : (a : ℚ) ≤ q := by rw [hq]; linarith
      exact_mod_cast this
    · obtain ⟨q', hq', e'⟩ := C hge
      have hrec := U_succ i n x ((H : ℚ) - a)
      rw [← hq, ← e'] at hrec
      split_ifs at hrec
      · have : q = 2 * q' := by exact_mod_cast hrec
        omega
      · have h3 : (3 : ℚ) * q = 2 * q' - 1 := by rw [hrec]; ring
        have : 3 * q = 2 * q' - 1 := by exact_mod_cast h3
        rcases ha with rfl | rfl
        · push_cast at hq' ⊢; omega
        · push_cast at hq' ⊢; omega

end Companion

/-- **The barrier lemma.** -/
theorem meet_ge {K H a y i j : ℕ} (ha : a = 1 ∨ a = 3) (h2 : 2 ^ (K + 1) ∣ H + 1)
    (h3 : 3 ^ (K + 1) ∣ H - a) (hle : a ≤ H) (hi : i ≤ K + 1) (hj : j ≤ K + 1)
    (e : shortcutStep^[j] y = shortcutStep^[i] H) : H ≤ y := by
  obtain ⟨c, hc⟩ := h2
  obtain ⟨d, hd⟩ := h3
  have hd' : H = a + 3 ^ (K + 1) * d := by omega
  obtain ⟨A, B, C⟩ := companion hc hd' ha hi j y hj e
  have hU : (a : ℚ) ≤ U i j y ((H : ℚ) - a) := by
    rcases le_total j i with h | h
    · have hb := B h
      have one : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (i - j) := one_le_pow₀ (by norm_num)
      have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
      nlinarith
    · obtain ⟨q, hq, hq'⟩ := C h
      rw [← hq']
      exact_mod_cast hq
  have hsub := U_sub i j y ((H : ℚ) - a) ((H : ℚ) + 1)
  have hlam : 1 ≤ lam i j y := by
    have h1 : 1 * ((a : ℚ) + 1) ≤ lam i j y * ((a : ℚ) + 1) := by
      rw [hsub] at hU; linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hy : (y : ℚ) = U i j y ((H : ℚ) - a) + lam i j y * ((H : ℚ) - a) := by
    unfold U; ring
  have hHa : (0 : ℚ) ≤ (H : ℚ) - a := by
    have : (a : ℚ) ≤ H := by exact_mod_cast hle
    linarith
  have hm := mul_le_mul_of_nonneg_right hlam hHa
  have : (H : ℚ) ≤ y := by rw [hy]; linarith
  exact_mod_cast this

/-- The four ordinary targets of S43, at clocks at most `K`. -/
theorem four_targets {K m y i j : ℕ} (h2 : 2 ^ (K + 1) ∣ m + 1) (h3 : 3 ^ (K + 1) ∣ m - 1)
    (hm : 1 ≤ m) (hi : i ≤ K) (hj : j ≤ K) (hy : y < m) :
    shortcutStep^[j] y ≠ shortcutStep^[i] m ∧
    shortcutStep^[j] y ≠ shortcutStep^[i] (2 * m + 1) ∧
    shortcutStep^[j] y ≠ shortcutStep^[i] (3 * m + 1) ∧
    shortcutStep^[j] y ≠ shortcutStep^[i] (3 * m + 2) := by
  have two : 2 ∣ m + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero K)).trans h2
  have hodd : m % 2 = 1 := by omega
  have d2 : 2 ^ (K + 1) ∣ 2 * m + 1 + 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; exact Dvd.dvd.mul_left h2 2
  have d3 : 3 ^ (K + 1) ∣ 2 * m + 1 - 3 := by
    rw [show 2 * m + 1 - 3 = 2 * (m - 1) by omega]; exact Dvd.dvd.mul_left h3 2
  have tm : shortcutStep (3 * m + 1) = shortcutStep m := by
    have e1 : Even (3 * m + 1) := by rw [Nat.even_iff]; omega
    have e2 : ¬ Even m := by rw [Nat.even_iff]; omega
    rw [step_def, step_def, if_pos e1, if_neg e2]
  have t2 : shortcutStep (2 * m + 1) = 3 * m + 2 := by
    have e2 : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
    rw [step_def, if_neg e2]
    omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := meet_ge (Or.inl rfl) h2 h3 hm (by omega) (by omega) e
    omega
  · have := meet_ge (Or.inr rfl) d2 d3 (by omega) (by omega) (by omega) e
    omega
  · have e' : shortcutStep^[j + 1] y = shortcutStep^[i + 1] m := by
      rw [iterate_succ_apply', e, ← iterate_succ_apply' shortcutStep i (3 * m + 1),
        iterate_succ_apply, tm, ← iterate_succ_apply]
    have := meet_ge (Or.inl rfl) h2 h3 hm (by omega) (by omega) e'
    omega
  · rw [← t2, ← iterate_succ_apply] at e
    have := meet_ge (Or.inr rfl) d2 d3 (by omega) (by omega) (by omega) e
    omega

/-- The family is unbounded. -/
theorem exists_family (K N : ℕ) :
    ∃ m, N ≤ m ∧ 1 ≤ m ∧ 2 ^ (K + 1) ∣ m + 1 ∧ 3 ^ (K + 1) ∣ m - 1 := by
  have co : Nat.Coprime (2 ^ (K + 1)) (3 ^ (K + 1)) := Nat.Coprime.pow _ _ (by norm_num)
  set P := 2 ^ (K + 1) with hP
  set Q := 3 ^ (K + 1) with hQ
  have hP2 : 2 ≤ P := by
    rw [hP]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ3 : 3 ≤ Q := by
    rw [hQ]; calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder co (P - 1) 1
  have r1 : r % P = P - 1 := by
    have : r % P = (P - 1) % P := hr1
    rwa [Nat.mod_eq_of_lt (by omega : P - 1 < P)] at this
  have r2 : r % Q = 1 := by
    have : r % Q = 1 % Q := hr2
    rwa [Nat.mod_eq_of_lt (by omega : 1 < Q)] at this
  have dr := Nat.div_add_mod r P
  have dq := Nat.div_add_mod r Q
  have hPQ : 0 < P * Q := by positivity
  have big := Nat.le_mul_of_pos_right (N + 1) hPQ
  refine ⟨r + (N + 1) * (P * Q), ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · refine ⟨r / P + 1 + (N + 1) * Q, ?_⟩
    rw [r1] at dr
    have : P * (r / P + 1 + (N + 1) * Q) = P * (r / P) + P + (N + 1) * (P * Q) := by ring
    rw [this]
    omega
  · refine ⟨r / Q + (N + 1) * P, ?_⟩
    rw [r2] at dq
    have : Q * (r / Q + (N + 1) * P) = Q * (r / Q) + (N + 1) * (P * Q) := by ring
    rw [this]
    omega

/-- **No uniform clock.** For every clock bound `K` and every `N` there is `m ≥ N`
    such that no `y < m` meets `m`, `2m+1`, `3m+1` or `3m+2` with clocks `≤ K`. -/
theorem no_uniform_clock (K N : ℕ) :
    ∃ m, N ≤ m ∧ 2 ^ (K + 1) ∣ m + 1 ∧ 3 ^ (K + 1) ∣ m - 1 ∧
      ∀ y, y < m → ∀ i j, i ≤ K → j ≤ K →
        shortcutStep^[j] y ≠ shortcutStep^[i] m ∧
        shortcutStep^[j] y ≠ shortcutStep^[i] (2 * m + 1) ∧
        shortcutStep^[j] y ≠ shortcutStep^[i] (3 * m + 1) ∧
        shortcutStep^[j] y ≠ shortcutStep^[i] (3 * m + 2) := by
  obtain ⟨m, hN, hm, h2, h3⟩ := exists_family K N
  exact ⟨m, hN, h2, h3, fun y hy i j hi hj => four_targets h2 h3 hm hi hj hy⟩

#print axioms U_succ
#print axioms target_cast
#print axioms U_int
#print axioms companion
#print axioms meet_ge
#print axioms four_targets
#print axioms exists_family
#print axioms no_uniform_clock

end CollatzConjecture.ShortMeetingBarrier
