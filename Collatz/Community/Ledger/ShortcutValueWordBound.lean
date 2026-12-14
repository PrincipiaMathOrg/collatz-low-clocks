import Collatz.Ledger.AdjacentOddCount

/-!
# Value-vs-word inequalities for shortcut orbits (Rozier–Terracol Thm 4.2 / Eliahou)

Part `lean-5573c74e5c75` (source: @mali note `n-c732f02d23`, after O. Rozier and C. Terracol,
*Paradoxical behavior in Collatz sequences*, arXiv:2502.00948v5, Theorem 4.2, and S. Eliahou's
cycle-length bound).

For any `n, j : ℕ`, let `a = shortcutOddCount j n` be the number of odd terms among
`n, shortcutStep n, ..., shortcutStep^[j - 1] n`. By elementary natural-number induction on `j`:

* `three_pow_mul_le_two_pow_mul_iterate`: `3 ^ a * n ≤ 2 ^ j * shortcutStep^[j] n`
  (and `three_pow_mul_lt_two_pow_mul_iterate` gives strict inequality whenever `0 < a`).
* `two_pow_mul_iterate_mul_pow_le`: if every odd term among those `j` terms is at least `m`, then
  `2 ^ j * shortcutStep^[j] n * m ^ a ≤ (3 * m + 1) ^ a * n`.
* `two_pow_mul_pow_le_of_stay_up`: if `1 ≤ n` and `shortcutStep^[i] n ≥ n` for all `i ≤ j`, then
  `2 ^ j * n ^ a ≤ (3 * n + 1) ^ a`.
* `eliahou_cycle_bounds`: for a periodic shortcut orbit `shortcutStep^[j] n = n` (`1 ≤ n`) whose
  odd terms are at least `m`, both `3 ^ a ≤ 2 ^ j` (strict if `0 < a`) and
  `2 ^ j * m ^ a ≤ (3 * m + 1) ^ a`.
-/

namespace CollatzConjecture.ShortcutValueWordBound

open Function

private lemma two_mul_shortcutStep_even {n : ℕ} (he : Even n) :
    2 * shortcutStep n = n := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp he
  simp only [shortcutStep, ite_eq_left he]
  omega

private lemma two_mul_shortcutStep_odd {n : ℕ} (ho : ¬ Even n) :
    2 * shortcutStep n = 3 * n + 1 := by
  have hmod : n % 2 = 1 := by
    have := Nat.even_iff.not.mp ho
    omega
  simp only [shortcutStep, ite_eq_right ho]
  omega

private lemma shortcutOddCount_succ_even (j n : ℕ) (he : Even n) :
    shortcutOddCount (j + 1) n = shortcutOddCount j (shortcutStep n) := by
  rw [shortcutOddCount]
  simp only [ite_eq_left he]
  omega

private lemma shortcutOddCount_succ_odd (j n : ℕ) (ho : ¬ Even n) :
    shortcutOddCount (j + 1) n = shortcutOddCount j (shortcutStep n) + 1 := by
  rw [shortcutOddCount]
  simp only [ite_eq_right ho]

/-- `shortcutOddCount j n` counts the indices `i < j` where `shortcutStep^[i] n` is odd. -/
theorem shortcutOddCount_eq_card_filter (j n : ℕ) :
    shortcutOddCount j n =
      ((Finset.range j).filter fun i => ¬ Even (shortcutStep^[i] n)).card := by
  classical
  induction j generalizing n with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have hfilter :
        (Finset.range (j + 1)).filter (fun i => ¬ Even (shortcutStep^[i] n)) =
          (if ¬ Even n then {0} else ∅) ∪
            ((Finset.range j).filter fun i => ¬ Even (shortcutStep^[i] (shortcutStep n))).image
              (· + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases x with
      | zero =>
        by_cases he : Even n <;> simp [he]
      | succ k =>
        by_cases he : Even n <;> simp [he, Function.iterate_succ_apply]
    have hdisj :
        Disjoint (if ¬ Even n then ({0} : Finset ℕ) else ∅)
          (((Finset.range j).filter fun i => ¬ Even (shortcutStep^[i] (shortcutStep n))).image
            (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_image] at hy
      rcases hy with ⟨k, _, rfl⟩
      split_ifs at hx <;> simp at hx
    rw [hfilter, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective, ← ih (shortcutStep n)]
    by_cases he : Even n
    · rw [shortcutOddCount_succ_even j n he]
      simp [he]
    · rw [shortcutOddCount_succ_odd j n he]
      simp [he, add_comm]

/-- Modulo-2 form of `shortcutOddCount_eq_card_filter`. -/
theorem shortcutOddCount_eq_card_mod_two (j n : ℕ) :
    shortcutOddCount j n =
      ((Finset.range j).filter fun i => shortcutStep^[i] n % 2 = 1).card := by
  classical
  rw [shortcutOddCount_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Nat.even_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **(i) Lower value-vs-word bound**: `3^a * n ≤ 2^j * shortcutStep^[j] n`. -/
theorem three_pow_mul_le_two_pow_mul_iterate (j n : ℕ) :
    3 ^ shortcutOddCount j n * n ≤ 2 ^ j * shortcutStep^[j] n := by
  induction j generalizing n with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    rw [iterate_succ_apply]
    have hih := ih (shortcutStep n)
    by_cases he : Even n
    · rw [shortcutOddCount_succ_even j n he]
      have hstep := two_mul_shortcutStep_even he
      have hmul : 3 ^ shortcutOddCount j (shortcutStep n) * n =
          2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by
        calc
          3 ^ shortcutOddCount j (shortcutStep n) * n
              = 3 ^ shortcutOddCount j (shortcutStep n) * (2 * shortcutStep n) :=
                congrArg (3 ^ shortcutOddCount j (shortcutStep n) * ·) hstep.symm
          _ = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by ring
      calc
        3 ^ shortcutOddCount j (shortcutStep n) * n
            = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := hmul
        _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) :=
              Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) := by ring
    · rw [shortcutOddCount_succ_odd j n he]
      have hstep := two_mul_shortcutStep_odd he
      calc
        3 ^ (shortcutOddCount j (shortcutStep n) + 1) * n
            = 3 ^ shortcutOddCount j (shortcutStep n) * (3 * n) := by ring
        _ ≤ 3 ^ shortcutOddCount j (shortcutStep n) * (3 * n + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by
              rw [← hstep]; ring
        _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) :=
              Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) := by ring

/-- Strict version of (i): if at least one of the first `j` terms is odd, then
`3^a * n < 2^j * shortcutStep^[j] n`. -/
theorem three_pow_mul_lt_two_pow_mul_iterate (j n : ℕ) (ha : 0 < shortcutOddCount j n) :
    3 ^ shortcutOddCount j n * n < 2 ^ j * shortcutStep^[j] n := by
  induction j generalizing n with
  | zero =>
    simp [shortcutOddCount] at ha
  | succ j ih =>
    rw [iterate_succ_apply]
    by_cases he : Even n
    · rw [shortcutOddCount_succ_even j n he] at ha ⊢
      have hih := ih (shortcutStep n) ha
      have hstep := two_mul_shortcutStep_even he
      have hmul : 3 ^ shortcutOddCount j (shortcutStep n) * n =
          2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by
        calc
          3 ^ shortcutOddCount j (shortcutStep n) * n
              = 3 ^ shortcutOddCount j (shortcutStep n) * (2 * shortcutStep n) :=
                congrArg (3 ^ shortcutOddCount j (shortcutStep n) * ·) hstep.symm
          _ = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by ring
      calc
        3 ^ shortcutOddCount j (shortcutStep n) * n
            = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := hmul
        _ < 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) :=
              Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) := by ring
    · rw [shortcutOddCount_succ_odd j n he]
      have hih := three_pow_mul_le_two_pow_mul_iterate j (shortcutStep n)
      have hstep := two_mul_shortcutStep_odd he
      have hpow : 0 < 3 ^ shortcutOddCount j (shortcutStep n) := by positivity
      calc
        3 ^ (shortcutOddCount j (shortcutStep n) + 1) * n
            = 3 ^ shortcutOddCount j (shortcutStep n) * (3 * n) := by ring
        _ < 3 ^ shortcutOddCount j (shortcutStep n) * (3 * n + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpow
        _ = 2 * (3 ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) := by
              rw [← hstep]; ring
        _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) :=
              Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) := by ring

/-- `shortcutSlope` form of (i). -/
theorem shortcutSlope_mul_le_two_pow_mul_iterate (j n : ℕ) :
    shortcutSlope j n * n ≤ 2 ^ j * shortcutStep^[j] n := by
  rw [shortcutSlope_eq_three_pow]
  exact three_pow_mul_le_two_pow_mul_iterate j n

/-- **(ii) Upper value-vs-word bound (Rozier–Terracol Thm 4.2 / Eliahou)**:
if every odd term among `n, shortcutStep n, ..., shortcutStep^[j - 1] n` is at least `m`, then
`2^j * shortcutStep^[j] n * m^a ≤ (3*m + 1)^a * n`. -/
theorem two_pow_mul_iterate_mul_pow_le {j n m : ℕ}
    (hmin : ∀ i < j, ¬ Even (shortcutStep^[i] n) → m ≤ shortcutStep^[i] n) :
    2 ^ j * shortcutStep^[j] n * m ^ shortcutOddCount j n ≤
      (3 * m + 1) ^ shortcutOddCount j n * n := by
  induction j generalizing n with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    rw [iterate_succ_apply]
    have hmin' : ∀ i < j, ¬ Even (shortcutStep^[i] (shortcutStep n)) →
        m ≤ shortcutStep^[i] (shortcutStep n) := by
      intro i hi hodd
      have h := hmin (i + 1) (Nat.succ_lt_succ hi)
      simpa only [iterate_succ_apply] using h (by simpa only [iterate_succ_apply] using hodd)
    have hih := ih hmin'
    by_cases he : Even n
    · rw [shortcutOddCount_succ_even j n he]
      have hstep := two_mul_shortcutStep_even he
      calc
        2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) *
            m ^ shortcutOddCount j (shortcutStep n)
            = 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n) *
                m ^ shortcutOddCount j (shortcutStep n)) := by ring
        _ ≤ 2 * ((3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) :=
              Nat.mul_le_mul_left 2 hih
        _ = (3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * (2 * shortcutStep n) := by ring
        _ = (3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * n := by rw [hstep]
    · rw [shortcutOddCount_succ_odd j n he]
      have hmn : m ≤ n := by
        simpa only [iterate_zero_apply] using hmin 0 (Nat.zero_lt_succ j) he
      have hstep := two_mul_shortcutStep_odd he
      have hstep_mul : m * (3 * n + 1) ≤ (3 * m + 1) * n := by
        calc
          m * (3 * n + 1) = 3 * m * n + m := by ring
          _ ≤ 3 * m * n + n := Nat.add_le_add_left hmn _
          _ = (3 * m + 1) * n := by ring
      calc
        2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) *
            m ^ (shortcutOddCount j (shortcutStep n) + 1)
            = (2 * m) * (2 ^ j * shortcutStep^[j] (shortcutStep n) *
                m ^ shortcutOddCount j (shortcutStep n)) := by ring
        _ ≤ (2 * m) * ((3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * shortcutStep n) :=
              Nat.mul_le_mul_left (2 * m) hih
        _ = (3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * (m * (2 * shortcutStep n)) := by
              ring
        _ = (3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * (m * (3 * n + 1)) := by
              rw [hstep]
        _ ≤ (3 * m + 1) ^ shortcutOddCount j (shortcutStep n) * ((3 * m + 1) * n) :=
              Nat.mul_le_mul_left _ hstep_mul
        _ = (3 * m + 1) ^ (shortcutOddCount j (shortcutStep n) + 1) * n := by ring

/-- Modulo-2 hypothesis wrapper for `two_pow_mul_iterate_mul_pow_le`. -/
theorem two_pow_mul_iterate_mul_pow_le_of_mod_two {j n m : ℕ}
    (hmin : ∀ i < j, shortcutStep^[i] n % 2 = 1 → m ≤ shortcutStep^[i] n) :
    2 ^ j * shortcutStep^[j] n * m ^ shortcutOddCount j n ≤
      (3 * m + 1) ^ shortcutOddCount j n * n :=
  two_pow_mul_iterate_mul_pow_le fun i hi hodd =>
    hmin i hi (by have := Nat.even_iff.not.mp hodd; omega)

/-- **Stay-up corollary**: if `1 ≤ n` and `shortcutStep^[i] n ≥ n` for all `i ≤ j`, then
`2^j * n^a ≤ (3*n + 1)^a`. -/
theorem two_pow_mul_pow_le_of_stay_up {j n : ℕ} (hn : 1 ≤ n)
    (hstay : ∀ i ≤ j, n ≤ shortcutStep^[i] n) :
    2 ^ j * n ^ shortcutOddCount j n ≤ (3 * n + 1) ^ shortcutOddCount j n := by
  have hup := two_pow_mul_iterate_mul_pow_le (j := j) (n := n) (m := n)
    (fun i hi _ => hstay i hi.le)
  have hj : n ≤ shortcutStep^[j] n := hstay j (le_refl j)
  have hmul : (2 ^ j * n ^ shortcutOddCount j n) * n ≤
      (3 * n + 1) ^ shortcutOddCount j n * n := by
    calc
      (2 ^ j * n ^ shortcutOddCount j n) * n
          = 2 ^ j * n * n ^ shortcutOddCount j n := by ring
      _ ≤ 2 ^ j * shortcutStep^[j] n * n ^ shortcutOddCount j n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
      _ ≤ (3 * n + 1) ^ shortcutOddCount j n * n := hup
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Difference form of the stay-up bound (for contracting words `3^a < 2^j`, bounding
`(2^j - 3^a) * n^a` by `(3*n + 1)^a - (3*n)^a`). -/
theorem stay_up_gap_le {j n : ℕ} (hn : 1 ≤ n)
    (hstay : ∀ i ≤ j, n ≤ shortcutStep^[i] n) :
    (2 ^ j - 3 ^ shortcutOddCount j n) * n ^ shortcutOddCount j n ≤
      (3 * n + 1) ^ shortcutOddCount j n - (3 * n) ^ shortcutOddCount j n := by
  have h := two_pow_mul_pow_le_of_stay_up hn hstay
  rw [Nat.sub_mul, ← mul_pow]
  exact Nat.sub_le_sub_right h _

/-- **Eliahou's cycle bounds**: for a periodic shortcut orbit `shortcutStep^[j] n = n` (`1 ≤ n`)
whose odd terms are at least `m`, `3^a ≤ 2^j` and `2^j * m^a ≤ (3*m + 1)^a`. -/
theorem eliahou_cycle_bounds {j n m : ℕ} (hn : 1 ≤ n)
    (hper : shortcutStep^[j] n = n)
    (hmin : ∀ i < j, ¬ Even (shortcutStep^[i] n) → m ≤ shortcutStep^[i] n) :
    3 ^ shortcutOddCount j n ≤ 2 ^ j ∧
      2 ^ j * m ^ shortcutOddCount j n ≤ (3 * m + 1) ^ shortcutOddCount j n := by
  constructor
  · have hlo := three_pow_mul_le_two_pow_mul_iterate j n
    rw [hper] at hlo
    exact Nat.le_of_mul_le_mul_right hlo (by omega)
  · have hup := two_pow_mul_iterate_mul_pow_le hmin
    rw [hper] at hup
    have hmul : (2 ^ j * m ^ shortcutOddCount j n) * n ≤
        (3 * m + 1) ^ shortcutOddCount j n * n := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hup
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Strict lower cycle bound: if a periodic shortcut orbit has at least one odd term,
then `3^a < 2^j`. -/
theorem eliahou_cycle_three_pow_lt {j n : ℕ}
    (hper : shortcutStep^[j] n = n) (ha : 0 < shortcutOddCount j n) :
    3 ^ shortcutOddCount j n < 2 ^ j := by
  have hlo := three_pow_mul_lt_two_pow_mul_iterate j n ha
  rw [hper] at hlo
  exact Nat.lt_of_mul_lt_mul_right hlo

end CollatzConjecture.ShortcutValueWordBound
