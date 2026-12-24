import Mathlib
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.CycleDescentCount
import Collatz.Community.Ledger.ReachesOneSmall
import Collatz.Community.Ledger.PowTwoThreeDense

/-! # Paradoxical sequences (Rozier–Terracol)

O. Rozier and C. Terracol, *Paradoxical behavior in Collatz sequences* (arXiv 2502.00948), call
`n, T n, …, T^j n` *paradoxical* when `n > 2`, `j ≥ 1`, the multiplicative part contracts
(`3^q < 2^j`, with `q` odd terms among the first `j`) and still `T^j n ≥ n`.

* `infinite_paradoxical` (their Theorem 3.2): if `n ≥ 2` never falls below itself, infinitely
  many paradoxical sequences start at numbers `2^k n`.
* `collatz_of_finite_paradoxical` (their Corollary 3.3): finitely many paradoxical sequences
  imply the conjecture.
* `collatz_of_paradoxical_le` (last clause of their Theorem 1.3): if every paradoxical sequence
  starts at some `n ≤ 4614`, the conjecture holds.

Proof of the first. The affine form of `T^j` has a gap: `3^q (3 n + 1) ≤ 3 · 2^j · T^j n` once
`q ≥ 1` (`gap`). A start that never descends has every odd count `q` at some time `j`
(`oddCount_surj`). `PowTwoThreeDense.exists_two_pow_just_above` gives `q` as large as wanted and
`a` with `3^q < 2^a ≤ (1 + 1/(3 n)) 3^q`, so `2^a n ≤ 2^j T^j n`. For `a ≥ j` the sequence from
`2^(a-j) n` of length `a` is paradoxical; for `a < j` the sequence from `n` of length `j` is.
-/

namespace CollatzConjecture.ParadoxicalSequences

open CollatzConjecture

/-- Rozier–Terracol, Definition 1.1: the sequence `n, T n, …, T^j n` is paradoxical. -/
def Paradoxical (n j : ℕ) : Prop :=
  2 < n ∧ 0 < j ∧ 3 ^ shortcutOddCount j n < 2 ^ j ∧ n ≤ shortcutStep^[j] n

/-- The affine form of `T^k` with its gap: after one odd step,
`3^q (3 n + 1) ≤ 3 · 2^k · T^k n`. -/
theorem gap : ∀ k n : ℕ, 1 ≤ shortcutOddCount k n →
    3 ^ shortcutOddCount k n * (3 * n + 1) ≤ 3 * (2 ^ k * shortcutStep^[k] n) := by
  intro k
  induction k with
  | zero =>
    intro n h
    have h0 : shortcutOddCount 0 n = 0 := rfl
    omega
  | succ k ih =>
    intro n h
    have hoc := shortcutOddCount_succ_mod k n
    have hb := shortcutSlope_mul_le_shortcutIterate k (shortcutStep n)
    rw [shortcutSlope_eq_three_pow] at hb
    rw [Function.iterate_succ_apply, hoc]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_zero hn
      rw [hn, Nat.add_zero] at hoc ⊢
      have hi := ih (shortcutStep n) (by omega)
      calc 3 ^ shortcutOddCount k (shortcutStep n) * (3 * n + 1)
          ≤ 3 ^ shortcutOddCount k (shortcutStep n) * (2 * (3 * shortcutStep n + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (3 ^ shortcutOddCount k (shortcutStep n) * (3 * shortcutStep n + 1)) := by ring
        _ ≤ 2 * (3 * (2 ^ k * shortcutStep^[k] (shortcutStep n))) := Nat.mul_le_mul_left _ hi
        _ = 3 * (2 ^ (k + 1) * shortcutStep^[k] (shortcutStep n)) := by ring
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_one hn
      rw [hn]
      calc 3 ^ (shortcutOddCount k (shortcutStep n) + 1) * (3 * n + 1)
          = 3 * (2 * (3 ^ shortcutOddCount k (shortcutStep n) * shortcutStep n)) := by
            rw [← h2]; ring
        _ ≤ 3 * (2 * (2 ^ k * shortcutStep^[k] (shortcutStep n))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
        _ = 3 * (2 ^ (k + 1) * shortcutStep^[k] (shortcutStep n)) := by ring

/-- A positive orbit has odd terms arbitrarily late. -/
theorem exists_odd_step {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ i, j ≤ i ∧ shortcutStep^[i] n % 2 = 1 := by
  by_contra hno
  have hall : ∀ i, shortcutStep^[i] (shortcutStep^[j] n) % 2 = 0 := by
    intro i
    by_contra hne
    refine hno ⟨i + j, Nat.le_add_left j i, ?_⟩
    rw [Function.iterate_add_apply]
    omega
  have hy := shortcutIterate_pos hn j
  have hrun := CycleDescents.even_run (shortcutStep^[j] n) (shortcutStep^[j] n)
    (fun i _ => hall i)
  have hpos := shortcutIterate_pos hy (shortcutStep^[j] n)
  have hlt : ∀ y : ℕ, y < 2 ^ y := by
    intro y
    induction y with
    | zero => norm_num
    | succ y ih => rw [pow_succ]; omega
  have h1 := hlt (shortcutStep^[j] n)
  have h2 : 2 ^ shortcutStep^[j] n * 1 ≤
      2 ^ shortcutStep^[j] n * shortcutStep^[shortcutStep^[j] n] (shortcutStep^[j] n) :=
    Nat.mul_le_mul_left _ hpos
  omega

/-- The odd count of a positive start is unbounded. -/
theorem oddCount_unbounded {n : ℕ} (hn : 0 < n) : ∀ q, ∃ j, q ≤ shortcutOddCount j n := by
  intro q
  induction q with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, hi, hodd⟩ := exists_odd_step hn j
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 := shortcutOddCount_succ_last (j + t) n
    have h2 := shortcutOddCount_iterate_add j t n
    exact ⟨j + t + 1, by omega⟩

/-- The odd count of a positive start takes every value. -/
theorem oddCount_surj {n : ℕ} (hn : 0 < n) (q : ℕ) : ∃ j, shortcutOddCount j n = q := by
  have step : ∀ j, q ≤ shortcutOddCount j n → ∃ j', shortcutOddCount j' n = q := by
    intro j
    induction j with
    | zero =>
      intro h
      have h0 : shortcutOddCount 0 n = 0 := rfl
      exact ⟨0, by omega⟩
    | succ j ih =>
      intro h
      by_cases hq : q ≤ shortcutOddCount j n
      · exact ih hq
      · have h1 := shortcutOddCount_succ_last j n
        exact ⟨j + 1, by omega⟩
  obtain ⟨j, hj⟩ := oddCount_unbounded hn q
  exact step j hj

/-- Prefixing `k` halvings: the sequence from `2^k n` of length `k + j`. -/
theorem paradoxical_two_pow_mul {n j k : ℕ} (hn : 2 < n) (hj : 0 < j)
    (h3 : 3 ^ shortcutOddCount j n < 2 ^ (k + j))
    (hle : 2 ^ k * n ≤ shortcutStep^[j] n) : Paradoxical (2 ^ k * n) (k + j) := by
  have hoc : shortcutOddCount (k + j) (2 ^ k * n) = shortcutOddCount j n := by
    rw [shortcutOddCount_iterate_add, shortcutOddCount_two_pow_mul, shortcutIterate_two_pow_mul,
      Nat.zero_add]
  have hit : shortcutStep^[k + j] (2 ^ k * n) = shortcutStep^[j] n := by
    rw [Nat.add_comm, Function.iterate_add_apply, shortcutIterate_two_pow_mul]
  have hp : 0 < 2 ^ k := by positivity
  have h1 : 1 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hp
  unfold Paradoxical
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hoc]
    exact h3
  · rw [hit]
    exact hle

/-- A start `n ≥ 2` that never falls below itself has paradoxical sequences of every length
bound, starting at numbers `2^k n`. -/
theorem exists_paradoxical_ge {n : ℕ} (hn : 2 ≤ n)
    (hinf : ∀ j, 1 ≤ j → n ≤ shortcutStep^[j] n) (B : ℕ) :
    ∃ k j, B ≤ k + j ∧ Paradoxical (2 ^ k * n) (k + j) := by
  have hn2 : 2 < n := by
    rcases Nat.eq_or_lt_of_le hn with h | h
    · exfalso
      have h1 := hinf 1 le_rfl
      rw [← h, Function.iterate_one, shortcutStep_two] at h1
      omega
    · exact h
  obtain ⟨q, a, hq, h3, hN⟩ :=
    PowTwoThreeDense.exists_two_pow_just_above (3 * n) (B + 1) (by omega)
  obtain ⟨j, hj⟩ := oddCount_surj (by omega : 0 < n) q
  have hle := shortcutOddCount_le j n
  have hg := gap j n (by omega)
  rw [hj] at hg
  have hmain : n * 2 ^ a ≤ 2 ^ j * shortcutStep^[j] n := by
    have h1 : 3 * (n * 2 ^ a) ≤ 3 * (2 ^ j * shortcutStep^[j] n) := by
      calc 3 * (n * 2 ^ a) = 3 * n * 2 ^ a := by ring
        _ ≤ (3 * n + 1) * 3 ^ q := hN
        _ = 3 ^ q * (3 * n + 1) := by ring
        _ ≤ 3 * (2 ^ j * shortcutStep^[j] n) := hg
    exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
  rcases Nat.lt_or_ge a j with haj | haj
  · refine ⟨0, j, by omega, paradoxical_two_pow_mul hn2 (by omega) ?_ ?_⟩
    · rw [hj]
      exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [pow_zero, Nat.one_mul]
      exact hinf j (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + j := ⟨a - j, by omega⟩
    have hk : 2 ^ k * n ≤ shortcutStep^[j] n := by
      have h1 : 2 ^ j * (2 ^ k * n) ≤ 2 ^ j * shortcutStep^[j] n := by
        calc 2 ^ j * (2 ^ k * n) = n * 2 ^ (k + j) := by ring
          _ ≤ 2 ^ j * shortcutStep^[j] n := hmain
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    refine ⟨k, j, by omega, paradoxical_two_pow_mul hn2 (by omega) ?_ hk⟩
    rw [hj]
    exact h3

/-- **Rozier–Terracol, Theorem 3.2.** If `n ≥ 2` has infinite stopping time, infinitely many
paradoxical sequences start at integers `2^k n`. -/
theorem infinite_paradoxical {n : ℕ} (hn : 2 ≤ n)
    (hinf : ∀ j, 1 ≤ j → n ≤ shortcutStep^[j] n) :
    Set.Infinite {p : ℕ × ℕ | (∃ k, p.1 = 2 ^ k * n) ∧ Paradoxical p.1 p.2} := by
  apply Set.Infinite.of_image Prod.snd
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k, j, hkj, hp⟩ := exists_paradoxical_ge hn hinf (B + 1)
  have hmem : (2 ^ k * n, k + j) ∈
      {p : ℕ × ℕ | (∃ k, p.1 = 2 ^ k * n) ∧ Paradoxical p.1 p.2} := ⟨⟨k, rfl⟩, hp⟩
  have h5 : k + j ≤ B := hB (Set.mem_image_of_mem Prod.snd hmem)
  omega

/-- A start `x ≥ 2` with no descent never falls below itself. -/
theorem le_iterate_of_no_descent {x : ℕ} (hno : ¬ ∃ j, shortcutStep^[j] x < x) :
    ∀ j, 1 ≤ j → x ≤ shortcutStep^[j] x := by
  intro j _
  by_contra h
  exact hno ⟨j, by omega⟩

/-- **Rozier–Terracol, Corollary 3.3.** If there are only finitely many paradoxical sequences,
every positive integer reaches `1`. -/
theorem collatz_of_finite_paradoxical
    (hfin : Set.Finite {p : ℕ × ℕ | Paradoxical p.1 p.2}) : ∀ n, 0 < n → ReachesOne n := by
  intro n hn
  refine (reachesOne_iff_shortcut n).2
    (ReachesOneSmall.reaches_of_descent (B := n) ?_ n hn le_rfl)
  intro x hx _
  by_contra hno
  exact infinite_paradoxical hx (le_iterate_of_no_descent hno)
    (hfin.subset fun p hp => hp.2)

/-- **Rozier–Terracol, Theorem 1.3, last clause.** If every paradoxical sequence starts at some
`n ≤ 4614`, every positive integer reaches `1`. -/
theorem collatz_of_paradoxical_le (h : ∀ n j, Paradoxical n j → n ≤ 4614) :
    ∀ n, 0 < n → ReachesOne n := by
  intro n hn
  refine (reachesOne_iff_shortcut n).2
    (ReachesOneSmall.reaches_of_descent (B := n) ?_ n hn le_rfl)
  intro x hx _
  by_contra hno
  have hbig : 6724 < x := by
    by_contra hsmall
    exact hno (CycleShortPeriodThreeHundred.descent_small x hx (by omega))
  obtain ⟨k, j, _, hp⟩ := exists_paradoxical_ge hx (le_iterate_of_no_descent hno) 0
  have h1 := h _ _ hp
  have hp2 : 0 < 2 ^ k := by positivity
  have h2 : 1 * x ≤ 2 ^ k * x := Nat.mul_le_mul_right x hp2
  omega

end CollatzConjecture.ParadoxicalSequences
