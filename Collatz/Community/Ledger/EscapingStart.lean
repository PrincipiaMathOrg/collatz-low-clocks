import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.CycleProductBound
import Collatz.Community.Ledger.ShortcutCycleBridge
import Collatz.Community.Ledger.DescentTwoPow33
import Collatz.Community.Ledger.StoppingTimeDensity
import Collatz.Community.Ledger.CoefficientStoppingTime
import Collatz.Community.Ledger.LeastFailureSieve
import Collatz.Community.Ledger.PeriodicPointCount
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.DensityOneForms
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.CycleBoundsTwoPow33

/-! # Escaping starts: what a divergent orbit would force

`T = shortcutStep`, `e_k = shortcutOddCount k n` the number of odd steps among the first `k`.
A positive `n` is an *escaping start* if `n < T^k n` for every `k > 0`.

If the open step `NoDivergentOrbit` fails, an escaping start exists (`exists_escaping`, the
contrapositive of `ShortcutCycleBridge.noDivergentOrbit_of_weak_stopping`). An escaping start
`n` satisfies, for every `k > 0`:

* `Escaping.not_reachesOne`, `Escaping.gt_two_pow_33`: it does not reach `1`, so `n > 2^33`
  (`DescentTwoPow33.reachesOne_le`);
* `Escaping.mod_four`: `n ≡ 3 (mod 4)`;
* `Escaping.slope_gt`, `Escaping.slope_gt_of_le_twenty`: `2^k < 3^(e_k)` whenever `3^k ≤ n`, in
  particular for all `k ≤ 20` (`StoppingTimeDensity.le_iterate_iff`); this contains the
  residue sieve modulo `2^20`;
* `Escaping.pow_lt`: `2^k n^(e_k) < (3 n + 1)^(e_k)`, from the product bound `orbit_pow_le`
  for orbits above a floor;
* `Escaping.pow_lt_verified`: `2^k (2^33)^(e_k) < (3 · 2^33 + 1)^(e_k)`;
* `Escaping.lt_two_mul_oddCount`: `k < 2 e_k`, more than half of the first `k` steps are odd;
* `Escaping.slope_gt_of_lt`: `2^k < 3^(e_k)` for every `0 < k < 301994` (no contracting parity
  prefix shorter than the Farey horizon of `CycleBoundsTwoPow33.stopping_of_cross`).

In the other direction `Escaping.of_slope`: a positive start with `2^k < 3^(e_k)` for every
`k > 0` is escaping. Under the coefficient stopping time conjecture of `CoefficientStoppingTime`
this is an equivalence (`escaping_iff_of_conjecture`).

Consequently (`noDivergentOrbit_of_weak_stopping_mod_four`) `NoDivergentOrbit` follows if every
`n > 2^33` with `n ≡ 3 (mod 4)` has some later iterate `≤ n`. That hypothesis is open, and no
escaping start is excluded here: these are necessary conditions only. An escaping start need
not have an unbounded orbit (it could fall into a cycle above it), so the converse of
`exists_escaping` is not claimed.

The least escaping start (`exists_least_escaping`) also avoids the classes `2 (mod 3)` and
`4 (mod 9)`: there the predecessor `(2 n - 1) / 3`, respectively `(8 n - 5) / 9`, is a smaller
escaping start (`Escaping.of_iterate`); likewise it avoids `10 (mod 81)` and lies in one of
the classes `3, 7, 15, 19, 27 (mod 36)` (`exists_least_escaping_mod`). More generally
(`Escaping.exists_le_of_iterate`,
`Escaping.iterate_ne_of_least`) the least escaping start is not on the orbit of any smaller
positive integer: all its predecessors under `T` are larger.

`leastFailure_iff_least_escaping`: if there is no nontrivial cycle, the least positive integer
that does not reach `1` (a `LeastFailureSieve.LeastFailure` of `ReachesOne`) is exactly the least
escaping start.

`not_escaping_density_one`: the escaping starts have natural density zero, by the theorem of
Terras and Everett (`DensityOneForms.terras_density_one`).

Reformulations (`weak_stopping_iff_no_escaping`, `noDivergentOrbit_iff_no_escaping`,
`collatz_iff_no_cycle_no_escaping`): given the cycle step `NoNontrivialCycle`, the divergence
step `NoDivergentOrbit` says exactly that no start is escaping, and the 3x + 1 conjecture is
equivalent to "no nontrivial cycle and no escaping start". Both parts remain open.

Related files: `NonConvergentTailMinima` and `CounterexamplePrefix` (tail minima of an orbit that
does not reach `1`, and their non-contracting parity prefixes up to a Farey horizon),
`DivergentOddDensity` (odd-step density of a divergent orbit), `LeastFailureSieve` (the same
residue conditions for a least failure of a `T`-invariant property), `PersistentSlope` (a
coefficient above `1` at all times forces an unbounded orbit). -/

namespace CollatzConjecture.EscapingStart

open CollatzConjecture

/-- **Product bound along an orbit.** If the first `j` points of the orbit of `n` are `≥ m`,
then `2^j · T^j n · m^e ≤ (3 m + 1)^e · n`, with `e` the number of odd steps. -/
theorem orbit_pow_le {n m : ℕ} : ∀ j : ℕ, (∀ i < j, m ≤ shortcutStep^[i] n) →
    2 ^ j * shortcutStep^[j] n * m ^ shortcutOddCount j n ≤
      (3 * m + 1) ^ shortcutOddCount j n * n := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [shortcutOddCount]
  | succ j ih =>
    intro hm
    have h1 := ih fun i hi => hm i (Nat.lt_succ_of_lt hi)
    have h2 := CycleProductBound.step_le (shortcutStep^[j] n) m (hm j (Nat.lt_succ_self j))
    rw [← Function.iterate_succ_apply' shortcutStep j n] at h2
    rw [shortcutOddCount_succ_last]
    calc 2 ^ (j + 1) * shortcutStep^[j + 1] n *
          m ^ (shortcutOddCount j n + shortcutStep^[j] n % 2)
        = (2 ^ j * m ^ shortcutOddCount j n) *
          (2 * shortcutStep^[j + 1] n * m ^ (shortcutStep^[j] n % 2)) := by ring
      _ ≤ (2 ^ j * m ^ shortcutOddCount j n) *
          ((3 * m + 1) ^ (shortcutStep^[j] n % 2) * shortcutStep^[j] n) :=
        Nat.mul_le_mul_left _ h2
      _ = (3 * m + 1) ^ (shortcutStep^[j] n % 2) *
          (2 ^ j * shortcutStep^[j] n * m ^ shortcutOddCount j n) := by ring
      _ ≤ (3 * m + 1) ^ (shortcutStep^[j] n % 2) *
          ((3 * m + 1) ^ shortcutOddCount j n * n) := Nat.mul_le_mul_left _ h1
      _ = (3 * m + 1) ^ (shortcutOddCount j n + shortcutStep^[j] n % 2) * n := by ring

/-- An escaping start: a positive `n` below all of its later shortcut iterates. -/
def Escaping (n : ℕ) : Prop := 0 < n ∧ ∀ k, 0 < k → n < shortcutStep^[k] n

theorem Escaping.pos {n : ℕ} (h : Escaping n) : 0 < n := by
  obtain ⟨hn0, -⟩ := h
  exact hn0

theorem Escaping.lt_iterate {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k) :
    n < shortcutStep^[k] n := by
  obtain ⟨-, hesc⟩ := h
  exact hesc k hk

/-- If some orbit diverges, there is an escaping start. -/
theorem exists_escaping (h : ¬NoDivergentOrbit) : ∃ n, Escaping n := by
  by_contra hcon
  apply h
  apply ShortcutCycleBridge.noDivergentOrbit_of_weak_stopping
  intro n hn
  by_contra hk
  apply hcon
  refine ⟨n, hn, fun k hk0 => ?_⟩
  by_contra hle
  exact hk ⟨k, hk0, by omega⟩

theorem Escaping.not_reachesOne {n : ℕ} (h : Escaping n) : ¬ReachesOne n := by
  obtain ⟨hn0, hesc⟩ := h
  intro hr
  obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut n).1 hr
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0] at hk
    have h1 : n = 1 := hk
    have h2 : n < shortcutStep (shortcutStep n) := hesc 2 (by norm_num)
    rw [h1, shortcutStep_one, shortcutStep_two] at h2
    omega
  · have h2 := hesc k hk0
    omega

/-- An escaping start is larger than `2^33`. -/
theorem Escaping.gt_two_pow_33 {n : ℕ} (h : Escaping n) : 2 ^ 33 < n := by
  by_contra hle
  exact h.not_reachesOne (DescentTwoPow33.reachesOne_le n h.pos (by omega))

/-- An escaping start is `≡ 3 (mod 4)`. -/
theorem Escaping.mod_four {n : ℕ} (h : Escaping n) : n % 4 = 3 := by
  obtain ⟨hn0, hesc⟩ := h
  by_contra h4
  rcases (by omega : n % 2 = 0 ∨ n % 4 = 1) with h2 | h1
  · have e := two_mul_shortcutStep_of_mod_two_eq_zero h2
    have h' : n < shortcutStep n := hesc 1 (by norm_num)
    omega
  · have hodd : n % 2 = 1 := by omega
    have e1 := two_mul_shortcutStep_of_mod_two_eq_one hodd
    have heven : shortcutStep n % 2 = 0 := by omega
    have e2 := two_mul_shortcutStep_of_mod_two_eq_zero heven
    have h' : n < shortcutStep (shortcutStep n) := hesc 2 (by norm_num)
    omega

/-- For `3^k ≤ n` the coefficient `3^e / 2^k` of the first `k` steps of an escaping start
exceeds `1`. -/
theorem Escaping.slope_gt {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 1 ≤ k) (hn : 3 ^ k ≤ n) :
    2 ^ k < 3 ^ shortcutOddCount k n :=
  (StoppingTimeDensity.le_iterate_iff hk hn).1 (h.lt_iterate hk).le

/-- For `k ≤ 20` no size condition is needed, because an escaping start exceeds `2^33`. -/
theorem Escaping.slope_gt_of_le_twenty {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 1 ≤ k)
    (hk20 : k ≤ 20) : 2 ^ k < 3 ^ shortcutOddCount k n := by
  have h1 : 3 ^ k ≤ 3 ^ 20 := Nat.pow_le_pow_right (by norm_num) hk20
  have h2 : (3 : ℕ) ^ 20 ≤ 2 ^ 33 := by norm_num
  have h3 := h.gt_two_pow_33
  exact h.slope_gt hk (by omega)

/-- An escaping start has no contracting parity prefix of length below `301994`. -/
theorem Escaping.slope_gt_of_lt {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k)
    (hk' : k < 301994) : 2 ^ k < 3 ^ shortcutOddCount k n := by
  have h33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have hgt := h.gt_two_pow_33
  have hn2 : 2 ≤ n := by omega
  rcases lt_or_ge (2 ^ k) (3 ^ shortcutOddCount k n) with hlt | hge
  · exact hlt
  · exfalso
    have hlt' : 3 ^ shortcutOddCount k n < 2 ^ k :=
      lt_of_le_of_ne hge (PeriodicPointCount.three_pow_ne_two_pow hk _)
    have hcross : shortcutSlope k n < 2 ^ k := by
      rw [shortcutSlope_eq_three_pow]
      exact hlt'
    obtain ⟨i, hi⟩ := CycleBoundsTwoPow33.stopping_of_cross hn2 hk' hcross
    rcases Nat.eq_zero_or_pos i with h0 | hi0
    · rw [h0] at hi
      exact lt_irrefl n hi
    · exact lt_asymm hi (h.lt_iterate hi0)

/-- Every prefix of the orbit of an escaping start satisfies `2^k n^e < (3 n + 1)^e`. -/
theorem Escaping.pow_lt {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k) :
    2 ^ k * n ^ shortcutOddCount k n < (3 * n + 1) ^ shortcutOddCount k n := by
  obtain ⟨hn0, hesc⟩ := h
  have hfloor : ∀ i < k, n ≤ shortcutStep^[i] n := by
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact le_rfl
    · exact (hesc i hi).le
  have h1 := orbit_pow_le k hfloor
  have h2 := hesc k hk
  have hpos : 0 < 2 ^ k * n ^ shortcutOddCount k n :=
    Nat.mul_pos (pow_pos (by norm_num) k) (pow_pos hn0 _)
  have h3 : 2 ^ k * n ^ shortcutOddCount k n * n <
      (3 * n + 1) ^ shortcutOddCount k n * n :=
    calc 2 ^ k * n ^ shortcutOddCount k n * n
        < 2 ^ k * n ^ shortcutOddCount k n * shortcutStep^[k] n :=
          mul_lt_mul_of_pos_left h2 hpos
      _ = 2 ^ k * shortcutStep^[k] n * n ^ shortcutOddCount k n := by ring
      _ ≤ (3 * n + 1) ^ shortcutOddCount k n * n := h1
  first
    | exact lt_of_mul_lt_mul_right h3 (Nat.zero_le n)
    | exact Nat.lt_of_mul_lt_mul_right h3
    | nlinarith [h3]

/-- The same with the verified floor `2^33` in place of `n`. -/
theorem Escaping.pow_lt_verified {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k) :
    2 ^ k * (2 ^ 33) ^ shortcutOddCount k n < (3 * 2 ^ 33 + 1) ^ shortcutOddCount k n := by
  have h33 := h.gt_two_pow_33
  have h1 := h.pow_lt hk
  have hn0 : 0 < n := h.pos
  have h2 : (3 * n + 1) * 2 ^ 33 ≤ (3 * 2 ^ 33 + 1) * n := by omega
  have h3 := Nat.pow_le_pow_left h2 (shortcutOddCount k n)
  rw [mul_pow, mul_pow] at h3
  have hpos : 0 < n ^ shortcutOddCount k n := pow_pos hn0 _
  have h4 : 2 ^ k * (2 ^ 33) ^ shortcutOddCount k n * n ^ shortcutOddCount k n <
      (3 * 2 ^ 33 + 1) ^ shortcutOddCount k n * n ^ shortcutOddCount k n :=
    calc 2 ^ k * (2 ^ 33) ^ shortcutOddCount k n * n ^ shortcutOddCount k n
        = 2 ^ k * n ^ shortcutOddCount k n * (2 ^ 33) ^ shortcutOddCount k n := by ring
      _ < (3 * n + 1) ^ shortcutOddCount k n * (2 ^ 33) ^ shortcutOddCount k n :=
          mul_lt_mul_of_pos_right h1 (pow_pos (by norm_num) _)
      _ ≤ (3 * 2 ^ 33 + 1) ^ shortcutOddCount k n * n ^ shortcutOddCount k n := h3
  first
    | exact lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
    | exact Nat.lt_of_mul_lt_mul_right h4
    | nlinarith [h4]

/-- More than half of the first `k` steps of an escaping start are odd. -/
theorem Escaping.lt_two_mul_oddCount {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k) :
    k < 2 * shortcutOddCount k n := by
  have h1 := h.pow_lt hk
  have hn0 : 0 < n := h.pos
  have h2 : 3 * n + 1 ≤ 4 * n := by omega
  have h3 := Nat.pow_le_pow_left h2 (shortcutOddCount k n)
  rw [mul_pow] at h3
  have hpos : 0 < n ^ shortcutOddCount k n := pow_pos hn0 _
  have h4 : 2 ^ k * n ^ shortcutOddCount k n < 4 ^ shortcutOddCount k n * n ^ shortcutOddCount k n :=
    lt_of_lt_of_le h1 h3
  have h5 : 2 ^ k < 4 ^ shortcutOddCount k n := by
    first
      | exact lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
      | exact Nat.lt_of_mul_lt_mul_right h4
      | nlinarith [h4]
  have h6 : (4 : ℕ) ^ shortcutOddCount k n = 2 ^ (2 * shortcutOddCount k n) := by
    rw [pow_mul] <;> norm_num
  rw [h6] at h5
  by_contra hcon
  have h7 : 2 ^ (2 * shortcutOddCount k n) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A positive start whose coefficient `3^e / 2^k` exceeds `1` at every time `k > 0` is
escaping. -/
theorem Escaping.of_slope {n : ℕ} (hn : 0 < n)
    (h : ∀ k, 0 < k → 2 ^ k < 3 ^ shortcutOddCount k n) : Escaping n :=
  ⟨hn, fun k hk => LeastFailureSieve.lt_iterate_of_slope hn (h k hk)⟩

/-- Under the coefficient stopping time conjecture, the coefficient of an escaping start exceeds
`1` at every time `k > 0`. -/
theorem Escaping.slope_gt_of_conjecture (H : CoefficientStopping.CoefficientStoppingConjecture)
    {n : ℕ} (h : Escaping n) {k : ℕ} (hk : 0 < k) : 2 ^ k < 3 ^ shortcutOddCount k n := by
  by_contra hcon
  have hne := PeriodicPointCount.three_pow_ne_two_pow hk (shortcutOddCount k n)
  have h33 := h.gt_two_pow_33
  obtain ⟨j, -, hlt⟩ := H n k (by omega) (by omega)
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · rw [hj0] at hlt
    exact absurd hlt (lt_irrefl n)
  · have h1 := h.lt_iterate hj0
    omega

/-- Under the coefficient stopping time conjecture, the escaping starts are the positive starts
all of whose coefficients exceed `1`. -/
theorem escaping_iff_of_conjecture (H : CoefficientStopping.CoefficientStoppingConjecture)
    (n : ℕ) : Escaping n ↔ 0 < n ∧ ∀ k, 0 < k → 2 ^ k < 3 ^ shortcutOddCount k n :=
  ⟨fun h => ⟨h.pos, fun _ hk => Escaping.slope_gt_of_conjecture H h hk⟩,
    fun h => Escaping.of_slope h.1 h.2⟩

/-- **A divergent orbit forces an escaping start with these properties.** -/
theorem exists_escaping_of_divergent (h : ¬NoDivergentOrbit) :
    ∃ n, 2 ^ 33 < n ∧ n % 4 = 3 ∧ ∀ k, 0 < k →
      n < shortcutStep^[k] n ∧ k < 2 * shortcutOddCount k n ∧
        2 ^ k * (2 ^ 33) ^ shortcutOddCount k n < (3 * 2 ^ 33 + 1) ^ shortcutOddCount k n := by
  obtain ⟨n, hn⟩ := exists_escaping h
  exact ⟨n, hn.gt_two_pow_33, hn.mod_four, fun k hk =>
    ⟨hn.lt_iterate hk, hn.lt_two_mul_oddCount hk, hn.pow_lt_verified hk⟩⟩

/-- `NoDivergentOrbit` follows from weak stopping on the starts `n > 2^33`, `n ≡ 3 (mod 4)`. -/
theorem noDivergentOrbit_of_weak_stopping_mod_four
    (H : ∀ n : ℕ, 2 ^ 33 < n → n % 4 = 3 → ∃ k, 0 < k ∧ shortcutStep^[k] n ≤ n) :
    NoDivergentOrbit := by
  by_contra hcon
  obtain ⟨n, hn⟩ := exists_escaping hcon
  obtain ⟨k, hk, hle⟩ := H n hn.gt_two_pow_33 hn.mod_four
  have h1 := hn.lt_iterate hk
  omega

/-! ## The least escaping start -/

/-- If `n = T^j m` is an escaping start above `m > 0` and the points `T^i m`, `0 < i < j`, are
above `m`, then `m` is an escaping start. -/
theorem Escaping.of_iterate {m n j : ℕ} (hm : 0 < m) (h : Escaping n)
    (hj : shortcutStep^[j] m = n) (hmn : m < n)
    (hmid : ∀ i, 0 < i → i < j → m < shortcutStep^[i] m) : Escaping m := by
  refine ⟨hm, fun k hk => ?_⟩
  rcases Nat.lt_or_ge k j with hkj | hkj
  · exact hmid k hk hkj
  · have e : shortcutStep^[k] m = shortcutStep^[k - j] n := by
      rw [← hj, ← Function.iterate_add_apply shortcutStep (k - j) j m, Nat.sub_add_cancel hkj]
    rw [e]
    rcases Nat.eq_zero_or_pos (k - j) with h0 | h0
    · rw [h0]
      exact hmn
    · exact lt_trans hmn (h.lt_iterate h0)

/-- An escaping start `≡ 2 (mod 3)` has a smaller escaping start one step before it. -/
theorem Escaping.exists_lt_of_mod_three {n : ℕ} (h : Escaping n) (h3 : n % 3 = 2) :
    ∃ m, m < n ∧ Escaping m := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
  have e1 := two_mul_shortcutStep_of_mod_two_eq_one (n := 2 * q + 1) (by omega)
  have hj : shortcutStep^[1] (2 * q + 1) = 3 * q + 2 := by
    show shortcutStep (2 * q + 1) = 3 * q + 2
    omega
  exact ⟨2 * q + 1, by omega,
    Escaping.of_iterate (by omega) h hj (by omega) fun i hi hi1 => by omega⟩

/-- An escaping start `≡ 4 (mod 9)` has a smaller escaping start three steps before it. -/
theorem Escaping.exists_lt_of_mod_nine {n : ℕ} (h : Escaping n) (h9 : n % 9 = 4) :
    ∃ m, m < n ∧ Escaping m := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 9 * q + 4 := ⟨n / 9, by omega⟩
  have e1 := two_mul_shortcutStep_of_mod_two_eq_one (n := 8 * q + 3) (by omega)
  have s1 : shortcutStep (8 * q + 3) = 12 * q + 5 := by omega
  have e2 := two_mul_shortcutStep_of_mod_two_eq_one (n := 12 * q + 5) (by omega)
  have s2 : shortcutStep (12 * q + 5) = 18 * q + 8 := by omega
  have e3 := two_mul_shortcutStep_of_mod_two_eq_zero (n := 18 * q + 8) (by omega)
  have s3 : shortcutStep (18 * q + 8) = 9 * q + 4 := by omega
  have t1 : shortcutStep^[1] (8 * q + 3) = 12 * q + 5 := s1
  have t2 : shortcutStep^[2] (8 * q + 3) = 18 * q + 8 := by
    show shortcutStep (shortcutStep (8 * q + 3)) = 18 * q + 8
    rw [s1, s2]
  have t3 : shortcutStep^[3] (8 * q + 3) = 9 * q + 4 := by
    show shortcutStep (shortcutStep (shortcutStep (8 * q + 3))) = 9 * q + 4
    rw [s1, s2, s3]
  refine ⟨8 * q + 3, by omega, Escaping.of_iterate (by omega) h t3 (by omega) fun i hi hi3 => ?_⟩
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · rw [t1]
    omega
  · rw [t2]
    omega

/-- If an escaping start exists, the least one is `≡ 3 (mod 4)`, `≢ 2 (mod 3)` and
`≢ 4 (mod 9)`. -/
theorem exists_least_escaping (h : ∃ n, Escaping n) :
    ∃ n, Escaping n ∧ (∀ m, m < n → ¬Escaping m) ∧ n % 4 = 3 ∧ n % 3 ≠ 2 ∧ n % 9 ≠ 4 := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm, (Nat.find_spec h).mod_four,
    fun h3 => ?_, fun h9 => ?_⟩
  · obtain ⟨m, hm, hesc⟩ := (Nat.find_spec h).exists_lt_of_mod_three h3
    exact Nat.find_min h hm hesc
  · obtain ⟨m, hm, hesc⟩ := (Nat.find_spec h).exists_lt_of_mod_nine h9
    exact Nat.find_min h hm hesc

/-- If the orbit of a positive `m` reaches an escaping start `n > m`, then some point `m' ≤ m`
is an escaping start. -/
theorem Escaping.exists_le_of_iterate {n : ℕ} (h : Escaping n) :
    ∀ j m : ℕ, 0 < m → shortcutStep^[j] m = n → m < n → ∃ m', m' ≤ m ∧ Escaping m' := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m hm hj hmn
    by_cases hmid : ∀ i, 0 < i → i < j → m < shortcutStep^[i] m
    · exact ⟨m, le_refl m, Escaping.of_iterate hm h hj hmn hmid⟩
    · have hex : ∃ i, 0 < i ∧ i < j ∧ shortcutStep^[i] m ≤ m := by
        by_contra hne
        exact hmid fun i hi0 hij => by
          by_contra hlt
          exact hne ⟨i, hi0, hij, not_lt.1 hlt⟩
      obtain ⟨i, hi0, hij, hle⟩ := hex
      have hpos : 0 < shortcutStep^[i] m := shortcutIterate_pos hm i
      have hit : shortcutStep^[j - i] (shortcutStep^[i] m) = n := by
        rw [← Function.iterate_add_apply shortcutStep (j - i) i m, Nat.sub_add_cancel hij.le]
        exact hj
      obtain ⟨m', hm', hesc⟩ :=
        ih (j - i) (by omega) (shortcutStep^[i] m) hpos hit (lt_of_le_of_lt hle hmn)
      exact ⟨m', le_trans hm' hle, hesc⟩

/-- The least escaping start is not on the orbit of a smaller positive integer. -/
theorem Escaping.iterate_ne_of_least {n : ℕ} (h : Escaping n)
    (hmin : ∀ m, m < n → ¬Escaping m) {m : ℕ} (hm : 0 < m) (hmn : m < n) (j : ℕ) :
    shortcutStep^[j] m ≠ n := by
  intro hj
  obtain ⟨m', hm', hesc⟩ := h.exists_le_of_iterate j m hm hj hmn
  exact hmin m' (lt_of_le_of_lt hm' hmn) hesc

/-- An escaping start `≡ 10 (mod 81)` has a smaller escaping start six steps before it. -/
theorem Escaping.exists_lt_of_mod_eighty_one {n : ℕ} (h : Escaping n) (h81 : n % 81 = 10) :
    ∃ m, m < n ∧ Escaping m := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 81 * q + 10 := ⟨n / 81, by omega⟩
  have e1 := two_mul_shortcutStep_of_mod_two_eq_one (n := 64 * q + 7) (by omega)
  have s1 : shortcutStep (64 * q + 7) = 96 * q + 11 := by omega
  have e2 := two_mul_shortcutStep_of_mod_two_eq_one (n := 96 * q + 11) (by omega)
  have s2 : shortcutStep (96 * q + 11) = 144 * q + 17 := by omega
  have e3 := two_mul_shortcutStep_of_mod_two_eq_one (n := 144 * q + 17) (by omega)
  have s3 : shortcutStep (144 * q + 17) = 216 * q + 26 := by omega
  have e4 := two_mul_shortcutStep_of_mod_two_eq_zero (n := 216 * q + 26) (by omega)
  have s4 : shortcutStep (216 * q + 26) = 108 * q + 13 := by omega
  have e5 := two_mul_shortcutStep_of_mod_two_eq_one (n := 108 * q + 13) (by omega)
  have s5 : shortcutStep (108 * q + 13) = 162 * q + 20 := by omega
  have e6 := two_mul_shortcutStep_of_mod_two_eq_zero (n := 162 * q + 20) (by omega)
  have s6 : shortcutStep (162 * q + 20) = 81 * q + 10 := by omega
  have t1 : shortcutStep^[1] (64 * q + 7) = 96 * q + 11 := by
    show shortcutStep (64 * q + 7) = 96 * q + 11
    rw [s1]
  have t2 : shortcutStep^[2] (64 * q + 7) = 144 * q + 17 := by
    show shortcutStep (shortcutStep (64 * q + 7)) = 144 * q + 17
    rw [s1, s2]
  have t3 : shortcutStep^[3] (64 * q + 7) = 216 * q + 26 := by
    show shortcutStep (shortcutStep (shortcutStep (64 * q + 7))) = 216 * q + 26
    rw [s1, s2, s3]
  have t4 : shortcutStep^[4] (64 * q + 7) = 108 * q + 13 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (64 * q + 7)))) = 108 * q + 13
    rw [s1, s2, s3, s4]
  have t5 : shortcutStep^[5] (64 * q + 7) = 162 * q + 20 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (64 * q + 7))))) =
      162 * q + 20
    rw [s1, s2, s3, s4, s5]
  have t6 : shortcutStep^[6] (64 * q + 7) = 81 * q + 10 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (64 * q + 7)))))) = 81 * q + 10
    rw [s1, s2, s3, s4, s5, s6]
  refine ⟨64 * q + 7, by omega, Escaping.of_iterate (by omega) h t6 (by omega) fun i hi hi6 => ?_⟩
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl
  · rw [t1]
    omega
  · rw [t2]
    omega
  · rw [t3]
    omega
  · rw [t4]
    omega
  · rw [t5]
    omega

/-- If an escaping start exists, the least one also avoids `10 (mod 81)` and lies in one of the
classes `3, 7, 15, 19, 27 (mod 36)`. -/
theorem exists_least_escaping_mod (h : ∃ n, Escaping n) :
    ∃ n, Escaping n ∧ (∀ m, m < n → ¬Escaping m) ∧ n % 81 ≠ 10 ∧
      (n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27) := by
  obtain ⟨n, hn, hmin, h4, h3, h9⟩ := exists_least_escaping h
  have hcls : n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27 := by
    have e4 : n % 36 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by norm_num)
    have e3 : n % 36 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
    have e9 : n % 36 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)
    have hr : n % 36 < 36 := Nat.mod_lt _ (by norm_num)
    rw [← e4] at h4
    rw [← e3] at h3
    rw [← e9] at h9
    generalize n % 36 = r at hr h4 h3 h9 ⊢
    interval_cases r <;> omega
  refine ⟨n, hn, hmin, fun h81 => ?_, hcls⟩
  obtain ⟨m, hm, hesc⟩ := hn.exists_lt_of_mod_eighty_one h81
  exact hmin m hm hesc

/-! ## The least counterexample -/

/-- Without nontrivial cycles, a least positive integer that does not reach `1` is an escaping
start. -/
theorem escaping_of_leastFailure (hc : NoNontrivialCycle) {n : ℕ}
    (h : LeastFailureSieve.LeastFailure ReachesOne n) : Escaping n := by
  have hle := fun k => h.le_iterate reachesOne_shortcutStep k
  obtain ⟨hn, hnR, -⟩ := h
  refine ⟨hn, fun k hk => ?_⟩
  rcases lt_or_eq_of_le (hle k) with hlt | heq
  · exact hlt
  · exfalso
    rcases ShortcutCycleBridge.shortcutCyclesTrivial_of_noNontrivialCycle hc n k hn hk heq.symm
      with h1 | h2
    · rw [h1] at hnR
      exact hnR reachesOne_one
    · rw [h2] at hnR
      exact hnR ((reachesOne_iff_shortcut 2).2 ⟨1, shortcutStep_two⟩)

/-- Without nontrivial cycles, the least counterexample is the least escaping start. -/
theorem leastFailure_iff_least_escaping (hc : NoNontrivialCycle) (n : ℕ) :
    LeastFailureSieve.LeastFailure ReachesOne n ↔ Escaping n ∧ ∀ m, m < n → ¬Escaping m := by
  constructor
  · intro h
    refine ⟨escaping_of_leastFailure hc h, fun m hm hesc => ?_⟩
    obtain ⟨-, -, hmin⟩ := h
    exact hesc.not_reachesOne (hmin m hesc.pos hm)
  · rintro ⟨hesc, hmin⟩
    refine ⟨hesc.pos, hesc.not_reachesOne, fun m hm0 hmn => ?_⟩
    by_contra hmR
    obtain ⟨m', hm', hlf⟩ := LeastFailureSieve.exists_leastFailure hm0 hmR
    exact hmin m' (lt_of_le_of_lt hm' hmn) (escaping_of_leastFailure hc hlf)

/-! ## Density -/

/-- The escaping starts have natural density zero: the starts that are not escaping have
density one. -/
theorem not_escaping_density_one :
    Filter.Tendsto (positiveStartsFraction fun n => ¬Escaping n) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le DensityOneForms.terras_density_one
    tendsto_const_nhds (fun N => ?_)
    (fun N => DensityOneForms.positiveStartsFraction_le_one _ N)
  apply positiveStartsFraction_mono
  rintro n ⟨k, hk⟩ hesc
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact lt_irrefl n hk
  · exact lt_asymm hk (hesc.lt_iterate h0)

/-! ## The open steps in terms of escaping starts -/

/-- Weak stopping at every positive start says that no start is escaping. -/
theorem weak_stopping_iff_no_escaping :
    (∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ shortcutStep^[k] n ≤ n) ↔ ∀ n, ¬Escaping n := by
  constructor
  · intro H n hn
    obtain ⟨k, hk, hle⟩ := H n hn.pos
    exact absurd (hn.lt_iterate hk) (not_lt.2 hle)
  · intro H n hn
    by_contra hcon
    refine H n ⟨hn, fun k hk => ?_⟩
    by_contra hlt
    exact hcon ⟨k, hk, not_lt.1 hlt⟩

/-- If no start is escaping, then no orbit is divergent. -/
theorem noDivergentOrbit_of_no_escaping (H : ∀ n, ¬Escaping n) : NoDivergentOrbit := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_escaping h
  exact H n hn

/-- Given the cycle step, the divergence step says exactly that no start is escaping. -/
theorem noDivergentOrbit_iff_no_escaping (hc : NoNontrivialCycle) :
    NoDivergentOrbit ↔ ∀ n, ¬Escaping n := by
  constructor
  · intro hd n hn
    exact hn.not_reachesOne (collatz_of_open_steps hc hd n hn.pos)
  · exact noDivergentOrbit_of_no_escaping

/-- The 3x + 1 conjecture holds exactly when there is neither a nontrivial cycle nor an
escaping start. -/
theorem collatz_iff_no_cycle_no_escaping :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ NoNontrivialCycle ∧ ∀ n, ¬Escaping n := by
  constructor
  · intro H
    constructor
    · intro n p hn hp hper
      exact ShortcutCycleBridge.mem_trivial_of_reachesOne hp hper (H n hn)
    · intro n hn
      exact hn.not_reachesOne (H n hn.pos)
  · rintro ⟨hc, he⟩ n hn
    exact collatz_of_open_steps hc (noDivergentOrbit_of_no_escaping he) n hn

end CollatzConjecture.EscapingStart
