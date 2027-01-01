import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # Residues of a least failure: the `3`-adic sieve

Let `P` be a shortcut label (`P n ↔ P (T n)`, `T = shortcutStep`; for example "reaches `1`" or
"has a bounded orbit"). Call `n` a *least failure* of `P` when `n > 0`, `P n` fails and `P` holds
for every positive `m < n` (`LeastFailure`). If `P` fails somewhere on the positive integers, it
has a least failure (`exists_leastFailure`).

A least failure has no positive start below it whose orbit reaches it, and no iterate below
itself. This is the principle behind the sieves used in the numerical verifications of the
conjecture (T. Oliveira e Silva; D. Bařina, *Convergence verification of the Collatz problem*,
J. Supercomput. 77 (2021), for the sieve modulo `3^k`):

* `LeastFailure.le_iterate`: `n ≤ T^k n` for all `k` (forward: no descent);
* `LeastFailure.slope_gt`: hence `2^k < 3^e` for the first `k` steps whenever `3^k ≤ n`
  (`StoppingTimeDensity.le_iterate_iff`);
* `LeastFailure.slope_le`: every path `T^k m = n` from a positive `m` has `3^e ≤ 2^k`, `e` its
  number of odd steps (backward: a path of slope above `1` starts below `n`,
  `lt_iterate_of_slope`);
* forward residues: `n` is odd, and `n ≡ 3 (mod 4)` unless `n = 1`;
* backward residues: `n ≢ 2 (mod 3)`, `n ≢ 4 (mod 9)`, `n ≢ 10 (mod 81)`, from the smaller
  starts `(2 n - 1) / 3`, `(8 n - 5) / 9`, `(64 n - 73) / 81`. These are all classes modulo
  `3^5` excluded by a path of slope above `1`.

Together (`LeastFailure.mod_thirty_six`): a least failure other than `1` is `3`, `7`, `15`, `19`
or `27` modulo `36`. `forall_of_sieve` is the induction principle: to prove a label on all
positive integers it is enough to prove it at `1` and at every `n > 1` in the sieved classes,
assuming it below `n` and assuming that `n` never falls below itself.
`reachesOne_of_sieve` is the case `P = ReachesOne`.

For the forward sieve modulo `2^33` see `DescentTwoPow33`. -/

namespace CollatzConjecture.LeastFailureSieve

open CollatzConjecture

/-- `n` is the least positive integer at which `P` fails. -/
def LeastFailure (P : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ¬P n ∧ ∀ m, 0 < m → m < n → P m

/-- A property failing at a positive integer has a least failure. -/
theorem exists_leastFailure {P : ℕ → Prop} {n : ℕ} (hn : 0 < n) (h : ¬P n) :
    ∃ m, m ≤ n ∧ LeastFailure P m := by
  classical
  have hex : ∃ m, 0 < m ∧ ¬P m := ⟨n, hn, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hn, h⟩, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    ?_⟩
  intro m hm hlt
  by_contra hPm
  exact Nat.find_min hex hlt ⟨hm, hPm⟩

/-- A positive start whose first `k` steps have slope `3^e / 2^k > 1` lies below its `k`-th
iterate. -/
theorem lt_iterate_of_slope {k m : ℕ} (hm : 0 < m) (h : 2 ^ k < 3 ^ shortcutOddCount k m) :
    m < shortcutStep^[k] m := by
  have h1 := shortcutSlope_mul_le_shortcutIterate k m
  rw [shortcutSlope_eq_three_pow] at h1
  by_contra hcon
  have h2 : 2 ^ k * shortcutStep^[k] m ≤ 2 ^ k * m := Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ k * m < 3 ^ shortcutOddCount k m * m := mul_lt_mul_of_pos_right h hm
  omega

variable {P : ℕ → Prop}

/-- One odd step, as an equivalence of labels. -/
theorem odd_step (hP : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ} (h : 2 * y = 3 * x + 1)
    (hx : x % 2 = 1) : P x ↔ P y := by
  have h1 := two_mul_shortcutStep_of_mod_two_eq_one hx
  have h2 : shortcutStep x = y := by omega
  rw [← h2]
  exact hP x

/-- One even step, as an equivalence of labels. -/
theorem even_step (hP : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ} (h : x = 2 * y) :
    P x ↔ P y := by
  subst h
  exact shortcutLabel_two_mul hP y

/-- Backward: a path from a positive start into a least failure has slope at most `1`. -/
theorem LeastFailure.slope_le (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) {m k : ℕ} (hm : 0 < m) (hk : shortcutStep^[k] m = n) :
    3 ^ shortcutOddCount k m ≤ 2 ^ k := by
  obtain ⟨-, hnP, hmin⟩ := h
  by_contra hcon
  have hlt : m < shortcutStep^[k] m := lt_iterate_of_slope hm (by omega)
  rw [hk] at hlt
  exact hnP ((invariantLabel_of_iterate_eq hP hk).1 (hmin m hm hlt))

/-- Forward: a least failure never falls below itself. -/
theorem LeastFailure.le_iterate (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) (k : ℕ) : n ≤ shortcutStep^[k] n := by
  obtain ⟨hn0, hnP, hmin⟩ := h
  by_contra hcon
  exact hnP ((invariantLabel_iterate hP k n).2
    (hmin _ (shortcutIterate_pos hn0 k) (by omega)))

/-- Forward, in Terras' coefficient form: for `3^k ≤ n` the first `k` steps of a least failure
`n` have slope above `1`. -/
theorem LeastFailure.slope_gt (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) {k : ℕ} (hk : 1 ≤ k) (hn : 3 ^ k ≤ n) :
    2 ^ k < 3 ^ shortcutOddCount k n :=
  (StoppingTimeDensity.le_iterate_iff hk hn).1 (h.le_iterate hP k)

/-- A least failure is odd. -/
theorem LeastFailure.mod_two (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) : n % 2 = 1 := by
  obtain ⟨hn0, hnP, hmin⟩ := h
  by_contra hcon
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
  exact hnP ((even_step hP (x := 2 * q) (y := q) rfl).2 (hmin q (by omega) (by omega)))

/-- A least failure other than `1` is `3` modulo `4`: `4 q + 1` falls to `3 q + 1`. -/
theorem LeastFailure.mod_four (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) (hn1 : n ≠ 1) : n % 4 = 3 := by
  have h2 := h.mod_two hP
  obtain ⟨hn0, hnP, hmin⟩ := h
  by_contra hcon
  obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
  have e : P (4 * q + 1) ↔ P (3 * q + 1) :=
    (odd_step hP (x := 4 * q + 1) (y := 6 * q + 2) (by omega) (by omega)).trans
      (even_step hP (x := 6 * q + 2) (y := 3 * q + 1) (by omega))
  exact hnP (e.2 (hmin (3 * q + 1) (by omega) (by omega)))

/-- A least failure is not `2` modulo `3`: `3 q + 2` comes from `2 q + 1`. -/
theorem LeastFailure.mod_three (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) : n % 3 ≠ 2 := by
  obtain ⟨hn0, hnP, hmin⟩ := h
  intro hcon
  obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
  have e : P (2 * q + 1) ↔ P (3 * q + 2) :=
    odd_step hP (x := 2 * q + 1) (y := 3 * q + 2) (by omega) (by omega)
  exact hnP (e.1 (hmin (2 * q + 1) (by omega) (by omega)))

/-- A least failure is not `4` modulo `9`: `9 q + 4` comes from `8 q + 3`. -/
theorem LeastFailure.mod_nine (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) : n % 9 ≠ 4 := by
  obtain ⟨hn0, hnP, hmin⟩ := h
  intro hcon
  obtain ⟨q, rfl⟩ : ∃ q, n = 9 * q + 4 := ⟨n / 9, by omega⟩
  have e : P (8 * q + 3) ↔ P (9 * q + 4) :=
    (odd_step hP (x := 8 * q + 3) (y := 12 * q + 5) (by omega) (by omega)).trans <|
    (odd_step hP (x := 12 * q + 5) (y := 18 * q + 8) (by omega) (by omega)).trans <|
    even_step hP (x := 18 * q + 8) (y := 9 * q + 4) (by omega)
  exact hnP (e.1 (hmin (8 * q + 3) (by omega) (by omega)))

/-- A least failure is not `10` modulo `81`: `81 q + 10` comes from `64 q + 7`. -/
theorem LeastFailure.mod_eighty_one (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) : n % 81 ≠ 10 := by
  obtain ⟨hn0, hnP, hmin⟩ := h
  intro hcon
  obtain ⟨q, rfl⟩ : ∃ q, n = 81 * q + 10 := ⟨n / 81, by omega⟩
  have e : P (64 * q + 7) ↔ P (81 * q + 10) :=
    (odd_step hP (x := 64 * q + 7) (y := 96 * q + 11) (by omega) (by omega)).trans <|
    (odd_step hP (x := 96 * q + 11) (y := 144 * q + 17) (by omega) (by omega)).trans <|
    (odd_step hP (x := 144 * q + 17) (y := 216 * q + 26) (by omega) (by omega)).trans <|
    (even_step hP (x := 216 * q + 26) (y := 108 * q + 13) (by omega)).trans <|
    (odd_step hP (x := 108 * q + 13) (y := 162 * q + 20) (by omega) (by omega)).trans <|
    even_step hP (x := 162 * q + 20) (y := 81 * q + 10) (by omega)
  exact hnP (e.1 (hmin (64 * q + 7) (by omega) (by omega)))

/-- A least failure other than `1` lies in one of five classes modulo `36`. -/
theorem LeastFailure.mod_thirty_six (hP : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : LeastFailure P n) (hn1 : n ≠ 1) :
    n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27 := by
  have h4 := h.mod_four hP hn1
  have h3 := h.mod_three hP
  have h9 := h.mod_nine hP
  have e4 : n % 36 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by norm_num)
  have e3 : n % 36 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
  have e9 : n % 36 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)
  have hlt : n % 36 < 36 := Nat.mod_lt n (by norm_num)
  rw [← e4] at h4
  rw [← e3] at h3
  rw [← e9] at h9
  generalize n % 36 = r at h4 h3 h9 hlt ⊢
  interval_cases r <;> first | omega | simp_all

/-- Induction through the sieve: a label holds on all positive integers once it holds at `1`
and at every `n > 1` in the sieved classes, given the label below `n` and given that `n` never
falls below itself. -/
theorem forall_of_sieve (hP : ∀ n, P n ↔ P (shortcutStep n)) (h1 : P 1)
    (h : ∀ n, 1 < n → n % 4 = 3 → n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
      (∀ m, 0 < m → m < n → P m) → (∀ k, n ≤ shortcutStep^[k] n) → P n) :
    ∀ n, 0 < n → P n := by
  intro n hn
  by_contra hcon
  obtain ⟨m, -, hm⟩ := exists_leastFailure hn hcon
  have hm1 : m ≠ 1 := by
    intro h'
    rw [h'] at hm
    exact hm.2.1 h1
  have hm0 := hm.1
  exact hm.2.1 (h m (by omega) (hm.mod_four hP hm1) (hm.mod_three hP) (hm.mod_nine hP)
    (hm.mod_eighty_one hP) hm.2.2 (hm.le_iterate hP))

/-- The sieve for the conjecture itself. -/
theorem reachesOne_of_sieve
    (h : ∀ n, 1 < n → n % 4 = 3 → n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
      (∀ m, 0 < m → m < n → ReachesOne m) → (∀ k, n ≤ shortcutStep^[k] n) → ReachesOne n) :
    ∀ n, 0 < n → ReachesOne n :=
  forall_of_sieve reachesOne_shortcutStep ((reachesOne_iff_shortcut 1).2 ⟨0, rfl⟩) h

end CollatzConjecture.LeastFailureSieve
