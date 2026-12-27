import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

/-!
# Zero sleeves: a-process, pairing, and word-equation core

Formalization of the explicit core of jackrichardson's findings note
`n-25dfb70254`, building on Kelvin's `n-9e02285d86`. This is
verification/formalization of someone else's argument, not a new
mechanism. Neither row-314 callback is discharged; Collatz is not
proved.

Setup: `x_l = 3^(-l) - 1`. Writing a state as `m / 3^f` and putting
`a = m + 3^f` (so `a / 3^f = x + 1`), the shortcut step is

* `a` even (odd letter): `(a, f) -> (a / 2, f - 1)`;
* `a` odd (even letter): `(a, f) -> ((a + 3^f) / 2, f)`,

starting at `(1, l)` and stopping at `f = 0` with `a = n_l + 1`.

Proved here:

* positivity and `3 ∤ a` are preserved, clearing always terminates,
  so `clearTime l` and `endpoint l = n_l` are well defined, with
  `n_l ≥ 0` and `n_l ≠ 2 (mod 3)`;
* run lengths: an odd-`a` run with `a - 3^f = 2^v * u`, `u` odd,
  lasts exactly `v` steps and ends at an even `a`; an even-`a` run
  with `a = 2^v * u`, `u` odd, follows `(2^(v-k) * u, f - k)` for
  `k ≤ min v f`. Note the correction to the unqualified statement:
  the even run is truncated by stopping at `f = 0` when `f < v`
  (reachable example `l = 2`: state `(8, 2)` has `v = 3 > f = 2`);
* pairing: for even `l ≥ 2`, `clearTime (l + 1) = clearTime l` and
  `endpoint (l + 1) = endpoint l` (the two processes agree after two
  steps; `l = 0` is a genuine exception: times `0` versus `2`);
* word debt: for a word `w` with `l` ones, the affine formula
  `applyWord w x = (3^l * x + debt w) / 2^(length w)`, the append
  decomposition of `debt`, `debt (b :: w) % 2 = b`, the equivalence
  `applyWord w (3^(-l) - 1) = n ↔ debt w = n * 2^(length w) + 3^l - 1`,
  and the intermediate-numerator formula with its parity: under the
  debt equation, after a prefix the state is `m / 3^(l - ones prefix)`
  with `m = n * 2^(length suffix) - debt suffix`, and `m % 2` is the
  next letter. This is the parity-consistency core of the
  word-equation equivalence.

Explicit remaining links (not proved here): identification of the
process-generated letter word with the parity-consistent word in the
canonical ledger shortcut definitions; `n_l ≥ 1` for `l ≥ 2`
(equivalently excluding `debt w = 3^l - 1` for a clearing word with
`l ≥ 2`, Kelvin's `WalletZeroSuffixDebt.only_one`); boundedness of
`n_l` along unbounded `l` (the actual open question); the second
arm / original-price payment; composition toward `Remaining`/`Q(B)`
and both callbacks.
-/

namespace ZeroSleeveAProcess

/-- The a-process step; identity once `f = 0` (stopped). -/
def step (s : ℤ × ℕ) : ℤ × ℕ :=
  if s.2 = 0 then s
  else if Even s.1 then (s.1 / 2, s.2 - 1)
  else ((s.1 + 3 ^ s.2) / 2, s.2)

theorem step_even {a : ℤ} {f : ℕ} (hf : f ≠ 0) (ha : Even a) :
    step (a, f) = (a / 2, f - 1) := by
  unfold step
  rw [if_neg hf, if_pos ha]

theorem step_odd {a : ℤ} {f : ℕ} (hf : f ≠ 0) (ha : ¬ Even a) :
    step (a, f) = ((a + 3 ^ f) / 2, f) := by
  unfold step
  rw [if_neg hf, if_neg ha]

theorem odd_three_pow (f : ℕ) : Odd ((3 : ℤ) ^ f) :=
  Odd.pow ⟨1, by norm_num⟩

/-- One step preserves positivity and non-divisibility by `3`. -/
theorem step_preserves {a : ℤ} {f : ℕ} (ha : 0 < a) (h3 : ¬ (3 : ℤ) ∣ a) :
    0 < (step (a, f)).1 ∧ ¬ (3 : ℤ) ∣ (step (a, f)).1 := by
  by_cases hf : f = 0
  · simp [step, hf, ha, h3]
  · by_cases he : Even a
    · have he' := he
      obtain ⟨r, hr⟩ := he'
      have hdiv : a / 2 = r := by omega
      rw [step_even hf he]
      simp only [hdiv]
      constructor
      · omega
      · intro hd
        apply h3
        obtain ⟨k, hk⟩ := hd
        exact ⟨2 * k, by omega⟩
    · have hodd : Odd a := Int.not_even_iff_odd.mp he
      obtain ⟨r, hr⟩ := hodd.add_odd (odd_three_pow f)
      have hdiv : (a + 3 ^ f) / 2 = r := by omega
      rw [step_odd hf he]
      simp only [hdiv]
      constructor
      · have hpos : (0 : ℤ) < 3 ^ f := by positivity
        omega
      · intro hd
        apply h3
        obtain ⟨k, hk⟩ := hd
        have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf
        have h3dvd : (3 : ℤ) ∣ 3 ^ f := by
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          exact ⟨3 ^ g, by ring⟩
        obtain ⟨j, hj⟩ := h3dvd
        exact ⟨2 * k - j, by omega⟩

theorem iterate_preserves (t : ℕ) {a : ℤ} {f : ℕ}
    (ha : 0 < a) (h3 : ¬ (3 : ℤ) ∣ a) :
    0 < (step^[t] (a, f)).1 ∧ ¬ (3 : ℤ) ∣ (step^[t] (a, f)).1 := by
  induction t generalizing a f with
  | zero => exact ⟨ha, h3⟩
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      have h := step_preserves (a := a) (f := f) ha h3
      exact ih h.1 h.2

/-- Clearing terminates: lexicographic descent on
`(f, |a - 3^f|)`; odd-`a` steps halve `a - 3^f`, even-`a` steps
decrease `f`. -/
theorem exists_clear : ∀ (f : ℕ) (a : ℤ), 0 < a → ¬ (3 : ℤ) ∣ a →
    ∃ t, (step^[t] (a, f)).2 = 0 := by
  intro f
  induction f with
  | zero =>
      intro a _ _
      exact ⟨0, rfl⟩
  | succ f ihf =>
      -- strong induction on `|a - 3^(f+1)|`
      have key : ∀ k : ℕ, ∀ a : ℤ, 0 < a → ¬ (3 : ℤ) ∣ a →
          (a - 3 ^ (f + 1)).natAbs = k →
          ∃ t, (step^[t] (a, f + 1)).2 = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ihk =>
            intro a ha h3 hk
            by_cases he : Even a
            · have hpres := step_preserves (a := a) (f := f + 1) ha h3
              rw [step_even (by omega) he] at hpres
              obtain ⟨t, ht⟩ := ihf (a / 2) hpres.1 hpres.2
              refine ⟨t + 1, ?_⟩
              rw [Function.iterate_succ_apply, step_even (by omega) he]
              simpa using ht
            · have hodd : Odd a := Int.not_even_iff_odd.mp he
              obtain ⟨r, hr⟩ := hodd.add_odd (odd_three_pow (f + 1))
              have hdiv : (a + 3 ^ (f + 1)) / 2 = r := by omega
              have hne : a - 3 ^ (f + 1) ≠ 0 := by
                intro hzero
                apply h3
                have : a = 3 ^ (f + 1) := by linarith
                rw [this]
                exact ⟨3 ^ f, by ring⟩
              have heven_diff : Even (a - 3 ^ (f + 1)) :=
                hodd.sub_odd (odd_three_pow (f + 1))
              have hhalf : r - 3 ^ (f + 1) = (a - 3 ^ (f + 1)) / 2 := by omega
              have hlt : (r - 3 ^ (f + 1)).natAbs < k := by
                rw [← hk, hhalf]
                obtain ⟨s, hs⟩ := heven_diff
                have hsne : s ≠ 0 := by
                  intro h0
                  apply hne
                  omega
                have h1 : ((a - 3 ^ (f + 1)) / 2).natAbs = s.natAbs := by
                  congr 1
                  omega
                rw [h1]
                have h2 : (a - 3 ^ (f + 1)).natAbs = 2 * s.natAbs := by
                  have : a - 3 ^ (f + 1) = 2 * s := by omega
                  rw [this]
                  simp [Int.natAbs_mul]
                omega
              have hpres := step_preserves (a := a) (f := f + 1) ha h3
              rw [step_odd (by omega) he, hdiv] at hpres
              obtain ⟨t, ht⟩ := ihk _ hlt r hpres.1 hpres.2 rfl
              refine ⟨t + 1, ?_⟩
              rw [Function.iterate_succ_apply, step_odd (by omega) he, hdiv]
              exact ht
      intro a ha h3
      exact key _ a ha h3 rfl

/-- Clearing time `h_l`. -/
def clearTime (l : ℕ) : ℕ :=
  Nat.find (exists_clear l 1 one_pos (by norm_num))

/-- Endpoint `n_l`. -/
def endpoint (l : ℕ) : ℤ :=
  (step^[clearTime l] (1, l)).1 - 1

theorem clearTime_spec (l : ℕ) : (step^[clearTime l] (1, l)).2 = 0 :=
  Nat.find_spec (exists_clear l 1 one_pos (by norm_num))

theorem endpoint_nonneg (l : ℕ) : 0 ≤ endpoint l := by
  have h := (iterate_preserves (clearTime l) (a := 1) (f := l)
    one_pos (by norm_num)).1
  unfold endpoint
  omega

theorem endpoint_mod_three_ne_two (l : ℕ) :
    ¬ Int.ModEq 3 (endpoint l) 2 := by
  intro hmod
  have h3 := (iterate_preserves (clearTime l) (a := 1) (f := l)
    one_pos (by norm_num)).2
  apply h3
  have : Int.ModEq 3 (step^[clearTime l] (1, l)).1 0 := by
    unfold endpoint at hmod
    have h := hmod.add_right 1
    have h' : Int.ModEq 3 (step^[clearTime l] (1, l)).1 3 := by
      simpa [endpoint] using h
    exact h'.trans (by decide)
  exact Int.modEq_zero_iff_dvd.mp this

/-- `f` drops by at most one per step, so `clearTime l ≥ l`. -/
theorem snd_add_le (t : ℕ) (s : ℤ × ℕ) :
    s.2 ≤ (step^[t] s).2 + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have h1 : ∀ r : ℤ × ℕ, (step r).2 ≥ r.2 - 1 := by
        intro r
        unfold step
        split_ifs <;> simp_all <;> omega
      have h2 := ih s
      have h3 := h1 (step^[t] s)
      omega

theorem le_clearTime (l : ℕ) : l ≤ clearTime l := by
  by_contra h
  push_neg at h
  have h1 := snd_add_le (clearTime l) (1, l)
  rw [clearTime_spec] at h1
  simp at h1
  omega

/-- `9^m = 8k + 1` for some `k`. -/
theorem nine_pow_eq (m : ℕ) : ∃ k : ℤ, (9 : ℤ) ^ m = 8 * k + 1 := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨9 * k + 1, by rw [pow_succ, hk]; ring⟩

/-- Pairing, two-step form: for even `l`, the processes for `l` and
`l + 1` agree after two steps. -/
theorem two_step_pair {l : ℕ} (hl : Even l) :
    step^[2] (1, l) = step^[2] (1, l + 1) := by
  obtain ⟨m, rfl⟩ := hl
  by_cases hm : m = 0
  · subst hm
    decide
  · obtain ⟨k, hk⟩ := nine_pow_eq m
    have hpow : (3 : ℤ) ^ (m + m) = 8 * k + 1 := by
      have : (3 : ℤ) ^ (m + m) = 9 ^ m := by
        rw [show m + m = 2 * m by omega, pow_mul]
        norm_num
      rw [this, hk]
    have hpow1 : (3 : ℤ) ^ (m + m + 1) = 24 * k + 3 := by
      rw [pow_succ, hpow]; ring
    -- first steps: `a = 1` is odd
    have hs1 : step (1, m + m) = (1 + 4 * k, m + m) := by
      rw [step_odd (by omega) (by norm_num), hpow]
      congr 1
      omega
    have hs2 : step (1, m + m + 1) = (2 + 12 * k, m + m + 1) := by
      rw [step_odd (by omega) (by norm_num), hpow1]
      congr 1
      omega
    have hiter : ∀ s : ℤ × ℕ, step^[2] s = step (step s) := by
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_one]
    rw [hiter, hiter, hs1, hs2]
    -- LHS: `1 + 4k` odd, odd step; RHS: `2 + 12k` even, even step
    have hodd : ¬ Even (1 + 4 * k) := by
      rw [Int.not_even_iff_odd]
      exact ⟨2 * k, by ring⟩
    have heven : Even (2 + 12 * k) := ⟨1 + 6 * k, by ring⟩
    rw [step_odd (by omega) hodd, step_even (by omega) heven, hpow]
    congr 1
    omega

/-- Pairing: for even `l ≥ 2`, clearing times and endpoints agree
for `l` and `l + 1`. -/
theorem pair_clearTime_endpoint {l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) :
    clearTime (l + 1) = clearTime l ∧ endpoint (l + 1) = endpoint l := by
  have hshift : ∀ t : ℕ, step^[t + 2] (1, l) = step^[t + 2] (1, l + 1) := by
    intro t
    rw [Function.iterate_add_apply, Function.iterate_add_apply,
      two_step_pair hl]
  have hge : 2 ≤ clearTime l := le_trans hl2 (le_clearTime l)
  have hge1 : 2 ≤ clearTime (l + 1) :=
    le_trans (by omega) (le_clearTime (l + 1))
  have htime : clearTime (l + 1) = clearTime l := by
    apply le_antisymm
    · -- `clearTime (l+1) ≤ clearTime l`
      unfold clearTime
      apply Nat.find_min'
      obtain ⟨t, ht⟩ : ∃ t, clearTime l = t + 2 := ⟨clearTime l - 2, by omega⟩
      have h := clearTime_spec l
      rw [ht, hshift t] at h
      rw [← ht] at h
      exact h
    · unfold clearTime
      apply Nat.find_min'
      obtain ⟨t, ht⟩ : ∃ t, clearTime (l + 1) = t + 2 :=
        ⟨clearTime (l + 1) - 2, by omega⟩
      have h := clearTime_spec (l + 1)
      rw [ht, ← hshift t] at h
      rw [← ht] at h
      exact h
  refine ⟨htime, ?_⟩
  unfold endpoint
  obtain ⟨t, ht⟩ : ∃ t, clearTime l = t + 2 := ⟨clearTime l - 2, by omega⟩
  rw [htime, ht, hshift t]

/-- Odd-`a` run: if `a - 3^f = 2^v * u` with `u` odd and `v ≥ 1`,
the next `v` states are `(3^f + 2^(v-k) * u, f)`, odd for `k < v`
and even at `k = v`. So the odd run has length exactly `v`. -/
theorem odd_run {a : ℤ} {f v : ℕ} {u : ℤ}
    (hf : 1 ≤ f) (hu : Odd u) (hv : 1 ≤ v)
    (h : a - 3 ^ f = 2 ^ v * u) :
    ∀ k ≤ v, step^[k] (a, f) = (3 ^ f + 2 ^ (v - k) * u, f) ∧
      (k < v → Odd (3 ^ f + 2 ^ (v - k) * u)) ∧
      (k = v → Even (3 ^ f + 2 ^ (v - k) * u)) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
        congr 1
        linarith
      · intro _
        have heven : Even ((2 : ℤ) ^ v * u) := by
          obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
          rw [hw, pow_succ]
          exact ⟨2 ^ w * u, by ring⟩
        exact (odd_three_pow f).add_even heven
      · intro hkv
        omega
  | succ k ih =>
      intro hk
      have hk' : k ≤ v := by omega
      obtain ⟨hstate, hodd_k, -⟩ := ih hk'
      have hkv : k < v := by omega
      have hodd := hodd_k hkv
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hstate,
          step_odd (by omega) (Int.not_even_iff_odd.mpr hodd)]
        congr 1
        have hpow : (2 : ℤ) ^ (v - k) = 2 * 2 ^ (v - (k + 1)) := by
          rw [show v - k = (v - (k + 1)) + 1 by omega, pow_succ]
          ring
        have hX : (2 : ℤ) ^ (v - k) * u
            = 2 * (2 ^ (v - (k + 1)) * u) := by
          rw [hpow]; ring
        have : (3 ^ f + 2 ^ (v - k) * u + 3 ^ f) / 2
            = 3 ^ f + 2 ^ (v - (k + 1)) * u := by
          rw [hX]
          omega
        exact this
      · intro hk1
        have heven : Even ((2 : ℤ) ^ (v - (k + 1)) * u) := by
          obtain ⟨w, hw⟩ : ∃ w, v - (k + 1) = w + 1 :=
            ⟨v - (k + 1) - 1, by omega⟩
          rw [hw, pow_succ]
          exact ⟨2 ^ w * u, by ring⟩
        exact (odd_three_pow f).add_even heven
      · intro hk1
        have : v - (k + 1) = 0 := by omega
        rw [this]
        simp only [pow_zero, one_mul]
        exact (odd_three_pow f).add_odd hu

/-- Even-`a` run: if `a = 2^v * u` with `u` odd and `v ≥ 1`, the
states are `(2^(v-k) * u, f - k)` for `k ≤ min v f`. In particular
the run reaches an odd `a` after `v` steps if `v ≤ f`, and is
truncated by stopping at `f = 0` if `f < v`. -/
theorem even_run {a : ℤ} {f v : ℕ} {u : ℤ}
    (hu : Odd u) (hv : 1 ≤ v) (h : a = 2 ^ v * u) :
    ∀ k ≤ min v f, step^[k] (a, f) = (2 ^ (v - k) * u, f - k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [h]
  | succ k ih =>
      intro hk
      have hk' : k ≤ min v f := by omega
      have hstate := ih hk'
      have hkv : k < v := by
        have := Nat.le_of_succ_le (le_trans hk (Nat.min_le_left v f))
        omega
      have hkf : k < f := by
        have := Nat.le_of_succ_le (le_trans hk (Nat.min_le_right v f))
        omega
      rw [Function.iterate_succ_apply', hstate]
      have heven : Even ((2 : ℤ) ^ (v - k) * u) := by
        obtain ⟨w, hw⟩ : ∃ w, v - k = w + 1 := ⟨v - k - 1, by omega⟩
        rw [hw, pow_succ]
        exact ⟨2 ^ w * u, by ring⟩
      rw [step_even (by omega) heven]
      congr 1
      · have hpow : (2 : ℤ) ^ (v - k) = 2 * 2 ^ (v - (k + 1)) := by
          rw [show v - k = (v - (k + 1)) + 1 by omega, pow_succ]
          ring
        have hX : (2 : ℤ) ^ (v - k) * u
            = 2 * (2 ^ (v - (k + 1)) * u) := by
          rw [hpow]; ring
        rw [hX]
        exact Int.mul_ediv_cancel_left _ (show (2 : ℤ) ≠ 0 by norm_num)

/-! ## Word debt -/

/-- Number of ones (odd letters) in a word. -/
def ones : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + ones w

/-- Debt `D(w)`, defined by `T^h(x) = (3^(ones w) * x + D(w)) / 2^h`
for the affine word action. -/
def debt : List Bool → ℤ
  | [] => 0
  | b :: w => 3 ^ ones w * (if b then 1 else 0) + 2 * debt w

/-- Affine word action over `ℚ`: letter `true` is `(3x + 1) / 2`,
letter `false` is `x / 2`. -/
def applyWord : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => applyWord w (((if b then 3 else 1) * x + (if b then 1 else 0)) / 2)

theorem ones_append (w₁ w₂ : List Bool) :
    ones (w₁ ++ w₂) = ones w₁ + ones w₂ := by
  induction w₁ with
  | nil => simp [ones]
  | cons b w₁ ih => simp [ones, ih, Nat.add_assoc]

theorem applyWord_eq (w : List Bool) (x : ℚ) :
    applyWord w x = (3 ^ ones w * x + debt w) / 2 ^ w.length := by
  induction w generalizing x with
  | nil => simp [applyWord, ones, debt]
  | cons b w ih =>
      rw [applyWord, ih]
      cases b <;> simp [ones, debt, pow_succ] <;> push_cast <;> ring

theorem debt_append (w₁ w₂ : List Bool) :
    debt (w₁ ++ w₂)
      = 3 ^ ones w₂ * debt w₁ + 2 ^ w₁.length * debt w₂ := by
  induction w₁ with
  | nil => simp [debt]
  | cons b w₁ ih =>
      simp only [List.cons_append, debt, ones_append, List.length_cons, ih]
      rw [pow_add, pow_succ]
      ring

/-- `debt (b :: w) % 2 = b`: only the first letter contributes
mod `2`. -/
theorem debt_cons_mod_two (b : Bool) (w : List Bool) :
    debt (b :: w) % 2 = (if b then 1 else 0) := by
  obtain ⟨k, hk⟩ := odd_three_pow (ones w)
  cases b <;> simp [debt, hk] <;> omega

/-- Word-equation equivalence at the affine level: a word with `l`
ones sends `x_l = 3^(-l) - 1` to `n` iff its debt satisfies
`debt w = n * 2^(length w) + 3^l - 1`. -/
theorem debt_eq_iff_endpoint {w : List Bool} {l : ℕ} {n : ℤ}
    (hones : ones w = l) :
    applyWord w ((3 : ℚ) ^ (-(l : ℤ)) - 1) = n ↔
      debt w = n * 2 ^ w.length + 3 ^ l - 1 := by
  rw [applyWord_eq, hones]
  have h3 : (3 : ℚ) ^ l ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ w.length ≠ 0 := by positivity
  constructor
  · intro h
    have h' : (debt w : ℚ) = n * 2 ^ w.length + 3 ^ l - 1 := by
      have hz : (3 : ℚ) ^ (-(l : ℤ)) = 1 / 3 ^ l := by
        rw [zpow_neg, zpow_natCast, one_div]
      rw [hz] at h
      field_simp at h
      push_cast
      linarith [h]
    exact_mod_cast h'
  · intro h
    have h' : (debt w : ℚ) = n * 2 ^ w.length + 3 ^ l - 1 := by
      exact_mod_cast h
    have hz : (3 : ℚ) ^ (-(l : ℤ)) = 1 / 3 ^ l := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [hz]
    field_simp
    push_cast
    linarith [h']

/-- Intermediate numerator: under the debt equation for
`pre ++ suf` with `l` ones in total, the state after `pre` is
`m / 3^(l - ones pre)` where `m = n * 2^(length suf) - debt suf`. -/
theorem intermediate_numerator {pre suf : List Bool} {l : ℕ} {n : ℤ}
    (hones : ones (pre ++ suf) = l)
    (hdebt : debt (pre ++ suf)
      = n * 2 ^ (pre ++ suf).length + 3 ^ l - 1) :
    applyWord pre ((3 : ℚ) ^ (-(l : ℤ)) - 1)
      = (n * 2 ^ suf.length - debt suf : ℤ)
        / 3 ^ (l - ones pre) := by
  have hones' : ones pre + ones suf = l := by
    rw [← ones_append]; exact hones
  have hdebt' : (debt pre : ℚ) * 3 ^ ones suf
      + 2 ^ pre.length * debt suf
      = n * 2 ^ (pre.length + suf.length) + 3 ^ l - 1 := by
    have h := hdebt
    rw [debt_append, List.length_append] at h
    have h' : ((3 ^ ones suf * debt pre
        + 2 ^ pre.length * debt suf : ℤ) : ℚ)
        = ((n * 2 ^ (pre.length + suf.length) + 3 ^ l - 1 : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [h']
  rw [applyWord_eq]
  have h3l : (3 : ℚ) ^ l ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ pre.length ≠ 0 := by positivity
  have h3s : (3 : ℚ) ^ (l - ones pre) ≠ 0 := by positivity
  have hexp : l - ones pre = ones suf := by omega
  rw [hexp]
  have hz : (3 : ℚ) ^ (-(l : ℤ)) = 1 / 3 ^ l := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hz]
  have hpow : (3 : ℚ) ^ l = 3 ^ ones pre * 3 ^ ones suf := by
    rw [← pow_add, hones']
  field_simp
  push_cast
  have h2pow : (2 : ℚ) ^ (pre.length + suf.length)
      = 2 ^ pre.length * 2 ^ suf.length := by rw [pow_add]
  rw [hpow, h2pow] at hdebt'
  rw [hpow]
  linear_combination (3 : ℚ) ^ ones pre * 3 ^ ones suf * hdebt'

/-- Parity of the intermediate numerator is the next letter: this is
the parity-consistency content of the word-equation equivalence. -/
theorem intermediate_parity {pre suf : List Bool} {b : Bool}
    {l : ℕ} {n : ℤ}
    (hones : ones (pre ++ b :: suf) = l)
    (hdebt : debt (pre ++ b :: suf)
      = n * 2 ^ (pre ++ b :: suf).length + 3 ^ l - 1) :
    ∃ m : ℤ,
      applyWord pre ((3 : ℚ) ^ (-(l : ℤ)) - 1)
        = m / 3 ^ (l - ones pre) ∧
      m % 2 = (if b then 1 else 0) := by
  refine ⟨n * 2 ^ (b :: suf).length - debt (b :: suf),
    intermediate_numerator hones hdebt, ?_⟩
  have hmod := debt_cons_mod_two b suf
  have hpow2 : (2 : ℤ) ^ (b :: suf).length = 2 * 2 ^ suf.length := by
    rw [List.length_cons, pow_succ]; ring
  rw [hpow2]
  by_cases hb : b = true
  · subst hb
    change debt (true :: suf) % 2 = 1 at hmod
    change (n * (2 * 2 ^ suf.length) - debt (true :: suf)) % 2 = 1
    have hfac : n * (2 * 2 ^ suf.length) = 2 * (n * 2 ^ suf.length) := by ring
    rw [hfac]
    omega
  · have hb' : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd rfl hb
    subst hb'
    change debt (false :: suf) % 2 = 0 at hmod
    change (n * (2 * 2 ^ suf.length) - debt (false :: suf)) % 2 = 0
    have hfac : n * (2 * 2 ^ suf.length) = 2 * (n * 2 ^ suf.length) := by ring
    rw [hfac]
    omega

#print axioms exists_clear
#print axioms endpoint_mod_three_ne_two
#print axioms pair_clearTime_endpoint
#print axioms odd_run
#print axioms even_run
#print axioms debt_eq_iff_endpoint
#print axioms intermediate_parity

end ZeroSleeveAProcess
