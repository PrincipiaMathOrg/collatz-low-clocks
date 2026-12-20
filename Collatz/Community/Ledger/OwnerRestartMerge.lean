import Mathlib.Tactic
import Collatz.Community.Ledger.Row314CommonRank

/-!
# Unbounded `(x, 9x+2)` owner restart and merge rule

Part `lean-31ea314b1e60`, from note `n-3ba2fa2c40`.

For `x = 16 * 2^m * q - 2` with `q` odd and positive and
`V = 9 * 3^m * q`, the ordered pair `(x, 9x+2)` evolves to
`(3V-1, V-1)` at clock `4+m`.  Two further steps either merge
(`V % 4 = 3`) or restart as `(9y+2, y)` with `y = V/4`
(`V % 4 = 1`).  An owner whose two arms `parent h`, `9 * parent h - 1`
simultaneously enter this pair in either order therefore satisfies
`Row314CommonRank.Paid W h` for every weight `W` in the merge branch,
via the `Merged` disjunct.  The optional expanding-run identity
`M * H(y) = a * H(x)` is included.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.OwnerRestartMerge

open CollatzConjecture.Row314CommonRank (parent Paid)
open CollatzConjecture.OriginalPaidRayResidual (Merged)

attribute [local instance] Classical.propDecidable

/-- One shortcut step, unfolded. -/
theorem step_eq (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem step_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 := by
  rw [step_eq, if_pos h]

theorem step_odd {n : ℕ} (h : ¬ Even n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  rw [step_eq, if_neg h]

theorem even_two_mul (a : ℕ) : Even (2 * a) := ⟨a, by ring⟩

theorem not_even_two_mul_add_one (a : ℕ) : ¬ Even (2 * a + 1) := by
  rintro ⟨r, hr⟩
  omega

theorem not_even_two_mul_sub_one {a : ℕ} (ha : 0 < a) :
    ¬ Even (2 * a - 1) := by
  rintro ⟨r, hr⟩
  omega

/-- Advancing an iterate by one known step. -/
theorem iterate_succ_of {k x a b : ℕ}
    (h : shortcutStep^[k] x = a) (hstep : shortcutStep a = b) :
    shortcutStep^[k + 1] x = b := by
  rw [Function.iterate_succ_apply', h, hstep]

/-- The pair at intermediate clocks `4 + k` for `k ≤ m`. -/
theorem pair_at_aux {m q : ℕ} (hq : 0 < q) :
    ∀ k ≤ m,
      shortcutStep^[4 + k] (16 * 2 ^ m * q - 2)
          = 27 * 2 ^ (m - k) * 3 ^ k * q - 1
        ∧ shortcutStep^[4 + k] (9 * (16 * 2 ^ m * q - 2) + 2)
          = 9 * 2 ^ (m - k) * 3 ^ k * q - 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    set A := 2 ^ m * q with hAdef
    have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e : ∀ c : ℕ, c * 2 ^ m * q = c * A := fun c => by ring
    constructor
    · simp only [Nat.sub_zero, pow_zero, mul_one, add_zero]
      rw [e 16, e 27]
      have h1 : shortcutStep^[1] (16 * A - 2) = 8 * A - 1 := by
        rw [Function.iterate_one,
          step_even (show Even (16 * A - 2) from
            ⟨8 * A - 1, by omega⟩)]
        omega
      have h2 : shortcutStep^[2] (16 * A - 2) = 12 * A - 1 :=
        iterate_succ_of h1 (by
          rw [step_odd (show ¬ Even (8 * A - 1) from by
            have := not_even_two_mul_sub_one (show 0 < 4 * A by omega)
            rwa [show 2 * (4 * A) = 8 * A by ring] at this)]
          omega)
      have h3 : shortcutStep^[3] (16 * A - 2) = 18 * A - 1 :=
        iterate_succ_of h2 (by
          rw [step_odd (show ¬ Even (12 * A - 1) from by
            have := not_even_two_mul_sub_one (show 0 < 6 * A by omega)
            rwa [show 2 * (6 * A) = 12 * A by ring] at this)]
          omega)
      have h4 : shortcutStep^[4] (16 * A - 2) = 27 * A - 1 :=
        iterate_succ_of h3 (by
          rw [step_odd (show ¬ Even (18 * A - 1) from by
            have := not_even_two_mul_sub_one (show 0 < 9 * A by omega)
            rwa [show 2 * (9 * A) = 18 * A by ring] at this)]
          omega)
      simpa using h4
    · simp only [Nat.sub_zero, pow_zero, mul_one, add_zero]
      rw [e 16, e 9]
      have h1 : shortcutStep^[1] (9 * (16 * A - 2) + 2) = 72 * A - 8 := by
        rw [Function.iterate_one,
          step_even (show Even (9 * (16 * A - 2) + 2) from
            ⟨72 * A - 8, by omega⟩)]
        omega
      have h2 : shortcutStep^[2] (9 * (16 * A - 2) + 2) = 36 * A - 4 :=
        iterate_succ_of h1 (by
          rw [step_even (show Even (72 * A - 8) from ⟨36 * A - 4, by omega⟩)]
          omega)
      have h3 : shortcutStep^[3] (9 * (16 * A - 2) + 2) = 18 * A - 2 :=
        iterate_succ_of h2 (by
          rw [step_even (show Even (36 * A - 4) from ⟨18 * A - 2, by omega⟩)]
          omega)
      have h4 : shortcutStep^[4] (9 * (16 * A - 2) + 2) = 9 * A - 1 :=
        iterate_succ_of h3 (by
          rw [step_even (show Even (18 * A - 2) from ⟨9 * A - 1, by omega⟩)]
          omega)
      simpa using h4
  | succ k ih =>
    intro hk
    obtain ⟨hleft, hright⟩ := ih (by omega)
    set A := 2 ^ (m - (k + 1)) * 3 ^ k * q with hAdef
    have hA : 0 < A := by positivity
    have hkm : m - k = (m - (k + 1)) + 1 := by omega
    have eleft : 27 * 2 ^ (m - k) * 3 ^ k * q = 54 * A := by
      rw [hkm, pow_succ]; ring
    have eleft' : 27 * 2 ^ (m - (k + 1)) * 3 ^ (k + 1) * q = 81 * A := by
      rw [pow_succ]; ring
    have eright : 9 * 2 ^ (m - k) * 3 ^ k * q = 18 * A := by
      rw [hkm, pow_succ]; ring
    have eright' : 9 * 2 ^ (m - (k + 1)) * 3 ^ (k + 1) * q = 27 * A := by
      rw [pow_succ]; ring
    constructor
    · have hstep : shortcutStep (27 * 2 ^ (m - k) * 3 ^ k * q - 1)
          = 27 * 2 ^ (m - (k + 1)) * 3 ^ (k + 1) * q - 1 := by
        rw [eleft, eleft',
          step_odd (show ¬ Even (54 * A - 1) from by
            have := not_even_two_mul_sub_one (show 0 < 27 * A by omega)
            rwa [show 2 * (27 * A) = 54 * A by ring] at this)]
        omega
      have := iterate_succ_of hleft hstep
      rwa [show 4 + (k + 1) = (4 + k) + 1 by omega]
    · have hstep : shortcutStep (9 * 2 ^ (m - k) * 3 ^ k * q - 1)
          = 9 * 2 ^ (m - (k + 1)) * 3 ^ (k + 1) * q - 1 := by
        rw [eright, eright',
          step_odd (show ¬ Even (18 * A - 1) from by
            have := not_even_two_mul_sub_one (show 0 < 9 * A by omega)
            rwa [show 2 * (9 * A) = 18 * A by ring] at this)]
        omega
      have := iterate_succ_of hright hstep
      rwa [show 4 + (k + 1) = (4 + k) + 1 by omega]

/-- The ordered pair at clock `4 + m` is `(3V - 1, V - 1)`. -/
theorem pair_at {m q : ℕ} (hq : 0 < q) :
    shortcutStep^[4 + m] (16 * 2 ^ m * q - 2) = 3 * (9 * 3 ^ m * q) - 1
      ∧ shortcutStep^[4 + m] (9 * (16 * 2 ^ m * q - 2) + 2)
        = 9 * 3 ^ m * q - 1 := by
  obtain ⟨h1, h2⟩ := pair_at_aux hq m le_rfl
  constructor
  · rw [h1]
    simp
    ring_nf
  · rw [h2]
    simp

/-- Two further steps from `(3V - 1, V - 1)` with `V % 4 = 3` merge. -/
theorem merge_two_steps {V : ℕ} (hV : V % 4 = 3) :
    shortcutStep^[2] (3 * V - 1) = shortcutStep^[2] (V - 1) := by
  obtain ⟨t, ht⟩ : ∃ t, V = 4 * t + 3 := ⟨V / 4, by omega⟩
  have h1 : shortcutStep^[1] (3 * V - 1) = 6 * t + 4 := by
    rw [Function.iterate_one, step_even (show Even (3 * V - 1) from ⟨6 * t + 4, by omega⟩)]
    omega
  have h2 : shortcutStep^[2] (3 * V - 1) = 3 * t + 2 :=
    iterate_succ_of h1 (by
      rw [step_even (show Even (6 * t + 4) from ⟨3 * t + 2, by omega⟩)]
      omega)
  have h3 : shortcutStep^[1] (V - 1) = 2 * t + 1 := by
    rw [Function.iterate_one, step_even (show Even (V - 1) from ⟨2 * t + 1, by omega⟩)]
    omega
  have h4 : shortcutStep^[2] (V - 1) = 3 * t + 2 :=
    iterate_succ_of h3 (by
      rw [step_odd (not_even_two_mul_add_one t)]
      omega)
  rw [h2, h4]

/-- Two further steps from `(3V - 1, V - 1)` with `V % 4 = 1` restart
as `(9 * (V / 4) + 2, V / 4)`. -/
theorem restart_two_steps {V : ℕ} (hV : V % 4 = 1) :
    shortcutStep^[2] (3 * V - 1) = 9 * (V / 4) + 2
      ∧ shortcutStep^[2] (V - 1) = V / 4 := by
  obtain ⟨t, ht⟩ : ∃ t, V = 4 * t + 1 := ⟨V / 4, by omega⟩
  have ht4 : V / 4 = t := by omega
  constructor
  · have h1 : shortcutStep^[1] (3 * V - 1) = 6 * t + 1 := by
      rw [Function.iterate_one, step_even (show Even (3 * V - 1) from ⟨6 * t + 1, by omega⟩)]
      omega
    have h2 : shortcutStep^[2] (3 * V - 1) = 9 * t + 2 :=
      iterate_succ_of h1 (by
        rw [step_odd (show ¬ Even (6 * t + 1) from by
          have := not_even_two_mul_add_one (3 * t)
          rwa [show 2 * (3 * t) = 6 * t by ring] at this)]
        omega)
    rw [h2, ht4]
  · have h1 : shortcutStep^[1] (V - 1) = 2 * t := by
      rw [Function.iterate_one, step_even (show Even (V - 1) from ⟨2 * t, by omega⟩)]
      omega
    have h2 : shortcutStep^[2] (V - 1) = t :=
      iterate_succ_of h1 (by
        rw [step_even (even_two_mul t)]
        omega)
    rw [h2, ht4]

/-- `V = 9 * 3^m * q` is odd when `q` is odd. -/
theorem V_odd {m q : ℕ} (hq : q % 2 = 1) : (9 * 3 ^ m * q) % 2 = 1 := by
  have h3 : (3 ^ m) % 2 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ]; omega
  simp [Nat.mul_mod, h3, hq]

/-- Merge branch: the pair agrees at clock `6 + m`. -/
theorem pair_merge {m q : ℕ} (hq : 0 < q)
    (hV : (9 * 3 ^ m * q) % 4 = 3) :
    shortcutStep^[6 + m] (16 * 2 ^ m * q - 2)
      = shortcutStep^[6 + m] (9 * (16 * 2 ^ m * q - 2) + 2) := by
  obtain ⟨h1, h2⟩ := pair_at hq
  have hclock : ∀ x : ℕ, shortcutStep^[6 + m] x
      = shortcutStep^[2] (shortcutStep^[4 + m] x) := by
    intro x
    rw [show 6 + m = 2 + (4 + m) by omega, Function.iterate_add_apply]
  rw [hclock, hclock, h1, h2]
  exact merge_two_steps hV

/-- Restart branch: the pair at clock `6 + m` is `(9y + 2, y)`,
`y = V / 4`. -/
theorem pair_restart {m q : ℕ} (hq : 0 < q)
    (hV : (9 * 3 ^ m * q) % 4 = 1) :
    shortcutStep^[6 + m] (16 * 2 ^ m * q - 2)
        = 9 * ((9 * 3 ^ m * q) / 4) + 2
      ∧ shortcutStep^[6 + m] (9 * (16 * 2 ^ m * q - 2) + 2)
        = (9 * 3 ^ m * q) / 4 := by
  obtain ⟨h1, h2⟩ := pair_at hq
  have hclock : ∀ x : ℕ, shortcutStep^[6 + m] x
      = shortcutStep^[2] (shortcutStep^[4 + m] x) := by
    intro x
    rw [show 6 + m = 2 + (4 + m) by omega, Function.iterate_add_apply]
  rw [hclock, hclock, h1, h2]
  exact restart_two_steps hV

/-- An owner whose arms simultaneously enter the pair `(x, 9x + 2)`
in either order is `Paid` for every weight in the merge branch. -/
theorem paid_of_enter_merge {W : ℕ → ℕ} {h a m q : ℕ} (hq : 0 < q)
    (hV : (9 * 3 ^ m * q) % 4 = 3)
    (henter :
      (shortcutStep^[a] (parent h) = 16 * 2 ^ m * q - 2
        ∧ shortcutStep^[a] (9 * parent h - 1)
          = 9 * (16 * 2 ^ m * q - 2) + 2)
      ∨ (shortcutStep^[a] (parent h) = 9 * (16 * 2 ^ m * q - 2) + 2
        ∧ shortcutStep^[a] (9 * parent h - 1)
          = 16 * 2 ^ m * q - 2)) :
    Paid W h := by
  have hmerge := pair_merge hq hV
  refine Or.inl ⟨(6 + m) + a, ?_⟩
  have hclock : ∀ z : ℕ, shortcutStep^[(6 + m) + a] z
      = shortcutStep^[6 + m] (shortcutStep^[a] z) :=
    fun z => Function.iterate_add_apply shortcutStep (6 + m) a z
  rw [hclock, hclock]
  rcases henter with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact hmerge
  · rw [h1, h2]
    exact hmerge.symm

/-- `64 * 2^m < 9 * 3^m` for `m ≥ 5` (the expanding branch grows). -/
theorem expanding_growth : ∀ m : ℕ, 5 ≤ m → 64 * 2 ^ m < 9 * 3 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- Optional expansion identity, corrected: for `m ≥ 5`, `V % 4 = 1`,
`y = V / 4`, `M = 2^(m+6)`, `a = 3^(m+2)` and
`H(z) = (a - M) * z + 2a - M / 4` (over `ℤ`), one has `x < y` and
`M * H(y) = a * H(x)`. -/
theorem expansion_identity {m q : ℕ} (hm : 5 ≤ m) (hq : 0 < q)
    (hV : (9 * 3 ^ m * q) % 4 = 1) :
    16 * 2 ^ m * q - 2 < (9 * 3 ^ m * q) / 4
      ∧ (2 ^ (m + 6) : ℤ)
          * ((3 ^ (m + 2) - 2 ^ (m + 6) : ℤ) * ((9 * 3 ^ m * q) / 4 : ℕ)
            + 2 * 3 ^ (m + 2) - 2 ^ (m + 6) / 4)
        = (3 ^ (m + 2) : ℤ)
          * ((3 ^ (m + 2) - 2 ^ (m + 6) : ℤ) * (16 * 2 ^ m * q - 2 : ℕ)
            + 2 * 3 ^ (m + 2) - 2 ^ (m + 6) / 4) := by
  set V := 9 * 3 ^ m * q with hVdef
  set x := 16 * 2 ^ m * q - 2 with hx
  set y := V / 4 with hy
  have h4y : 4 * y + 1 = V := by
    have h := Nat.div_add_mod V 4
    rw [hV] at h
    omega
  have hg := expanding_growth m hm
  constructor
  · set A := 2 ^ m * q with hAdef
    set B := 3 ^ m * q with hBdef
    have h1 : 64 * A < 9 * B := by
      have h := Nat.mul_lt_mul_of_pos_right hg hq
      rwa [show 64 * 2 ^ m * q = 64 * A by ring,
        show 9 * 3 ^ m * q = 9 * B by ring] at h
    have h4y' : 4 * y + 1 = 9 * B := by
      rw [h4y, hVdef]; ring
    have hx' : x = 16 * A - 2 := by
      rw [hx, show (16 : ℕ) * A = 16 * 2 ^ m * q by ring]
    have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · have ha : (3 : ℤ) ^ (m + 2) = 9 * 3 ^ m := by
      rw [pow_add]; norm_num; ring
    have hM : (2 : ℤ) ^ (m + 6) = 64 * 2 ^ m := by
      rw [pow_add]; norm_num; ring
    have hM4 : (2 : ℤ) ^ (m + 6) / 4 = 16 * 2 ^ m := by
      rw [hM, show (64 : ℤ) * 2 ^ m = 4 * (16 * 2 ^ m) by ring]
      exact mul_div_cancel_left₀ _ (by norm_num)
    have h4yZ : (4 : ℤ) * y = 9 * 3 ^ m * q - 1 := by
      have h := h4y
      rw [hVdef] at h
      have h' : (4 : ℤ) * y + 1 = 9 * 3 ^ m * q := by exact_mod_cast h
      linarith
    have hxZ : (x : ℤ) = 16 * 2 ^ m * q - 2 := by
      rw [hx]
      have hA : 1 ≤ 2 ^ m * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have e : 16 * 2 ^ m * q = 16 * (2 ^ m * q) := by ring
      have hpos : 2 ≤ 16 * 2 ^ m * q := by omega
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    rw [hM4, ha, hM, hxZ]
    have key : 4 * ((64 * 2 ^ m : ℤ)
          * ((9 * 3 ^ m - 64 * 2 ^ m) * y + 2 * (9 * 3 ^ m) - 16 * 2 ^ m))
        = 4 * ((9 * 3 ^ m : ℤ)
          * ((9 * 3 ^ m - 64 * 2 ^ m) * (16 * 2 ^ m * q - 2)
            + 2 * (9 * 3 ^ m) - 16 * 2 ^ m)) := by
      linear_combination (64 * 2 ^ m * (9 * 3 ^ m - 64 * 2 ^ m)) * h4yZ
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) key

#print axioms pair_at
#print axioms pair_merge
#print axioms pair_restart
#print axioms paid_of_enter_merge
#print axioms expansion_identity

end CollatzConjecture.OwnerRestartMerge
