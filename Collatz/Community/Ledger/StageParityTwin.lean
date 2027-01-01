import Mathlib

/-!
Stage parity and the OD4 / early-D2 twin factor 2
(lean-39385e44845e, source note n-cb725d8fee).

Coordinates: `e = x + 1`, reverse `D : e ↦ 2e - 1` (so
`D^d : e ↦ 2^d (e - 1) + 1`) and reverse `O : e ↦ 2e / 3` (feasible
when `3 ∣ e`).  This file formalizes exactly the three exact
arithmetic claims of the delegate:

1. Maximal stage: if `3 ∤ e1` then the next `O` after `D^d` is
   feasible (`3 ∣ 2^d (e1 - 1) + 1`) iff `e1 % 3 = 2` and `d` is odd.
   In particular `e1 % 3 = 1` is dead for every `d`.
2. Early-stop-1 stage: if `e1` is even, `3 ∤ e1`, and
   `e' = 3 * e1 / 2`, then `3 ∣ 2^d (e' - 1) + 1` iff `d` is even,
   and at `d = 2` the landing is exactly `3 * (2 * e1 - 1)`.
3. Twin prefixes from `n = 9B - 1` (so `e = 9B`), `B % 9 = 1`:
   `ODDOD` lands at `e = 32B - 5` and `OD^4` lands at
   `e = 3 * (32B - 5)`, with the two `O` steps of `ODDOD` feasible.

Below / Path are NOT claimed here; this is the parity/twin
arithmetic slice only.
-/

namespace StageParityTwin

/-- Reverse D step in `e = x + 1` coordinates. -/
def revD (e : ℕ) : ℕ := 2 * e - 1

/-- Reverse O step in `e = x + 1` coordinates (feasible when `3 ∣ e`). -/
def revO (e : ℕ) : ℕ := 2 * e / 3

/-- `2^d % 3 = 1` for even `d`. -/
theorem pow_two_mod_three_even {d : ℕ} (hd : Even d) : 2 ^ d % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hd
  have h : (2 : ℕ) ^ (k + k) = 4 ^ k :=
    calc (2 : ℕ) ^ (k + k) = 2 ^ k * 2 ^ k := pow_add 2 k k
    _ = (2 * 2) ^ k := (mul_pow 2 2 k).symm
    _ = 4 ^ k := rfl
  have h4 : ∀ m : ℕ, (4 : ℕ) ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  rw [h]
  exact h4 k

/-- `2^d % 3 = 2` for odd `d`. -/
theorem pow_two_mod_three_odd {d : ℕ} (hd : Odd d) : 2 ^ d % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hd
  have h : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
    ring
  have h4 : ∀ m : ℕ, (4 : ℕ) ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  rw [h, Nat.mul_mod, h4 k]

/-- (1) Maximal-stage parity: with `3 ∤ e1`, the landing after `D^d`
admits a next `O` iff `e1 % 3 = 2` and `d` is odd. -/
theorem maximal_stage_parity {e1 d : ℕ} (h3 : ¬ 3 ∣ e1) :
    3 ∣ 2 ^ d * (e1 - 1) + 1 ↔ e1 % 3 = 2 ∧ Odd d := by
  have he1 : 1 ≤ e1 := by
    rcases Nat.eq_zero_or_pos e1 with h | h
    · subst h; exact absurd (dvd_zero 3) h3
    · exact h
  have hmod : e1 % 3 = 1 ∨ e1 % 3 = 2 := by
    have hlt := Nat.mod_lt e1 (by norm_num : 0 < 3)
    have hne : e1 % 3 ≠ 0 := by
      intro h0
      exact h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hpar : Even d ∨ Odd d := Nat.even_or_odd d
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
  rcases hmod with hm | hm <;> rcases hpar with hp | hp
  · -- e1 % 3 = 1, d even: landing % 3 = 1
    rw [pow_two_mod_three_even hp]
    have hsub : (e1 - 1) % 3 = 0 := by omega
    rw [hsub]
    constructor
    · intro h; norm_num at h
    · rintro ⟨h, -⟩; omega
  · -- e1 % 3 = 1, d odd: landing % 3 = 1 (dead for every d)
    rw [pow_two_mod_three_odd hp]
    have hsub : (e1 - 1) % 3 = 0 := by omega
    rw [hsub]
    constructor
    · intro h; norm_num at h
    · rintro ⟨h, -⟩; omega
  · -- e1 % 3 = 2, d even: landing % 3 = 2
    rw [pow_two_mod_three_even hp]
    have hsub : (e1 - 1) % 3 = 1 := by omega
    rw [hsub]
    constructor
    · intro h; norm_num at h
    · rintro ⟨-, hodd⟩
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hodd
      omega
  · -- e1 % 3 = 2, d odd: landing % 3 = 0
    rw [pow_two_mod_three_odd hp]
    have hsub : (e1 - 1) % 3 = 1 := by omega
    rw [hsub]
    constructor
    · intro _; exact ⟨hm, hp⟩
    · intro _; norm_num

/-- Corollary of (1): `e1 % 3 = 1` is dead for every `d` — extra `D`
after a maximal run can never rescue a dead greedy stage. -/
theorem maximal_dead_of_mod_one {e1 d : ℕ} (hm : e1 % 3 = 1) :
    ¬ 3 ∣ 2 ^ d * (e1 - 1) + 1 := by
  intro h
  have h3 : ¬ 3 ∣ e1 := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    omega
  exact absurd ((maximal_stage_parity h3).mp h).1 (by omega)

/-- The early-stop-1 value `3 * e1 / 2` for even `e1`, as `3 * (e1 / 2)`. -/
theorem early_stop_eq {e1 : ℕ} (he : Even e1) :
    3 * e1 / 2 = 3 * (e1 / 2) := by
  obtain ⟨k, rfl⟩ := he
  omega

/-- (2a) Early-stop-1 parity: with `e1` even and `3 ∤ e1`, the landing
after `D^d` from `e' = 3 * e1 / 2` admits a next `O` iff `d` is even. -/
theorem early_stop_parity {e1 d : ℕ} (he : Even e1) (h3 : ¬ 3 ∣ e1) :
    3 ∣ 2 ^ d * (3 * e1 / 2 - 1) + 1 ↔ Even d := by
  obtain ⟨k, hk⟩ := he
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      apply h3
      rw [hk, h]
      exact dvd_zero 3
    · exact h
  have hval : 3 * e1 / 2 = 3 * k := by
    rw [hk]
    omega
  rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
  have hsub : (3 * k - 1) % 3 = 2 := by omega
  rw [hsub]
  rcases Nat.even_or_odd d with hp | hp
  · rw [pow_two_mod_three_even hp]
    constructor
    · intro _; exact hp
    · intro _; norm_num
  · rw [pow_two_mod_three_odd hp]
    constructor
    · intro h; norm_num at h
    · intro hEven
      obtain ⟨a, ha⟩ := hEven
      obtain ⟨b, hb⟩ := hp
      omega

/-- (2b) Early-stop-1 plus `D^2` lands exactly at `3 * (2 * e1 - 1)`:
the factor-2 twin of the maximal `D^1` landing, with a `3`-factor. -/
theorem early_stop_d2 {e1 : ℕ} (he : Even e1) (h3 : ¬ 3 ∣ e1) :
    2 ^ 2 * (3 * e1 / 2 - 1) + 1 = 3 * (2 * e1 - 1) := by
  obtain ⟨k, hk⟩ := he
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      apply h3
      rw [hk, h]
      exact dvd_zero 3
    · exact h
  have hval : 3 * e1 / 2 = 3 * k := by
    rw [hk]
    omega
  rw [hval, hk]
  omega

/-- Start coordinate: `n = 9B - 1` gives `e = n + 1 = 9B` (for `B ≥ 1`,
which follows from `B % 9 = 1`). -/
theorem start_coord {B : ℕ} (hB : B % 9 = 1) : 9 * B - 1 + 1 = 9 * B := by
  have : 1 ≤ B := by omega
  omega

/-- (3a) `ODDOD` from `e = 9B` lands at `e = 32B - 5`, and both `O`
steps are feasible (`3 ∣` the input at each `O`). -/
theorem oddod_landing {B : ℕ} (hB : B % 9 = 1) :
    3 ∣ 9 * B ∧
    3 ∣ revD (revD (revO (9 * B))) ∧
    revD (revO (revD (revD (revO (9 * B))))) = 32 * B - 5 := by
  have hB1 : 1 ≤ B := by omega
  have step1 : revO (9 * B) = 6 * B := by
    simp only [revO]
    omega
  have step2 : revD (revD (revO (9 * B))) = 24 * B - 3 := by
    rw [step1]
    simp only [revD]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [step2]
    omega
  · have step3 : revO (revD (revD (revO (9 * B)))) = 16 * B - 2 := by
      rw [step2]
      simp only [revO]
      omega
    rw [step3]
    simp only [revD]
    omega

/-- (3b) `OD^4` from `e = 9B` lands at `e = 3 * (32B - 5)`: exactly
the factor-3 twin of the `ODDOD` landing. -/
theorem od4_landing {B : ℕ} (hB : B % 9 = 1) :
    revD (revD (revD (revD (revO (9 * B))))) = 3 * (32 * B - 5) := by
  have hB1 : 1 ≤ B := by omega
  have step1 : revO (9 * B) = 6 * B := by
    simp only [revO]
    omega
  rw [step1]
  simp only [revD]
  omega


/-- General early-stop parity (any stop with `3 ∣ e'`, e.g. early-stop
`s ≥ 1` in n-cb725d8fee): the landing after `D^d` admits a next `O`
iff `d` is even.  Subsumes the parity half of (2). -/
theorem early_stop_general_parity {e' d : ℕ} (h3 : 3 ∣ e') (he : 1 ≤ e') :
    3 ∣ 2 ^ d * (e' - 1) + 1 ↔ Even d := by
  have hsub : (e' - 1) % 3 = 2 := by
    obtain ⟨c, hc⟩ := h3
    omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hsub]
  rcases Nat.even_or_odd d with hp | hp
  · rw [pow_two_mod_three_even hp]
    constructor
    · intro _; exact hp
    · intro _; norm_num
  · rw [pow_two_mod_three_odd hp]
    constructor
    · intro h; norm_num at h
    · intro hEven
      obtain ⟨a, ha⟩ := hEven
      obtain ⟨b, hb⟩ := hp
      omega

/-- The `D^d` closed form: iterating `revD` `d` times from `e ≥ 1`
lands at `2^d * (e - 1) + 1`, tying the parity statements above to
the actual reverse-D iteration. -/
theorem revD_iterate {e : ℕ} (he : 1 ≤ e) (d : ℕ) :
    revD^[d] e = 2 ^ d * (e - 1) + 1 := by
  induction d with
  | zero =>
    show e = 2 ^ 0 * (e - 1) + 1
    simp only [pow_zero, one_mul]
    omega
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    show revD (2 ^ d * (e - 1) + 1) = 2 ^ d * 2 * (e - 1) + 1
    simp only [revD]
    have hring : 2 ^ d * 2 * (e - 1) = 2 * (2 ^ d * (e - 1)) := by ring
    rw [hring]
    omega

end StageParityTwin
