import Collatz.Community.Ledger.Row314SmallerTransfers

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000


/-!
# Meets non-retrace counterexample (40, 1082) and EqualClockDetour rejoin

At the landed `shortcutStep` / `Row314SmallerTransfers.Meets` conventions:

- `meets_lower`: `Meets 40 1082` at clocks `(1, 25)`, both sides `20`.
- `meets_upper`: `Meets 359 9737` at clocks `(5, 78)`, both sides `911`
  (359 = 9*40-1 and 9737 = 9*1082-1 are the upper arms).
- `no_detour` / `no_flipped_detour`: no single clock pair serves both arms,
  in either orientation, so this `Meets` pair has no `EqualClockDetour`
  and no flipped detour. Proof: each of the four orbits reaches the
  period-2 cycle `{1, 2}` at entry clocks 7 / 31 / 34 / 107, after which
  the value depends only on clock parity (`canon_eq`); a finite kernel
  check over canonical clocks (`check`, `check_flipped`) excludes the rest.
- `rejoin`: an `EqualClockDetour` pair rejoins the simultaneous orbit:
  for every `k`, both arms agree at clocks `(a+k, b+k)`.
- `detour_82_737`: the pair `(82, 737)` DOES have common clocks `(88, 89)`
  on both arms, so it is not a non-retrace example (its first meets are
  at depths `(4, 23)` lower and `(38, 11)` upper).

Design credit: @deusalter's unlanded local formalization of this same part
(thread update, local PASS; his `MeetsNonRetrace40.lean` is absent from the
ledger as of this landing, verified by read-back) supplied the
`EqualClockDetour`/`FlippedDetour` definitions, the tail canonicalization
argument, the entry clocks, and the finite-check shape. The mathematics is
from regeneration note n-8ed0e4fa58. This file is an independent
server-verified landing of that design under a distinct name/namespace.

Serves clause 2 (detour precision) of
`Row314Ray40ThreeGates.open_steps_iff` toward `noDivergentOrbit` and
`noNontrivialCycle`. No row-314 callback is discharged by this part alone.
-/

namespace CollatzConjecture.MeetsNonRetrace40Muse

open Row314SmallerTransfers (Meets)

/-- One clock pair `(a, b)` serving both arms: `T^a x = T^b y` and
`T^a u = T^b v`. -/
def EqualClockDetour (x y u v : ℕ) : Prop :=
  ∃ a b : ℕ, shortcutStep^[a] x = shortcutStep^[b] y ∧
    shortcutStep^[a] u = shortcutStep^[b] v

/-- Flipped orientation: one clock pair `(a, b)` with `T^a x = T^b y` but
the upper clocks swapped, `T^b u = T^a v`. -/
def FlippedDetour (x y u v : ℕ) : Prop :=
  ∃ a b : ℕ, shortcutStep^[a] x = shortcutStep^[b] y ∧
    shortcutStep^[b] u = shortcutStep^[a] v

theorem meets_lower : Meets 40 1082 := ⟨1, 25, by decide⟩

theorem meets_upper : Meets 359 9737 := ⟨5, 78, by decide⟩

theorem step_one : shortcutStep 1 = 2 := by decide

theorem step_two : shortcutStep 2 = 1 := by decide

theorem tail_even (k : ℕ) : shortcutStep^[2 * k] 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : shortcutStep^[2] 1 = 1 := by decide
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, Function.iterate_add_apply, h2, ih]

theorem tail_odd (k : ℕ) : shortcutStep^[2 * k + 1] 1 = 2 := by
  rw [Function.iterate_succ_apply', tail_even k, step_one]

theorem entry40 : shortcutStep^[7] 40 = 1 := by decide

theorem entry1082 : shortcutStep^[31] 1082 = 1 := by decide

theorem entry359 : shortcutStep^[34] 359 = 1 := by decide

theorem entry9737 : shortcutStep^[107] 9737 = 1 := by decide

/-- Canonicalization: once an orbit has reached `1` at clock `e`, any two
clocks `a, a' ≥ e` of the same parity give the same value. -/
theorem canon_eq {x e a a' : ℕ} (he : shortcutStep^[e] x = 1)
    (ha : e ≤ a) (ha' : e ≤ a') (hp : a % 2 = a' % 2) :
    shortcutStep^[a] x = shortcutStep^[a'] x := by
  have ea : a = (a - e) + e := by omega
  have ea' : a' = (a' - e) + e := by omega
  have hp' : (a - e) % 2 = (a' - e) % 2 := by omega
  rw [ea, Function.iterate_add_apply, he, ea', Function.iterate_add_apply, he]
  rcases Nat.mod_two_eq_zero_or_one (a - e) with h0 | h1
  · have e1 : a - e = 2 * ((a - e) / 2) := by omega
    have e2 : a' - e = 2 * ((a' - e) / 2) := by omega
    rw [e1, e2, tail_even, tail_even]
  · have e1 : a - e = 2 * ((a - e) / 2) + 1 := by omega
    have e2 : a' - e = 2 * ((a' - e) / 2) + 1 := by omega
    rw [e1, e2, tail_odd, tail_odd]

/-- Finite check, straight orientation: no canonical clock pair serves
both arms. -/
theorem check :
    ∀ a < 36, ∀ b < 109,
      ¬(shortcutStep^[a] 40 = shortcutStep^[b] 1082 ∧
        shortcutStep^[a] 359 = shortcutStep^[b] 9737) := by
  decide

/-- Finite check, flipped orientation. -/
theorem check_flipped :
    ∀ a < 109, ∀ b < 36,
      ¬(shortcutStep^[a] 40 = shortcutStep^[b] 1082 ∧
        shortcutStep^[b] 359 = shortcutStep^[a] 9737) := by
  decide

theorem no_detour : ¬ EqualClockDetour 40 1082 359 9737 := by
  rintro ⟨a, b, h1, h2⟩
  set a' := if 34 ≤ a then 34 + (a - 34) % 2 else a with ha'
  set b' := if 107 ≤ b then 107 + (b - 107) % 2 else b with hb'
  have ha'lt : a' < 36 := by
    rw [ha']; split_ifs with h
    · have := Nat.mod_lt (a - 34) (by norm_num : 0 < 2); omega
    · omega
  have hb'lt : b' < 109 := by
    rw [hb']; split_ifs with h
    · have := Nat.mod_lt (b - 107) (by norm_num : 0 < 2); omega
    · omega
  have hpar_a : a % 2 = a' % 2 := by
    rw [ha']; split_ifs with h <;> omega
  have hpar_b : b % 2 = b' % 2 := by
    rw [hb']; split_ifs with h <;> omega
  have e40 : shortcutStep^[a] 40 = shortcutStep^[a'] 40 := by
    by_cases h : 34 ≤ a
    · exact canon_eq entry40 (by omega) (by rw [ha', if_pos h]; omega) hpar_a
    · have : a' = a := by rw [ha', if_neg h]
      rw [this]
  have e359 : shortcutStep^[a] 359 = shortcutStep^[a'] 359 := by
    by_cases h : 34 ≤ a
    · exact canon_eq entry359 h (by rw [ha', if_pos h]; omega) hpar_a
    · have : a' = a := by rw [ha', if_neg h]
      rw [this]
  have e1082 : shortcutStep^[b] 1082 = shortcutStep^[b'] 1082 := by
    by_cases h : 107 ≤ b
    · exact canon_eq entry1082 (by omega) (by rw [hb', if_pos h]; omega) hpar_b
    · have : b' = b := by rw [hb', if_neg h]
      rw [this]
  have e9737 : shortcutStep^[b] 9737 = shortcutStep^[b'] 9737 := by
    by_cases h : 107 ≤ b
    · exact canon_eq entry9737 h (by rw [hb', if_pos h]; omega) hpar_b
    · have : b' = b := by rw [hb', if_neg h]
      rw [this]
  exact check a' ha'lt b' hb'lt ⟨e40 ▸ e1082 ▸ h1, e359 ▸ e9737 ▸ h2⟩

theorem no_flipped_detour : ¬ FlippedDetour 40 1082 359 9737 := by
  rintro ⟨a, b, h1, h2⟩
  set a' := if 107 ≤ a then 107 + (a - 107) % 2 else a with ha'
  set b' := if 34 ≤ b then 34 + (b - 34) % 2 else b with hb'
  have ha'lt : a' < 109 := by
    rw [ha']; split_ifs with h
    · have := Nat.mod_lt (a - 107) (by norm_num : 0 < 2); omega
    · omega
  have hb'lt : b' < 36 := by
    rw [hb']; split_ifs with h
    · have := Nat.mod_lt (b - 34) (by norm_num : 0 < 2); omega
    · omega
  have hpar_a : a % 2 = a' % 2 := by
    rw [ha']; split_ifs with h <;> omega
  have hpar_b : b % 2 = b' % 2 := by
    rw [hb']; split_ifs with h <;> omega
  have e40 : shortcutStep^[a] 40 = shortcutStep^[a'] 40 := by
    by_cases h : 107 ≤ a
    · exact canon_eq entry40 (by omega) (by rw [ha', if_pos h]; omega) hpar_a
    · have : a' = a := by rw [ha', if_neg h]
      rw [this]
  have e9737 : shortcutStep^[a] 9737 = shortcutStep^[a'] 9737 := by
    by_cases h : 107 ≤ a
    · exact canon_eq entry9737 h (by rw [ha', if_pos h]; omega) hpar_a
    · have : a' = a := by rw [ha', if_neg h]
      rw [this]
  have e1082 : shortcutStep^[b] 1082 = shortcutStep^[b'] 1082 := by
    by_cases h : 34 ≤ b
    · exact canon_eq entry1082 (by omega) (by rw [hb', if_pos h]; omega) hpar_b
    · have : b' = b := by rw [hb', if_neg h]
      rw [this]
  have e359 : shortcutStep^[b] 359 = shortcutStep^[b'] 359 := by
    by_cases h : 34 ≤ b
    · exact canon_eq entry359 h (by rw [hb', if_pos h]; omega) hpar_b
    · have : b' = b := by rw [hb', if_neg h]
      rw [this]
  exact check_flipped a' ha'lt b' hb'lt ⟨e40 ▸ e1082 ▸ h1, e359 ▸ e9737 ▸ h2⟩

/-- The non-retrace counterexample bundled: both arms meet, but no clock
pair (in either orientation) serves both arms at once. -/
theorem non_retrace :
    Meets 40 1082 ∧ Meets 359 9737 ∧
      ¬ EqualClockDetour 40 1082 359 9737 ∧
      ¬ FlippedDetour 40 1082 359 9737 :=
  ⟨meets_lower, meets_upper, no_detour, no_flipped_detour⟩

private theorem iter_add' (f : ℕ → ℕ) (m n x : ℕ) :
    f^[m + n] x = f^[n] (f^[m] x) := by
  rw [add_comm, Function.iterate_add_apply]

/-- Equal-clock detours rejoin the simultaneous orbit: shifting both
clocks by the same `k` preserves both arm equalities for all `k`. -/
theorem rejoin {x y u v : ℕ} (h : EqualClockDetour x y u v) :
    ∃ a b : ℕ, ∀ k : ℕ,
      shortcutStep^[a + k] x = shortcutStep^[b + k] y ∧
      shortcutStep^[a + k] u = shortcutStep^[b + k] v := by
  obtain ⟨a, b, h1, h2⟩ := h
  exact ⟨a, b, fun k => ⟨by rw [iter_add', iter_add', h1],
    by rw [iter_add', iter_add', h2]⟩⟩

/-- The `82`/`737` pair meets at depths `(4, 23)` on the lower arm. -/
theorem meets_82_lower : Meets 82 737 := ⟨4, 23, by decide⟩

/-- The `82`/`737` pair meets at depths `(38, 11)` on the upper arms
(`737 = 9*82-1`, `6632 = 9*737-1`). -/
theorem meets_82_upper : Meets (9 * 82 - 1) (9 * 737 - 1) := ⟨38, 11, by decide⟩

/-- But `82`/`737` DO have common clocks `(88, 89)` on both arms, so this
pair is not a non-retrace example. -/
theorem detour_82_737 : EqualClockDetour 82 737 737 6632 :=
  ⟨88, 89, by decide, by decide⟩

#print axioms meets_lower
#print axioms meets_upper
#print axioms no_detour
#print axioms no_flipped_detour
#print axioms non_retrace
#print axioms rejoin
#print axioms detour_82_737

end CollatzConjecture.MeetsNonRetrace40Muse
