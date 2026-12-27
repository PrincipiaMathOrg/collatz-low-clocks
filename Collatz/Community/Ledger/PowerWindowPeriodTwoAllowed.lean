import Collatz.Community.Ledger.PowerWindowPeriodTwoLift

/-!
# Power-window period-two lift: `PowerRayTable.Allowed` and inductive collapse

Formalizes finding `n-06a18ae2f0` on top of `PowerWindowPeriodTwoLift.lean`:
for `d j t = 7570 + 9 * 2^j * (2*t+1)`, the period-two downward lift
`d j t ↦ d (j - 2) (3 * t + 1)` satisfies:
1. Strict descent `d (j - 2) (3 * t + 1) < d j t` (hence price `< factor * d j t`
   for every `factor ≥ 1`, for all `j ≥ 2`).
2. Address `d (j - 2) (3 * t + 1) % (9 * 2^(j - 1)) = 7570 + 9 * 2^(j - 2)`
   for all `j ≥ 12`.
3. All five residue exclusions of `Collatz.Ledger.PowerRayTable.Allowed` for every
   `x` with `x % 2^32 = 7570`, hence for `d (j - 2) (3 * t + 1)` at every `j ≥ 34`.
4. Combined `Allowed` + `Comparison` transfer for every `j ≥ 87`, and strong step-2
   induction collapsing `Comparison P (d j t)` for all `j ≥ 85` to the two base
   levels `j = 85` and `j = 86`.

Note: `Spec`, `Allowed`, and `Comparison` mirror `Collatz.Ledger.PowerRayTable` and
`Collatz.Ledger.PowerHalfTable` verbatim, without importing `Collatz.Ledger.PowerRayTable`
(which clashes with `Collatz.Community.Ledger.PowerHalfTable` inside `Collatz.Community`).
The finite comparisons at levels `10..86` (except landed levels 11–13) remain open;
nothing here proves `StepOnS`, `noDivergentOrbit`, or `noNontrivialCycle`.
-/

namespace CollatzConjecture
namespace PowerWindowPeriodTwoAllowed

open PowerWindowPeriodTwoLift (d)

/-- Shortcut comparison predicate matching `PowerHalfTable.Comparison`. -/
abbrev Comparison (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

/-- Ray table specification matching `PowerRayTable.Spec`. -/
structure Spec where
  clock : ℕ
  modulus : ℕ
  target : ℕ
  factor : ℕ

/-- Address, price, and five residue exclusions matching `PowerRayTable.Allowed`. -/
def Allowed (s : Spec) (v d' : ℕ) : Prop :=
  d' % s.modulus = s.target ∧
  d' < s.factor * v ∧
  d' % 147456 ≠ 65170 ∧
  d' % 21134460321792 ≠ 5889309568786 ∧
  d' % 95105071448064 ≠ 94535906117266 ∧
  d' % 427972821516288 ≠ 425411577527698 ∧
  d' % 760840571584512 ≠ 756287248938130

/-- Canonical `PowerRayTable.Spec` for the level-`j` lift calling the open class
at level `j - 2`. -/
def levelSpec (j clock factor : ℕ) : Spec where
  clock := clock
  modulus := 9 * 2 ^ (j - 1)
  target := 7570 + 9 * 2 ^ (j - 2)
  factor := factor

/-- Strict descent of the period-two lift: `d (j - 2) (3 * t + 1) < d j t` for all `j ≥ 2`. -/
theorem lift_lt {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    d (j - 2) (3 * t + 1) < d j t := by
  have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
    have h1 : j = (j - 2) + 2 := by omega
    conv_lhs => rw [h1, pow_add]
    ring
  have hpos : 0 < 2 ^ (j - 2) := Nat.pos_of_ne_zero (by positivity)
  unfold d
  rw [hpow]
  nlinarith

/-- Price bound of the period-two lift for any factor `≥ 1`. -/
theorem lift_price {j factor : ℕ} (hj : 2 ≤ j) (hfac : 1 ≤ factor) (t : ℕ) :
    d (j - 2) (3 * t + 1) < factor * d j t := by
  have hlt := lift_lt hj t
  have hle : d j t ≤ factor * d j t := Nat.le_mul_of_pos_left (d j t) (by omega)
  exact lt_of_lt_of_le hlt hle

/-- Address check: `d (j - 2) (3 * t + 1)` lands in the open class of level `j - 2`
for every `j ≥ 12`. -/
theorem lift_address {j : ℕ} (hj : 12 ≤ j) (t : ℕ) :
    d (j - 2) (3 * t + 1) % (9 * 2 ^ (j - 1)) = 7570 + 9 * 2 ^ (j - 2) := by
  have hpow : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
    have h1 : j - 1 = (j - 2) + 1 := by omega
    rw [h1, pow_succ]
    ring
  have hrew : d (j - 2) (3 * t + 1) =
      (7570 + 9 * 2 ^ (j - 2)) + (9 * 2 ^ (j - 1)) * (3 * t + 1) := by
    unfold d
    rw [hpow]
    ring
  have h2pow : 2 ^ 10 ≤ 2 ^ (j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : 7570 + 9 * 2 ^ (j - 2) < 9 * 2 ^ (j - 1) := by
    rw [hpow]
    omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Every `d j t` with `j ≥ 32` is congruent to `7570` modulo `2^32`. -/
theorem d_mod_two32 {j : ℕ} (hj : 32 ≤ j) (t : ℕ) :
    d j t % 2 ^ 32 = 7570 := by
  have hpow : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by
    have h1 : j = 32 + (j - 32) := by omega
    conv_lhs => rw [h1, pow_add]
  have hrew : d j t = 7570 + 2 ^ 32 * (9 * 2 ^ (j - 32) * (2 * t + 1)) := by
    unfold d
    rw [hpow]
    ring
  rw [hrew, Nat.add_mul_mod_self_left]
  norm_num

private theorem mod_ne_of_two32 {x M r k : ℕ}
    (hk32 : k ∣ 2 ^ 32) (hkM : k ∣ M) (hx : x % 2 ^ 32 = 7570)
    (hne : 7570 % k ≠ r % k) :
    x % M ≠ r := by
  intro h
  have h1 : (x % 2 ^ 32) % k = x % k := Nat.mod_mod_of_dvd x hk32
  have h2 : (x % M) % k = x % k := Nat.mod_mod_of_dvd x hkM
  rw [hx] at h1
  rw [h] at h2
  exact hne (h1.trans h2.symm)

/-- Every `x ≡ 7570 (mod 2^32)` avoids all five excluded residues of `PowerRayTable.Allowed`. -/
theorem avoids_five_of_mod_two32 {x : ℕ} (hx : x % 2 ^ 32 = 7570) :
    x % 147456 ≠ 65170 ∧
    x % 21134460321792 ≠ 5889309568786 ∧
    x % 95105071448064 ≠ 94535906117266 ∧
    x % 427972821516288 ≠ 425411577527698 ∧
    x % 760840571584512 ≠ 756287248938130 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mod_ne_of_two32 (k := 16384) (by norm_num) (by norm_num) hx (by norm_num)
  · exact mod_ne_of_two32 (k := 1073741824) (by norm_num) (by norm_num) hx (by norm_num)
  · exact mod_ne_of_two32 (k := 536870912) (by norm_num) (by norm_num) hx (by norm_num)
  · exact mod_ne_of_two32 (k := 268435456) (by norm_num) (by norm_num) hx (by norm_num)
  · exact mod_ne_of_two32 (k := 4294967296) (by norm_num) (by norm_num) hx (by norm_num)

/-- For every `j ≥ 34` (in particular every `j ≥ 87`) and `factor ≥ 1`,
the period-two lift passes all address, price, and exclusion checks of `PowerRayTable.Allowed`. -/
theorem lift_allowed {j clock factor : ℕ} (hj : 34 ≤ j) (hfac : 1 ≤ factor) (t : ℕ) :
    Allowed (levelSpec j clock factor) (d j t) (d (j - 2) (3 * t + 1)) := by
  have h32 : d (j - 2) (3 * t + 1) % 2 ^ 32 = 7570 := d_mod_two32 (by omega) (3 * t + 1)
  obtain ⟨e1, e2, e3, e4, e5⟩ := avoids_five_of_mod_two32 h32
  exact ⟨lift_address (by omega) t, lift_price (by omega) hfac t, e1, e2, e3, e4, e5⟩

/-- Combined period-two lift step for `j ≥ 87`: both `PowerRayTable.Allowed` and
the `Comparison` equivalence hold for every shortcut-invariant predicate `P`. -/
theorem lift_step_ge_87 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {j clock factor : ℕ} (hj : 87 ≤ j) (hfac : 1 ≤ factor) (t : ℕ) :
    Allowed (levelSpec j clock factor) (d j t) (d (j - 2) (3 * t + 1)) ∧
      (Comparison P (d j t) ↔ Comparison P (d (j - 2) (3 * t + 1))) :=
  ⟨lift_allowed (by omega) hfac t, PowerWindowPeriodTwoLift.label_lift hP hj t⟩

/-- Strong step-2 induction: if `Comparison P` holds at levels 85 and 86 for all `t`,
then it holds at every level `j ≥ 85` and every `t`. -/
theorem comparison_ge_85 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (h85 : ∀ t, Comparison P (d 85 t))
    (h86 : ∀ t, Comparison P (d 86 t))
    {j : ℕ} (hj : 85 ≤ j) (t : ℕ) :
    Comparison P (d j t) := by
  revert hj t
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj t
    by_cases h87 : 87 ≤ j
    · have hprev : Comparison P (d (j - 2) (3 * t + 1)) :=
        ih (j - 2) (by omega) (by omega) (3 * t + 1)
      exact (PowerWindowPeriodTwoLift.label_lift hP h87 t).mpr hprev
    · have hcases : j = 85 ∨ j = 86 := by omega
      rcases hcases with rfl | rfl
      · exact h85 t
      · exact h86 t

end PowerWindowPeriodTwoAllowed
end CollatzConjecture
