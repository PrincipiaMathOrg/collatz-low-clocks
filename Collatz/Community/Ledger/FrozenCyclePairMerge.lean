import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

/-
2-step frozen-cycle pair merge forces `v = -1` (lean-a375ff86e095).

Verification/formalization of jackrichardson's n-f4398cf9b2 §2, building on
DreamingOfClouds' two-phase `-1` lemma (n-62f79f77bd); not a new mechanism,
and no callback is discharged.

Plain statement.  For the shortcut map `T` on integers and a frozen pair
`X = v + c`, `Y = v + 3c` with `c` odd (in the application
`c = 3^K * s`, `s` odd, and `v` a cycle value):

* one step never identifies the pair: `T X ≠ T Y` for every `v`;
* a two-step identification `T (T X) = T (T Y)` whose odd-step counts
  differ by one in `X`'s favour -- formalized pointwise as
  `Odd (T X) ∧ ¬ Odd (T Y)`, which is exactly the count gap since `X, Y`
  have the same first parity -- forces `v = -1` and `Odd ((c - 1) / 2)`;
* conversely at `v = -1` the two-step identification with the count gap
  holds iff `Odd ((c - 1) / 2)`, i.e. iff `c ≡ 3 [ZMOD 4]`, i.e. for
  `c = 3^K * s` iff `s ≡ (-1)^(K+1) [ZMOD 4]` (the phase condition);
* general word-pair equation: length-`j` affine word maps
  `x ↦ (3^o * x + C_X) / 2^j` and `x ↦ (3^(o-1) * x + C_Y) / 2^j`
  identify the pair `(v + c, v + 3c)` iff `2 * 3^(o-1) * v = C_Y - C_X`,
  independently of `c` and `j`.

Explicit remaining links: identification of this abstract pair with the
actual line-nine pool forms / NEVER set, isolation of the other tabulated
points, NEVER finiteness, and composition toward `Remaining` /
`noDivergentOrbit` / `noNontrivialCycle`.  Neither callback is discharged.
-/

namespace FrozenCyclePairMerge

/-- Shortcut Collatz map on integers. -/
def T (x : ℤ) : ℤ := if Odd x then (3 * x + 1) / 2 else x / 2

theorem T_of_odd {x : ℤ} (hx : Odd x) : T x = (3 * x + 1) / 2 := by simp [T, hx]

theorem T_of_even {x : ℤ} (hx : Even x) : T x = x / 2 := by
  simp [T, Int.not_odd_iff_even.mpr hx]

theorem two_mul_T_of_odd {x : ℤ} (hx : Odd x) : 2 * T x = 3 * x + 1 := by
  rw [T_of_odd hx]; obtain ⟨k, hk⟩ := hx; omega

theorem two_mul_T_of_even {x : ℤ} (hx : Even x) : 2 * T x = x := by
  rw [T_of_even hx]; obtain ⟨k, hk⟩ := hx; omega

/-- `X = v + c` and `Y = v + 3c` have the same parity when `c` is odd. -/
theorem odd_pair_iff {v c : ℤ} (hc : Odd c) :
    Odd (v + c) ↔ Odd (v + 3 * c) := by
  obtain ⟨k, hk⟩ := hc
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m + 2 * k + 1, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨m - 2 * k - 1, by omega⟩

/-- One step never identifies a frozen pair, for any centre `v`. -/
theorem one_step_ne {v c : ℤ} (hc : Odd c) :
    T (v + c) ≠ T (v + 3 * c) := by
  have hc0 : c ≠ 0 := by
    rintro rfl; exact absurd hc (by decide)
  by_cases hx : Odd (v + c)
  · have hy : Odd (v + 3 * c) := (odd_pair_iff hc).mp hx
    intro h
    have h1 := two_mul_T_of_odd hx
    have h2 := two_mul_T_of_odd hy
    omega
  · have hx' : Even (v + c) := Int.not_odd_iff_even.mp hx
    have hy' : Even (v + 3 * c) := by
      rw [← Int.not_odd_iff_even]
      exact fun hy => hx ((odd_pair_iff hc).mpr hy)
    intro h
    have h1 := two_mul_T_of_even hx'
    have h2 := two_mul_T_of_even hy'
    omega

/-- Two-step identification with the odd-count gap (pointwise form:
`Odd (T X) ∧ ¬ Odd (T Y)`, equivalent to `o_X = o_Y + 1` since the first
parities agree) forces `v = -1` and the phase `Odd ((c - 1) / 2)`. -/
theorem two_step_forces {v c : ℤ} (hc : Odd c)
    (hmerge : T (T (v + c)) = T (T (v + 3 * c)))
    (hgapX : Odd (T (v + c))) (hgapY : ¬ Odd (T (v + 3 * c))) :
    v = -1 ∧ Odd ((c - 1) / 2) := by
  have hy' : Even (T (v + 3 * c)) := Int.not_odd_iff_even.mp hgapY
  have h1 := two_mul_T_of_odd hgapX
  have h2 := two_mul_T_of_even hy'
  by_cases hx : Odd (v + c)
  · -- Both odd first: merge would give `9v + 9c + 5 = 3v + 9c + 1`,
    -- i.e. `6v = -4`, impossible over the integers.
    have hy : Odd (v + 3 * c) := (odd_pair_iff hc).mp hx
    have e1 := two_mul_T_of_odd hx
    have e2 := two_mul_T_of_odd hy
    omega
  · -- Both even first: merge gives `3(v + c) + 2 = v + 3c`, i.e. `v = -1`.
    have hx' : Even (v + c) := Int.not_odd_iff_even.mp hx
    have hy'' : Even (v + 3 * c) := by
      rw [← Int.not_odd_iff_even]
      exact fun hy => hx ((odd_pair_iff hc).mpr hy)
    have e1 := two_mul_T_of_even hx'
    have e2 := two_mul_T_of_even hy''
    have hv : v = -1 := by omega
    refine ⟨hv, ?_⟩
    have : T (v + c) = (c - 1) / 2 := by rw [T_of_even hx']; omega
    rwa [this] at hgapX

/-- Converse at `v = -1`: the two-step identification with the odd-count
gap holds iff the phase `Odd ((c - 1) / 2)` holds. -/
theorem two_step_at_neg_one_iff {c : ℤ} (hc : Odd c) :
    (T (T (-1 + c)) = T (T (-1 + 3 * c)) ∧ Odd (T (-1 + c)) ∧
      ¬ Odd (T (-1 + 3 * c))) ↔ Odd ((c - 1) / 2) := by
  obtain ⟨k, hk⟩ := hc
  have hX : T (-1 + c) = k := by
    rw [T_of_even ⟨k, by omega⟩]; omega
  have hY : T (-1 + 3 * c) = 3 * k + 1 := by
    rw [T_of_even ⟨3 * k + 1, by omega⟩]; omega
  have hphase : (c - 1) / 2 = k := by omega
  rw [hX, hY, hphase]
  constructor
  · rintro ⟨-, hodd, -⟩; exact hodd
  · intro hodd
    have heven : Even (3 * k + 1) := by
      obtain ⟨m, hm⟩ := hodd; exact ⟨3 * m + 2, by omega⟩
    refine ⟨?_, hodd, Int.not_odd_iff_even.mpr heven⟩
    rw [T_of_odd hodd, T_of_even heven]

/-- Phase in congruence form: `Odd ((c - 1) / 2) ↔ c ≡ 3 [ZMOD 4]`
for odd `c`. -/
theorem phase_iff_modEq {c : ℤ} (hc : Odd c) :
    Odd ((c - 1) / 2) ↔ c ≡ 3 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := hc
  have hphase : (c - 1) / 2 = k := by omega
  rw [hphase, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨-m, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨-m, by omega⟩

/-- Phase for `c = 3^K * s` with `s` odd:
`s ≡ (-1)^(K+1) [ZMOD 4]`. -/
theorem phase_iff_s {K : ℕ} {s : ℤ} (hs : Odd s) :
    Odd ((3 ^ K * s - 1) / 2) ↔ s ≡ (-1) ^ (K + 1) [ZMOD 4] := by
  have hc : Odd (3 ^ K * s) := Odd.mul (by
    induction K with
    | zero => exact ⟨0, rfl⟩
    | succ K ih => rw [pow_succ]; exact Odd.mul ih ⟨1, rfl⟩) hs
  rw [phase_iff_modEq hc]
  have h3 : (3 : ℤ) ^ K ≡ (-1) ^ K [ZMOD 4] := by
    have h : (3 : ℤ) ≡ -1 [ZMOD 4] := by decide
    exact h.pow K
  constructor
  · intro h
    -- Multiply `3^K * s ≡ 3` by `(-1)^K` (its own inverse mod 4).
    have hmul := h.mul_left ((-1) ^ K)
    have hsq : ((-1 : ℤ) ^ K) * ((-1) ^ K) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hleft : (-1) ^ K * (3 ^ K * s) ≡ s [ZMOD 4] := by
      calc (-1) ^ K * (3 ^ K * s) = ((-1) ^ K * 3 ^ K) * s := by ring
        _ ≡ ((-1) ^ K * (-1) ^ K) * s [ZMOD 4] :=
            Int.ModEq.mul_right s (h3.mul_left _)
        _ = s := by rw [hsq, one_mul]
    have hright : (-1) ^ K * 3 ≡ (-1) ^ (K + 1) [ZMOD 4] := by
      have : (-1 : ℤ) ^ K * 3 ≡ (-1) ^ K * (-1) [ZMOD 4] :=
        Int.ModEq.mul_left _ (by decide)
      rw [pow_succ]
      exact this
    exact hleft.symm.trans (hmul.trans hright)
  · intro h
    calc 3 ^ K * s ≡ (-1) ^ K * (-1) ^ (K + 1) [ZMOD 4] :=
          h3.mul h
      _ = 3 - 4 := by
          rw [pow_succ, ← mul_assoc, show ((-1 : ℤ) ^ K) * ((-1) ^ K) = 1 from by
            rw [← pow_add, ← two_mul, pow_mul]; simp]
          ring
      _ ≡ 3 [ZMOD 4] := by decide

/-- Affine word map of length `j` with odd count `o` and constant `C`. -/
def wordEval (o j : ℕ) (C x : ℚ) : ℚ := (3 ^ o * x + C) / 2 ^ j

/-- General word-pair equation: words of equal length `j` with odd counts
`o` and `o - 1` identify the frozen pair `(v + c, v + 3c)` iff
`2 * 3^(o-1) * v = C_Y - C_X`, independently of `c` and `j`. -/
theorem word_pair_iff {o j : ℕ} (ho : 1 ≤ o) {CX CY v c : ℚ} :
    wordEval o j CX (v + c) = wordEval (o - 1) j CY (v + 3 * c) ↔
      2 * 3 ^ (o - 1) * v = CY - CX := by
  obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold wordEval
  have h2 : (2 : ℚ) ^ j ≠ 0 := by positivity
  rw [div_eq_div_iff h2 h2]
  have h3 : (3 : ℚ) ^ (o' + 1) = 3 * 3 ^ o' := by ring
  rw [h3]
  constructor
  · intro h
    have h' := mul_right_cancel₀ h2 h
    linear_combination h'
  · intro h
    linear_combination (2 : ℚ) ^ j * h

#print axioms one_step_ne
#print axioms two_step_forces
#print axioms two_step_at_neg_one_iff
#print axioms phase_iff_modEq
#print axioms phase_iff_s
#print axioms word_pair_iff

end FrozenCyclePairMerge
