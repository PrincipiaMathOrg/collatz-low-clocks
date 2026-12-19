import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor

/-!
# Fixed-denominator template finiteness and ternary price capacity (abstract core)

Formalization of the abstract core of kelvinleung's note `n-d7cd64a2ac`
(part `lean-992b7bef022b`): no bounded number of static direct converters
per grade can cover every original ternary caller at arbitrarily high native
grades on the full physical shell.  This file proves the deterministic
inputs, with the signed-trajectory and physical-line identifications as
explicit hypotheses:

1. **First positive integer bound.**  Along a positive signed trajectory
   the quantity `a = y + 1` does not increase on an even step and is
   multiplied by exactly `3/2` on an odd step.  Starting from `a ≤ 1`
   (the first positive state is in `(0, 1/2)`), after at most `e + 1` odd
   steps the value is at most `(3/2)^(e+1)`; hence the first positive
   integer `n` met satisfies `n ≤ ⌈(3/2)^(e+1)⌉`, independently of the
   numerator size.

2. **Clock bound and finiteness.**  With `d ≤ D_e` (affordability),
   `f ≤ e + A_e` (`A_e` a bound for the odd-step count to the first visit
   to `1` over the finitely many integers `n ≤ ⌈(3/2)^(e+1)⌉`, which
   exists by finiteness alone, without assuming every `n` visits `1`), and
   the identity `h = d + 76 - 2e + 2f`, one gets `h ≤ D_e + 76 + 2A_e`.
   Inverse words of bounded length over a two-letter alphabet form a
   finite set, so only finitely many output grades occur at bounded
   denominator exponent.

3. **Ternary capacity.**  On the literal physical `v`-line, integrality
   plus `C ≡ 1 (mod 9)` is a congruence
   `c + 3^156 * u * v ≡ r (mod 3^(e+2))` with `3 ∤ u` (the coefficient
   of `v` has exact 3-adic valuation `156`).  Any two solutions agree
   modulo `3^(e-154)` (natural subtraction, vacuous for `e ≤ 154`): a
   single static template covers at most one ternary class modulo
   `3^max(0, e-154)`.

4. **Portfolio lower bound.**  If each of finitely many templates covers
   at most one residue class modulo `m = 3^(E-153)` and together they
   cover every class, there are at least `m` templates.  Since `E` is
   arbitrary, the necessary converter count is unbounded outside the
   finite grade exceptions.

Explicit remaining links (not proved here): identification of the
abstract step sequence with the actual signed lower trajectory `p / 3^e`
(at most `e` odd letters before integer clearing, the identity
`d = 2e - 76 - 2f + h`, affordability giving `D_e`), the exact physical
line giving the valuation-`156` coefficient, and composition toward
`Remaining` / `noDivergentOrbit` / `noNontrivialCycle`.  This is a
limitation on one payment method, not a payment; neither callback is
discharged and Collatz is not proved.
-/

namespace FixedDenominatorTemplateCapacity

/-- Step bound along a trajectory: `a n` is the quantity `y + 1` at step
`n`; an even step does not increase it, an odd step multiplies it by
`3/2`.  After `N` steps it is at most `(3/2)^(odd steps) * a 0`. -/
theorem step_bound (a : ℕ → ℚ) (odd : ℕ → Bool)
    (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, a (n + 1) ≤ if odd n then (3 / 2) * a n else a n)
    (N : ℕ) :
    a N ≤ (3 / 2) ^ ((List.range N).countP odd) * a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hcount : (List.range (N + 1)).countP odd
          = (List.range N).countP odd + (if odd N then 1 else 0) := by
        rw [List.range_succ, List.countP_append]
        simp
      rw [hcount]
      by_cases ho : odd N
      · simp only [ho, if_true]
        rw [pow_add, pow_one]
        have h1 : a (N + 1) ≤ (3 / 2) * a N := by
          simpa [ho] using hstep N
        have h2 : (3 / 2) * a N
            ≤ (3 / 2) * ((3 / 2) ^ ((List.range N).countP odd) * a 0) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        calc a (N + 1) ≤ (3 / 2) * a N := h1
          _ ≤ (3 / 2) * ((3 / 2) ^ ((List.range N).countP odd) * a 0) := h2
          _ = (3 / 2) ^ ((List.range N).countP odd) * (3 / 2) * a 0 := by ring
      · simp only [ho, if_false, add_zero]
        have h1 : a (N + 1) ≤ a N := by simpa [ho] using hstep N
        exact h1.trans ih

/-- First positive integer bound: starting from `a 0 ≤ 1`, after at most
`e + 1` odd steps an integer value `n = a N` satisfies
`n ≤ ⌈(3/2)^(e+1)⌉`. -/
theorem first_integer_bound (a : ℕ → ℚ) (odd : ℕ → Bool) (e N n : ℕ)
    (ha : ∀ k, 0 ≤ a k) (ha0 : a 0 ≤ 1)
    (hstep : ∀ k, a (k + 1) ≤ if odd k then (3 / 2) * a k else a k)
    (hcount : (List.range N).countP odd ≤ e + 1)
    (hn : (n : ℚ) = a N) :
    n ≤ Nat.ceil ((3 / 2 : ℚ) ^ (e + 1)) := by
  have hbound : (n : ℚ) ≤ (3 / 2) ^ (e + 1) := by
    rw [hn]
    calc a N ≤ (3 / 2) ^ ((List.range N).countP odd) * a 0 :=
          step_bound a odd ha hstep N
      _ ≤ (3 / 2) ^ ((List.range N).countP odd) * 1 :=
          mul_le_mul_of_nonneg_left ha0 (by positivity)
      _ ≤ (3 / 2) ^ (e + 1) := by
          rw [mul_one]
          exact pow_le_pow_right₀ (by norm_num) hcount
  have hceil : Nat.ceil (n : ℚ) ≤ Nat.ceil ((3 / 2 : ℚ) ^ (e + 1)) :=
    Nat.ceil_le_ceil hbound
  simpa using hceil

/-- A bound `A_e` for a quantity defined on the finitely many integers
`n ≤ B` exists by finiteness alone (no assumption that every `n` visits
`1`; non-visiting `n` may be assigned any value, e.g. `0`). -/
theorem exists_bound_on_range (firstOdd : ℕ → ℕ) (B : ℕ) :
    ∃ A, ∀ n ≤ B, firstOdd n ≤ A := by
  refine ⟨∑ n ∈ Finset.range (B + 1), firstOdd n, fun n hn => ?_⟩
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- Clock bound: `h = d + 76 - 2e + 2f`, `d ≤ D`, `f ≤ e + A` gives
`h ≤ D + 76 + 2A`. -/
theorem clock_bound (d D e f A h : ℤ)
    (hd : d ≤ D) (hf : f ≤ e + A) (hh : h = d + 76 - 2 * e + 2 * f) :
    h ≤ D + 76 + 2 * A := by omega

/-- Inverse words of length at most `H` over a two-letter alphabet form a
finite set: the encoding `w ↦ (w.length, fun i : Fin H => w.getD i false)`
is injective on such words. -/
theorem finite_words_length_le (H : ℕ) :
    {w : List Bool | w.length ≤ H}.Finite := by
  apply Set.Finite.of_finite_image (f := fun w : List Bool =>
    ((⟨w.length % (H + 1), Nat.mod_lt _ (by omega)⟩ : Fin (H + 1)),
      fun i : Fin H => w.getD i false))
  · exact Set.toFinite _
  · intro w₁ hw₁ w₂ hw₂ h
    simp only [Set.mem_setOf_eq] at hw₁ hw₂
    have hlen : w₁.length = w₂.length := by
      have hmod := congrArg (fun q : Fin (H + 1) × (Fin H → Bool) => q.1.val) h
      simp only [] at hmod
      rwa [Nat.mod_eq_of_lt (by omega : w₁.length < H + 1),
        Nat.mod_eq_of_lt (by omega : w₂.length < H + 1)] at hmod
    have hfun : (fun i : Fin H => w₁.getD i false)
        = (fun i : Fin H => w₂.getD i false) := congrArg Prod.snd h
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hiH : i < H := lt_of_lt_of_le hi₁ hw₁
    have := congrFun hfun ⟨i, hiH⟩
    simpa [hi₁, hi₂] using this

/-- Hence only finitely many output grades arise from inverse words of
bounded length, for any grade assignment to words. -/
theorem finite_grades_of_bounded_words (H : ℕ) (grade : List Bool → ℤ) :
    (grade '' {w : List Bool | w.length ≤ H}).Finite :=
  (finite_words_length_le H).image grade

/-- Cancellation of a common power of three from a divisibility. -/
theorem cancel_pow_three (m k : ℕ) (x : ℤ)
    (h : (3 : ℤ) ^ (m + k) ∣ (3 : ℤ) ^ m * x) : (3 : ℤ) ^ k ∣ x := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      apply ih
      have h' : (3 : ℤ) ^ (m + 1 + k) ∣ (3 : ℤ) ^ (m + 1) * x := h
      rw [show m + 1 + k = (m + k) + 1 by omega, pow_succ',
        show (3 : ℤ) ^ (m + 1) * x = 3 * ((3 : ℤ) ^ m * x) by ring] at h'
      exact Int.mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0) |>.mp h'

/-- Ternary capacity: solutions of `c + 3^156 * u * v ≡ r (mod 3^(e+2))`
with `3 ∤ u` agree modulo `3^(e-154)`.  A single static template covers
at most one ternary class modulo `3^max(0, e-154)`. -/
theorem ternary_capacity (e : ℕ) (c u r v₁ v₂ : ℤ) (hu : ¬ (3 : ℤ) ∣ u)
    (h₁ : c + (3 : ℤ) ^ 156 * u * v₁ ≡ r [ZMOD (3 : ℤ) ^ (e + 2)])
    (h₂ : c + (3 : ℤ) ^ 156 * u * v₂ ≡ r [ZMOD (3 : ℤ) ^ (e + 2)]) :
    v₁ ≡ v₂ [ZMOD (3 : ℤ) ^ (e - 154)] := by
  by_cases he : 154 ≤ e
  · have hdvd : (3 : ℤ) ^ (e + 2) ∣ (3 : ℤ) ^ 156 * u * (v₂ - v₁) := by
      have h := Int.modEq_iff_dvd.mp (h₁.trans h₂.symm)
      have heq : (c + (3 : ℤ) ^ 156 * u * v₂) - (c + (3 : ℤ) ^ 156 * u * v₁)
          = (3 : ℤ) ^ 156 * u * (v₂ - v₁) := by ring
      rwa [heq] at h
    have hsplit : e + 2 = 156 + (e - 154) := by omega
    rw [hsplit] at hdvd
    have hcancel : (3 : ℤ) ^ (e - 154) ∣ u * (v₂ - v₁) := by
      have := cancel_pow_three 156 (e - 154) (u * (v₂ - v₁)) (by
        convert hdvd using 1; ring)
      exact this
    -- pass to natural numbers and use coprimality with 3
    have hnat : 3 ^ (e - 154) ∣ u.natAbs * (v₂ - v₁).natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hcancel
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hcop : Nat.Coprime (3 ^ (e - 154)) u.natAbs := by
      by_cases hk : e - 154 = 0
      · simp [hk]
      · rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk)]
        rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
        intro hd
        apply hu
        rw [← Int.natCast_dvd_natCast] at hd
        exact Int.dvd_natAbs.mp (by exact_mod_cast hd)
    have hfinal : 3 ^ (e - 154) ∣ (v₂ - v₁).natAbs :=
      hcop.dvd_of_dvd_mul_left hnat
    rw [Int.modEq_iff_dvd]
    have : ((3 ^ (e - 154) : ℕ) : ℤ) ∣ v₂ - v₁ := by
      rw [Int.natCast_dvd]
      exact hfinal
    exact_mod_cast this
  · have : e - 154 = 0 := by omega
    rw [this]
    simp [Int.ModEq, Int.emod_one]

/-- Portfolio lower bound: finitely many templates each covering at most
one residue class modulo `m`, covering every class, number at least `m`.
Applied with `m = 3^(E-153)`: at a grade outside the finite exceptions
for denominator exponent `≤ E`, every covering template has `e ≥ E + 1`
and hence covers at most one class modulo `3^(E-153)` by
`ternary_capacity`, so at least `3^(E-153)` templates are necessary. -/
theorem portfolio_lower_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ℕ) (hm : 0 < m) (cover : ι → Finset (ZMod m))
    (hcard : ∀ i ∈ s, (cover i).card ≤ 1)
    (hcover : ∀ x : ZMod m, ∃ i ∈ s, x ∈ cover i) :
    m ≤ s.card := by
  haveI : NeZero m := ⟨by omega⟩
  have h1 : (Finset.univ : Finset (ZMod m)).card
      ≤ ∑ i ∈ s, (cover i).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro x _
    obtain ⟨i, hi, hx⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have h2 : ∑ i ∈ s, (cover i).card ≤ ∑ _i ∈ s, 1 :=
    Finset.sum_le_sum hcard
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  have h3 : (Finset.univ : Finset (ZMod m)).card = m := by
    rw [Finset.card_univ, ZMod.card]
  omega

/-- Unboundedness: no fixed portfolio size `B` works for all `E`, since
`3^(E-153)` eventually exceeds `B`. -/
theorem portfolio_unbounded (B : ℕ) : ∃ E, B < 3 ^ (E - 153) := by
  refine ⟨B + 154, ?_⟩
  have h : B + 154 - 153 = B + 1 := by omega
  rw [h]
  calc B < 2 ^ B := Nat.lt_two_pow_self
    _ ≤ 3 ^ B := Nat.pow_le_pow_left (by norm_num) B
    _ ≤ 3 ^ (B + 1) := pow_le_pow_right' (by norm_num) (by omega)

#print axioms step_bound
#print axioms first_integer_bound
#print axioms exists_bound_on_range
#print axioms clock_bound
#print axioms finite_words_length_le
#print axioms finite_grades_of_bounded_words
#print axioms cancel_pow_three
#print axioms ternary_capacity
#print axioms portfolio_lower_bound
#print axioms portfolio_unbounded

end FixedDenominatorTemplateCapacity
