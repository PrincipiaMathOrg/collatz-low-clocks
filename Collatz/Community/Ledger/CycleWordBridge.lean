import Mathlib
import Collatz.Reduction
import Collatz.Ledger.CycleFormula
import Collatz.Ledger.CycleBridge
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds
import Collatz.Community.Ledger.ShortcutCycleBridge

/-! # Exponent words and parity words

The core ledger describes cycles by *exponent words* `w : List ℕ` (`CycleFormula`: an exponent
`a` is one relation `2^a y = 3 x + 1`), with `wordNumerator`, `cycleDenominator`, `cycleRoot`
and `AffineWord`. The files `GeneralizedStepCycles`, `ParityWordBounds`, `ParityWordConcat` use
*parity words* `List Bool` of the shortcut map `T`, with `num`, `den`, `ones`, `word`.

`expand w` is the parity word of an exponent word: each exponent `a` becomes one odd step
followed by `a - 1` even steps. For words with positive exponents:

* `length_expand`, `ones_expand`: `|expand w| = w.sum`, `ones (expand w) = w.length`;
* `num_expand`, `den_expand`: `num (expand w) = wordNumerator w`,
  `den (expand w) = cycleDenominator w`;
* `iterate_of_affineWord`: `AffineWord w x y` implies `T^(w.sum) x = y`.

Consequence: the arithmetic claim `IntegralCycleWordExclusion` of `CycleBridge` (a positive
exponent word with an integral root has root `1`) is not only sufficient for the open step
`NoNontrivialCycle` (`noNontrivialCycle_of_integralCycleWordExclusion`) but equivalent to it:

* `integralCycleWordExclusion_of_shortcutCyclesTrivial`;
* `integralCycleWordExclusion_iff_noNontrivialCycle`,
  `integralCycleWordExclusion_iff_shortcutCyclesTrivial`.

So the reduction of the cycle step to exponent words loses nothing.

The Böhm–Sontacchi formula (`wordNumerator_eq_sum`, `cycleDenominator_mul_eq_sum`): for an
exponent word `w = (a_0, …, a_{m-1})`,
`wordNumerator w = Σ_{j < m} 3^(m-1-j) 2^(a_0 + ⋯ + a_{j-1})`, so a cycle point `x` with word
`w` satisfies `(2^(a_0+⋯+a_{m-1}) - 3^m) x = Σ_{j < m} 3^(m-1-j) 2^(a_0 + ⋯ + a_{j-1})`.

No cycle is excluded here. -/

namespace CollatzConjecture.CycleWordBridge

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-- The parity word of an exponent word: an exponent `a` becomes one odd step followed by
`a - 1` even steps. -/
def expand : List ℕ → List Bool
  | [] => []
  | a :: w => true :: (List.replicate (a - 1) false ++ expand w)

theorem expand_cons (a : ℕ) (w : List ℕ) :
    expand (a :: w) = true :: (List.replicate (a - 1) false ++ expand w) := rfl

theorem expand_ne_nil {w : List ℕ} (hw : w ≠ []) : expand w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [expand_cons]
    exact List.cons_ne_nil _ _

theorem ones_expand (w : List ℕ) : ones (expand w) = w.length := by
  induction w with
  | nil => first | rfl | simp [expand, ones]
  | cons a w ih =>
    rw [expand_cons, ParityWordBounds.ones_cons_true, ones_append,
      ParityWordBounds.ones_replicate_false, ih, List.length_cons, Nat.zero_add]

theorem length_expand {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) : (expand w).length = w.sum := by
  induction w with
  | nil => first | rfl | simp [expand]
  | cons a w ih =>
    have ha : 0 < a := hw a (List.mem_cons.2 (Or.inl rfl))
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons.2 (Or.inr hb))
    rw [expand_cons, List.length_cons, List.length_append, List.length_replicate, ih hw',
      List.sum_cons]
    omega

theorem num_expand {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    num (expand w) = (wordNumerator w : ℤ) := by
  induction w with
  | nil => first | rfl | simp [expand, num, wordNumerator]
  | cons a w ih =>
    have ha : 0 < a := hw a (List.mem_cons.2 (Or.inl rfl))
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons.2 (Or.inr hb))
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have e : wordNumerator ((c + 1) :: w) = 3 ^ w.length + 2 ^ (c + 1) * wordNumerator w := rfl
    rw [expand_cons, num_cons_true, ones_append, ParityWordBounds.ones_replicate_false,
      ones_expand, ParityWordBounds.num_replicate_false_append, ih hw', e, Nat.add_sub_cancel,
      Nat.zero_add]
    push_cast
    ring

theorem den_expand {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    den (expand w) = cycleDenominator w := by
  unfold den cycleDenominator
  rw [length_expand hw, ones_expand]

theorem num_expand_emod {w : List ℕ} (hw : w ≠ []) : num (expand w) % 2 = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [expand_cons]
    exact num_cons_true_emod _

/-- A positive exponent word from `x` to `y` is an orbit segment of `T` of length `w.sum`. -/
theorem iterate_of_affineWord {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    (∀ a ∈ w, 0 < a) → shortcutStep^[w.sum] x = y := by
  induction h with
  | nil x =>
    intro _
    first | rfl | simp
  | @cons a w x y z hstep _ ih =>
    intro hw
    have ha : 0 < a := hw a (List.mem_cons.2 (Or.inl rfl))
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons.2 (Or.inr hb))
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have hstep' : 2 * (2 ^ c * y) = 3 * x + 1 := by
      rw [← hstep, pow_succ]
      ring
    have hx : x % 2 = 1 := by omega
    have e1 := two_mul_shortcutStep_of_mod_two_eq_one hx
    have hT : shortcutStep x = 2 ^ c * y := by omega
    rw [List.sum_cons, Nat.add_comm (c + 1) w.sum,
      Function.iterate_add_apply shortcutStep w.sum (c + 1) x,
      Function.iterate_succ_apply shortcutStep c x, hT, shortcutIterate_two_pow_mul c y]
    exact ih hw'

/-- A natural root of a positive exponent word solves the cycle equation of its parity word. -/
theorem den_mul_of_cycleRoot {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    {n : ℕ} (h : cycleRoot w = (n : ℚ)) : den (expand w) * (n : ℤ) = num (expand w) := by
  rw [den_expand hw, num_expand hw]
  have hdq : ((cycleDenominator w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold cycleRoot at h
  rw [div_eq_iff hdq] at h
  have key : ((cycleDenominator w * (n : ℤ) : ℤ) : ℚ) = (((wordNumerator w : ℕ) : ℤ) : ℚ) := by
    push_cast
    rw [h]
    ring
  exact Int.cast_injective key

/-- If every positive periodic point of `T` is `1` or `2`, then every positive exponent word
with an integral root has root `1`. -/
theorem integralCycleWordExclusion_of_shortcutCyclesTrivial
    (H : ShortcutCycleBridge.ShortcutCyclesTrivial) : IntegralCycleWordExclusion := by
  intro w hwne hwpos hd hden
  have hNpos : 0 < wordNumerator w := wordNumerator_pos hwne
  have hrootpos : 0 < cycleRoot w := by
    unfold cycleRoot
    exact div_pos (by exact_mod_cast hNpos) (by exact_mod_cast hd)
  have hnd := Rat.num_div_den (cycleRoot w)
  rw [hden, Nat.cast_one, div_one] at hnd
  have hz : 0 < (cycleRoot w).num := by
    have h0 : (0 : ℚ) < ((cycleRoot w).num : ℚ) := by
      rw [hnd]
      exact hrootpos
    exact_mod_cast h0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz.le
  have hn0 : 0 < n := by omega
  have hroot : cycleRoot w = (n : ℚ) :=
    calc cycleRoot w = ((cycleRoot w).num : ℚ) := hnd.symm
      _ = (((n : ℕ) : ℤ) : ℚ) := by rw [hn]
      _ = (n : ℚ) := Int.cast_natCast n
  have hmul := den_mul_of_cycleRoot hwpos hd hroot
  have hodd := num_expand_emod hwne
  rcases (ShortcutCycleBridge.shortcutCyclesTrivial_iff_words.1 H) (expand w) n
    (expand_ne_nil hwne) hn0 hmul with h1 | h2
  · rw [hroot, h1, Nat.cast_one]
  · exfalso
    rw [h2] at hmul
    push_cast at hmul
    omega

/-- The exponent-word form of the cycle step is equivalent to `ShortcutCyclesTrivial`. -/
theorem integralCycleWordExclusion_iff_shortcutCyclesTrivial :
    IntegralCycleWordExclusion ↔ ShortcutCycleBridge.ShortcutCyclesTrivial :=
  ⟨fun h => ShortcutCycleBridge.shortcutCyclesTrivial_of_noNontrivialCycle
      (noNontrivialCycle_of_integralCycleWordExclusion h),
    integralCycleWordExclusion_of_shortcutCyclesTrivial⟩

/-- The exponent-word form of the cycle step is equivalent to the open step
`NoNontrivialCycle`. -/
theorem integralCycleWordExclusion_iff_noNontrivialCycle :
    IntegralCycleWordExclusion ↔ NoNontrivialCycle :=
  ⟨noNontrivialCycle_of_integralCycleWordExclusion, fun h =>
    integralCycleWordExclusion_of_shortcutCyclesTrivial
      (ShortcutCycleBridge.shortcutCyclesTrivial_of_noNontrivialCycle h)⟩

/-! ## The Böhm–Sontacchi formula -/

/-- `wordNumerator w = Σ_{j < m} 3^(m-1-j) 2^(a_0 + ⋯ + a_{j-1})`. -/
theorem wordNumerator_eq_sum : ∀ w : List ℕ,
    wordNumerator w = ∑ j ∈ Finset.range w.length, 3 ^ (w.length - 1 - j) * 2 ^ (w.take j).sum
  | [] => by simp [wordNumerator]
  | a :: w => by
    have e0 : wordNumerator (a :: w) = 3 ^ w.length + 2 ^ a * wordNumerator w := rfl
    have hs : ∀ j ∈ Finset.range w.length,
        3 ^ (w.length + 1 - 1 - (j + 1)) * 2 ^ (List.take (j + 1) (a :: w)).sum =
          2 ^ a * (3 ^ (w.length - 1 - j) * 2 ^ (List.take j w).sum) := by
      intro j _
      have e : w.length + 1 - 1 - (j + 1) = w.length - 1 - j := by omega
      rw [List.take_succ_cons, List.sum_cons, pow_add, e]
      ring
    rw [e0, wordNumerator_eq_sum w, List.length_cons, Finset.sum_range_succ',
      Finset.sum_congr rfl hs, ← Finset.mul_sum]
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.add_sub_cancel,
      Nat.sub_zero]
    ring

/-- A cycle point with exponent word `w` solves the Böhm–Sontacchi equation. -/
theorem cycleDenominator_mul_eq_sum {w : List ℕ} {x : ℕ} (h : AffineWord w x x) :
    cycleDenominator w * (x : ℤ) =
      ((∑ j ∈ Finset.range w.length, 3 ^ (w.length - 1 - j) * 2 ^ (w.take j).sum : ℕ) : ℤ) := by
  have hf : (2 : ℤ) ^ w.sum * (x : ℤ) = 3 ^ w.length * (x : ℤ) + ((wordNumerator w : ℕ) : ℤ) := by
    exact_mod_cast affineWord_formula h
  rw [← wordNumerator_eq_sum]
  unfold cycleDenominator
  linear_combination hf

end CollatzConjecture.CycleWordBridge
