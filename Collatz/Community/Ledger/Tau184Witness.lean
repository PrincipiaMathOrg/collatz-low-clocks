import Collatz.Ledger.ShortcutDualFlux

set_option maxRecDepth 100000

/-! # The tau = 184 merging witness

Exact formalization of the witness in note n-2240590b69: with
`a` the 444-digit integer below, the accelerated Collatz step `T`
(the landed `shortcutStep`) satisfies `T^1473 a = T^1473 (a + 184)`,
with exactly 930 odd steps along each orbit, agreement of the two
orbits first at step 1473, the height bound `2^j < 3^(o_j)` at every
prefix `j >= 1` of both orbits, the exact parity words, and the
constant-term identity `C_a - C_(a+184) = 184 * 3^930` for the affine
form `2^n * T^n x = 3^(o_n x) * x + C_n x`.

All computations are kernel `decide`s over the computable step
`tauStep`; `tauStep` is proved equal to the landed `shortcutStep`
pointwise, and the `if Even n` in `shortcutStep` is never evaluated
by the kernel.
-/

namespace CollatzConjecture.Tau184Witness

/-- The computable accelerated Collatz step: halve when even,
send `n` to `(3n+1)/2` when odd. -/
def tauStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcutStep_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 := by
  rw [shortcutStep, ite_eq_left h]

theorem shortcutStep_odd {n : ℕ} (h : Odd n) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

theorem tauStep_eq_shortcutStep (n : ℕ) : tauStep n = shortcutStep n := by
  by_cases h : Even n
  · have h2 : n % 2 = 0 := Nat.even_iff.mp h
    rw [shortcutStep_even h]; simp [tauStep, h2]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    have h2 : n % 2 = 1 := Nat.odd_iff.mp ho
    have hne : ¬ n % 2 = 0 := by omega
    rw [shortcutStep_odd ho]; simp [tauStep, hne]

theorem tauStep_iterate_eq (n x : ℕ) : tauStep^[n] x = shortcutStep^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      tauStep_eq_shortcutStep, ih]

/-- One backward pass computing `(T^n x, o_n x, C_n x, word)` where
`o_n x` counts odd terms among the first `n` orbit values,
`C_n x` is the constant in `2^n * T^n x = 3^(o_n x) * x + C_n x`,
and `word` is the list of parities (true = odd) of those values. -/
def runFull : ℕ → ℕ → ℕ × ℕ × ℕ × List Bool
  | 0, x => (x, 0, 0, [])
  | n + 1, x =>
    let r := runFull n (tauStep x)
    if x % 2 = 0 then
      (r.1, r.2.1, 2 * r.2.2.1, false :: r.2.2.2)
    else
      (r.1, r.2.1 + 1, 3 ^ r.2.1 + 2 * r.2.2.1, true :: r.2.2.2)

/-- Number of odd terms among the first `n` orbit values from `x`. -/
def oddCountTo (n x : ℕ) : ℕ := (runFull n x).2.1

/-- Constant term in `2^n * T^n x = 3^(oddCountTo n x) * x + constTerm n x`. -/
def constTerm (n x : ℕ) : ℕ := (runFull n x).2.2.1

/-- Parity word (true = odd step) of the first `n` orbit values from `x`. -/
def wordTo (n x : ℕ) : List Bool := (runFull n x).2.2.2

/-- Parity bit: 1 if `x` is odd, else 0. -/
def parityBit (x : ℕ) : ℕ := if x % 2 = 0 then 0 else 1

theorem oddCountTo_succ (n x : ℕ) :
    oddCountTo (n + 1) x = parityBit x + oddCountTo n (tauStep x) := by
  by_cases h : x % 2 = 0 <;> simp [oddCountTo, runFull, parityBit, h] <;> omega

theorem runFull_fst (n x : ℕ) : (runFull n x).1 = tauStep^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x % 2 = 0 <;> simp [runFull, h, Function.iterate_succ_apply', ih] <;> rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem affine_runFull (n x : ℕ) :
    2 ^ n * (runFull n x).1 = 3 ^ (oddCountTo n x) * x + constTerm n x := by
  induction n generalizing x with
  | zero => simp [runFull, oddCountTo, constTerm]
  | succ n ih =>
    by_cases he : x % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, x = k + k := Nat.even_iff.mpr he
      have hstep : tauStep x = k := by simp [tauStep, he]; omega
      have ih' := ih (tauStep x)
      rw [hstep] at ih'
      have hcomp : oddCountTo (n + 1) x = oddCountTo n (tauStep x) ∧
          constTerm (n + 1) x = 2 * constTerm n (tauStep x) ∧
          (runFull (n + 1) x).1 = (runFull n (tauStep x)).1 := by
        simp [oddCountTo, constTerm, runFull, he]
      rw [hcomp.1, hcomp.2.1, hcomp.2.2, hstep, hk, pow_succ 2 n]
      calc (2 ^ n * 2) * (runFull n k).1
          = 2 * (2 ^ n * (runFull n k).1) := by ring
        _ = 2 * (3 ^ oddCountTo n k * k + constTerm n k) := by rw [ih']
        _ = 3 ^ oddCountTo n k * (k + k) + 2 * constTerm n k := by ring
    · obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      have hstep : tauStep x = 3 * k + 2 := by simp [tauStep, he]; omega
      have ih' := ih (tauStep x)
      have hcomp : oddCountTo (n + 1) x = oddCountTo n (tauStep x) + 1 ∧
          constTerm (n + 1) x =
            3 ^ oddCountTo n (tauStep x) + 2 * constTerm n (tauStep x) ∧
          (runFull (n + 1) x).1 = (runFull n (tauStep x)).1 := by
        simp [oddCountTo, constTerm, runFull, he]
      rw [hcomp.1, hcomp.2.1, hcomp.2.2, pow_succ 2 n,
        pow_succ 3 (oddCountTo n (tauStep x))]
      calc (2 ^ n * 2) * (runFull n (tauStep x)).1
          = 2 * (3 ^ oddCountTo n (tauStep x) * tauStep x
              + constTerm n (tauStep x)) := by rw [← ih']; ring
        _ = 3 ^ oddCountTo n (tauStep x) * 3 * x
            + (3 ^ oddCountTo n (tauStep x) + 2 * constTerm n (tauStep x)) := by
          rw [hstep, hk]; ring

/-- The affine identity in iterate form:
`2^n * T^n x = 3^(oddCountTo n x) * x + constTerm n x`. -/
theorem tau184_affine (n x : ℕ) :
    2 ^ n * tauStep^[n] x = 3 ^ (oddCountTo n x) * x + constTerm n x := by
  rw [← runFull_fst]; exact affine_runFull n x

/-- Single-pass check of the height bound `2^(j+1) < 3^(o + parityBit x)`
at the next `m` prefixes, starting from state `(x, o)` at depth `j`. -/
def heightsOk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, x, o, j =>
    (2 ^ (j + 1) < 3 ^ (o + parityBit x)) && heightsOk m (tauStep x) (o + parityBit x) (j + 1)

theorem heightsOk_sound {m x o j : ℕ} (h : heightsOk m x o j = true) :
    ∀ k, 1 ≤ k → k ≤ m → 2 ^ (j + k) < 3 ^ (o + oddCountTo k x) := by
  induction m generalizing x o j with
  | zero =>
    intro k hk1 hk2
    exact absurd hk2 (by omega)
  | succ m ih =>
    intro k hk1 hk2
    have h' : (2 ^ (j + 1) < 3 ^ (o + parityBit x)) ∧
        heightsOk m (tauStep x) (o + parityBit x) (j + 1) = true := by
      simpa [heightsOk] using h
    obtain ⟨h1, h2⟩ := h'
    cases k with
    | zero => exact absurd hk1 (by omega)
    | succ k =>
      cases k with
      | zero =>
        have hodd : oddCountTo (0 + 1) x = parityBit x := by
          rw [oddCountTo_succ]; simp [oddCountTo, runFull]
        show 2 ^ (j + 1) < 3 ^ (o + oddCountTo (0 + 1) x)
        rw [hodd]; exact h1
      | succ k =>
        have hconv := oddCountTo_succ (n := k + 1) (x := x)
        have hne : j + (k + 1 + 1) = (j + 1) + (k + 1) := by omega
        rw [hconv, hne, ← add_assoc o (parityBit x) (oddCountTo (k + 1) (tauStep x))]
        exact ih h2 (k + 1) (by omega) (by omega)

/-- Single-pass check that two orbits have not merged at the first
`m` depths. -/
def noMergeOk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m + 1, x, y => (x != y) && noMergeOk m (tauStep x) (tauStep y)

theorem noMergeOk_sound {m x y : ℕ} (h : noMergeOk m x y = true) :
    ∀ i, i < m → tauStep^[i] x ≠ tauStep^[i] y := by
  induction m generalizing x y with
  | zero =>
    intro i hi
    exact absurd hi (by omega)
  | succ m ih =>
    intro i hi
    have h' : x ≠ y ∧ noMergeOk m (tauStep x) (tauStep y) = true := by
      simpa [noMergeOk] using h
    obtain ⟨h1, h2⟩ := h'
    cases i with
    | zero => simpa using h1
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih h2 i (by omega)

/-- The 444-digit seed of the tau = 184 witness (note n-2240590b69). -/
def tau184a : ℕ := 184428294815389646215435225769413828039240322945225139113756983563430368161209128129865117096281419663095230358022552558665510800354135673010934364829573222126094131641211915696590519557840554874884841751502573361425101657135562403611670619929111462008505915938114810874398652080027046720426595013310602627277108502786963658190886040716798373803291651780838518429751252884155749798128899917490940040403774463589612816751536048919952310480038727

set_option maxHeartbeats 120000000 in
theorem tau184_merge :
    shortcutStep^[1473] tau184a = shortcutStep^[1473] (tau184a + 184) := by
  rw [← tauStep_iterate_eq, ← tauStep_iterate_eq, ← runFull_fst, ← runFull_fst]
  decide +kernel

set_option maxHeartbeats 120000000 in
theorem tau184_first_merge :
    ∀ i, i < 1473 → shortcutStep^[i] tau184a ≠ shortcutStep^[i] (tau184a + 184) := by
  intro i hi
  rw [← tauStep_iterate_eq, ← tauStep_iterate_eq]
  exact noMergeOk_sound (by decide +kernel) i hi

theorem tau184_oddCount_a : oddCountTo 1473 tau184a = 930 := by decide +kernel

theorem tau184_oddCount_ap : oddCountTo 1473 (tau184a + 184) = 930 := by decide +kernel

theorem tau184_word_a : wordTo 1473 tau184a = [true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, true, true, false, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, true, true, true, false, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, false, false, true, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, false, false, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, true, true, false, true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true] := by decide +kernel

theorem tau184_word_ap : wordTo 1473 (tau184a + 184) = [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true, true, false, true, false, true, true, true, false, true, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, false, true, true, false, true, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, false, true, true, true, false, false, true, true, true, false, true, true, true, false, false, true, false, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, true, true, true, true, false, false, false, false, true, false, true, false, true, true, true, true, false, true, false, true, true, true, false, false, true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, true, false, false, true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, true, false, false, true, false, true, true, false, true, true, false, false, true, false, true, true, true, true, false, true, true, false, true, false, true, true, true, true, false, false, false, true, true, true, true, true, false, true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, false, true, true, false, false, false, true, true, true, true, false, true, false, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, false, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, true, false, true, true, true, true, false, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, false, true, false, false, true, true, false, true, false, true, true, false, true, true, true, false, false, false, true, true, false, true, true, true, false, true, true, false, false, true, true, true, false, true, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, false, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, false, false, false, true, true, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, false, false, true, true, false, true, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, false, true, false, true, true, true, true, false, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, false, true, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, false, true, false, true, true, false, false, false, true, false, true, true, true, true, true, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, false, false, true, false, true, true, true, true, false, true, true, true, true, false, false, false, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, false, true, true, false, true, false, false, true, false, false, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, true, false, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, true, true, false, true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false, true, true, false, true, false, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, true, true, true, true, false, true, false, false, true, true, true, false, false, true, false, true, false, true, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, true, true, false, false, true, false, true, true, true, false, true, false, true, false, false, true, true, true, true, true, true, true, false, true, true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, false, true, true, true, true, false, false, false, false, true, true, true, true, true, false, false, true, true, false, true, false, true, false, true, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, true, false, false, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, false, true, false, true, true, true, true, false, true, false, true, false, true, false, false, true, true, false, false] := by decide +kernel

theorem tau184_constTerm_identity :
    constTerm 1473 tau184a =
      constTerm 1473 (tau184a + 184) + 184 * 3 ^ 930 := by decide +kernel

set_option maxHeartbeats 120000000 in
theorem tau184_heights_a :
    ∀ j, 1 ≤ j → j ≤ 1473 → 2 ^ j < 3 ^ oddCountTo j tau184a := by
  have h := heightsOk_sound (m := 1473) (x := tau184a) (o := 0) (j := 0)
    (by decide +kernel)
  intro j hj1 hj2
  simpa using h j hj1 hj2

set_option maxHeartbeats 120000000 in
theorem tau184_heights_ap :
    ∀ j, 1 ≤ j → j ≤ 1473 → 2 ^ j < 3 ^ oddCountTo j (tau184a + 184) := by
  have h := heightsOk_sound (m := 1473) (x := tau184a + 184) (o := 0) (j := 0)
    (by decide +kernel)
  intro j hj1 hj2
  simpa using h j hj1 hj2

#print axioms tau184_merge
#print axioms tau184_first_merge
#print axioms tau184_oddCount_a
#print axioms tau184_oddCount_ap
#print axioms tau184_word_a
#print axioms tau184_word_ap
#print axioms tau184_constTerm_identity
#print axioms tau184_heights_a
#print axioms tau184_heights_ap
#print axioms tau184_affine

end CollatzConjecture.Tau184Witness
