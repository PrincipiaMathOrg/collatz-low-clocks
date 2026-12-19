import Collatz.Community.Ledger.MergeExtension

/-!
# Dyadic tail Q transport for `j ≥ 85` (n-59aff71975)

Let `T = shortcutStep`, `P` a shortcut-invariant predicate
(`Inv P`: `P x ↔ P (T x)` for all `x`), and `Q P B := P B ↔ P (9B - 1)`.
For `j ≥ 85` and any `s` (oddness is not needed, cf. n-59aff71975),
with `B1 = 7570 + 9·2^(j+2)·s` and `B2 = 7570 + 27·2^j·s`:

* `meet1`: `T^(j+2) B1 = T^j B2` (exact pair meeting),
* `meet2`: `T^(j+2) (9B1 - 1) = T^j (9B2 - 1)` (partner meeting),
* `dyadic_tail_q_transport`: `Q P B1 ↔ Q P B2`.

Proof (`MergeExtension.iter_shift`, i.e.
`T^L (a + 2^L·u) = T^L a + 3^(odd L a)·u`): both centres
`7570` and `68129 = 9·7570 - 1` are in the `{1, 2}` cycle from
step `86` resp. `56` on, with period 2, so for every `j ≥ 85`
the centres agree two steps apart and the odd count grows by
exactly one (`centre7570`, `centre68129`); the perturbation
coefficients then match: `9·3^(o+1) = 27·3^o` and
`81·3^(o'+1) = 243·3^o'`. The `j = 85` case for the centre
`7570` is the finite check `T^85 7570 = T^87 7570 = 2`.

Not proved here: the pre-period `14 ≤ j ≤ 84` uniform statement
(the shifted meeting fails there, n-59aff71975) and the
composition into the dyadic chain's `normalized_iff`; hence no
rank transport is claimed — this is exact meeting plus `Inv P`,
proving only the equivalence, not either side's `Q`.
-/

namespace CollatzConjecture.DyadicTailQTransport

open ShadowClockFArithmetic (odd odd_add)

/-- `Q P B`: the pair comparison at `B`. -/
def Q (P : ℕ → Prop) (B : ℕ) : Prop := P B ↔ P (9 * B - 1)

/-- Odd count over two steps from `1` or `2` is one. -/
theorem odd_2_one : odd 2 1 = 1 := by decide +kernel

theorem odd_2_two : odd 2 2 = 1 := by decide +kernel

/-- Invariance iterated: `P x ↔ P (T^t x)`. -/
theorem iter_iff {P : ℕ → Prop} (hInv : ∀ x, P x ↔ P (shortcutStep x))
    (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (hInv x).trans (ih (shortcutStep x))

/-- From `T^t0 C = 1`, the orbit alternates `1, 2, 1, 2, …`. -/
theorem cycle_from_one {C t0 : ℕ} (hT : shortcutStep^[t0] C = 1) :
    ∀ m, shortcutStep^[t0 + m] C = (if m % 2 = 0 then 1 else 2) := by
  intro m
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    have hstep : shortcutStep^[t0 + (m + 1)] C
        = shortcutStep (shortcutStep^[t0 + m] C) := by
      rw [show t0 + (m + 1) = (t0 + m) + 1 by omega, Function.iterate_succ_apply']
    rw [hstep, ih]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      rw [if_pos hm, if_neg hm1]
      decide +kernel
    · have hm1 : (m + 1) % 2 = 0 := by omega
      rw [if_neg hm, if_pos hm1]
      decide +kernel

/-- Two-step agreement past the cycle entry: same centre value,
odd count up by exactly one. -/
theorem cycle_two_step {C t0 : ℕ} (hT : shortcutStep^[t0] C = 1) {j : ℕ}
    (hj : t0 ≤ j) :
    shortcutStep^[j + 2] C = shortcutStep^[j] C ∧ odd (j + 2) C = odd j C + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = t0 + m := ⟨j - t0, by omega⟩
  have hval := cycle_from_one hT m
  have hT2 : shortcutStep^[t0 + m + 2] C = shortcutStep^[t0 + m] C := by
    rw [show t0 + m + 2 = 2 + (t0 + m) by omega, Function.iterate_add_apply, hval]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]; decide +kernel
    · rw [if_neg hm]; decide +kernel
  refine ⟨hT2, ?_⟩
  rw [odd_add, hval]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]; rw [odd_2_one]
  · rw [if_neg hm]; rw [odd_2_two]

/-- Centre `7570`: two-step agreement for `j ≥ 85`
(the case `j = 85` is the finite cycle check). -/
theorem centre7570 {j : ℕ} (hj : 85 ≤ j) :
    shortcutStep^[j + 2] 7570 = shortcutStep^[j] 7570
      ∧ odd (j + 2) 7570 = odd j 7570 + 1 := by
  by_cases h85 : j = 85
  · subst h85
    have hT85 : shortcutStep^[85] 7570 = 2 := by decide +kernel
    have hT87 : shortcutStep^[87] 7570 = 2 := by decide +kernel
    refine ⟨?_, ?_⟩
    · show shortcutStep^[87] 7570 = shortcutStep^[85] 7570
      rw [hT87, hT85]
    · rw [odd_add, hT85, odd_2_two]
  · have hj86 : 86 ≤ j := by omega
    exact cycle_two_step (t0 := 86) (by decide +kernel) hj86

/-- Centre `68129 = 9·7570 - 1`: two-step agreement for `j ≥ 85`
(cycle entry at step `56`). -/
theorem centre68129 {j : ℕ} (hj : 85 ≤ j) :
    shortcutStep^[j + 2] 68129 = shortcutStep^[j] 68129
      ∧ odd (j + 2) 68129 = odd j 68129 + 1 :=
  cycle_two_step (t0 := 56) (by decide +kernel) (by omega)

/-- Lower pair meeting: `T^(j+2) B1 = T^j B2` for `j ≥ 85`. -/
theorem meet1 {j s : ℕ} (hj : 85 ≤ j) :
    shortcutStep^[j + 2] (7570 + 9 * 2 ^ (j + 2) * s)
      = shortcutStep^[j] (7570 + 27 * 2 ^ j * s) := by
  have e1 : 7570 + 9 * 2 ^ (j + 2) * s = 7570 + 2 ^ (j + 2) * (9 * s) := by ring
  have e2 : 7570 + 27 * 2 ^ j * s = 7570 + 2 ^ j * (27 * s) := by ring
  obtain ⟨hTv, hTo⟩ := centre7570 hj
  rw [e1, e2, CollatzConjecture.MergeExtension.iter_shift,
    CollatzConjecture.MergeExtension.iter_shift, hTv, hTo]
  congr 1
  rw [pow_succ]
  ring

/-- Partner pair meeting: `T^(j+2) (9B1 - 1) = T^j (9B2 - 1)` for `j ≥ 85`. -/
theorem meet2 {j s : ℕ} (hj : 85 ≤ j) :
    shortcutStep^[j + 2] (9 * (7570 + 9 * 2 ^ (j + 2) * s) - 1)
      = shortcutStep^[j] (9 * (7570 + 27 * 2 ^ j * s) - 1) := by
  have e1a : 9 * (7570 + 9 * 2 ^ (j + 2) * s) = 68129 + 1 + 2 ^ (j + 2) * (81 * s) := by
    ring
  have e2a : 9 * (7570 + 27 * 2 ^ j * s) = 68129 + 1 + 2 ^ j * (243 * s) := by ring
  have e1 : 9 * (7570 + 9 * 2 ^ (j + 2) * s) - 1 = 68129 + 2 ^ (j + 2) * (81 * s) := by
    calc 9 * (7570 + 9 * 2 ^ (j + 2) * s) - 1
        = (68129 + 1 + 2 ^ (j + 2) * (81 * s)) - 1 := by rw [e1a]
      _ = 68129 + 2 ^ (j + 2) * (81 * s) := by omega
  have e2 : 9 * (7570 + 27 * 2 ^ j * s) - 1 = 68129 + 2 ^ j * (243 * s) := by
    calc 9 * (7570 + 27 * 2 ^ j * s) - 1
        = (68129 + 1 + 2 ^ j * (243 * s)) - 1 := by rw [e2a]
      _ = 68129 + 2 ^ j * (243 * s) := by omega
  obtain ⟨hTv, hTo⟩ := centre68129 hj
  rw [e1, e2, CollatzConjecture.MergeExtension.iter_shift,
    CollatzConjecture.MergeExtension.iter_shift, hTv, hTo]
  congr 1
  rw [pow_succ]
  ring

/-- Dyadic tail transport: for `j ≥ 85`, `Q` at level `j + 2`
agrees with `Q` at level `j` with cofactor multiplied by `3`. -/
theorem dyadic_tail_q_transport {P : ℕ → Prop}
    (hInv : ∀ x, P x ↔ P (shortcutStep x)) {j s : ℕ} (hj : 85 ≤ j) (_hs : Odd s) :
    Q P (7570 + 9 * 2 ^ (j + 2) * s) ↔ Q P (7570 + 27 * 2 ^ j * s) := by
  unfold Q
  rw [iter_iff hInv (j + 2) (7570 + 9 * 2 ^ (j + 2) * s),
    iter_iff hInv (j + 2) (9 * (7570 + 9 * 2 ^ (j + 2) * s) - 1),
    iter_iff hInv j (7570 + 27 * 2 ^ j * s),
    iter_iff hInv j (9 * (7570 + 27 * 2 ^ j * s) - 1),
    meet1 hj, meet2 hj]

end CollatzConjecture.DyadicTailQTransport
