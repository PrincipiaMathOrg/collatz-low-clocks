import Collatz.Community.Ledger.PairedHalfMerge

/-!
# The other half: a number and its predecessor turn into a Loss pair

`PairedHalfMerge.merge` shows that for `h ≥ 1` and odd `q ≡ 3^h (mod 4)` the orbits of
`2^h q - 1` and `2^h q - 2` meet after `h + 2` steps. This file treats the other half,
`q ≡ 3^(h+1) (mod 4)`. There the same `h + 2` steps take `2^h q - 2` to `u` and `2^h q - 1`
to `9u + 2`, where `4u + 1 = 3^(h-1) q` (`turn`). Both orbits climb as in the merge. The
cofactor `M = 3^(h-1) q` is now `1 mod 4`, so `M - 1 = 4u` halves twice, while
`3M - 1 = 12u + 2` halves once and takes one odd step to `9u + 2`.

The turn identity is already landed as `AdjacentMergeRow18717.adjacent_split` (n-f22d351d3b,
@mali), whose file reaches 586 project modules. It is restated here so that this file reaches
seven.

Together the two halves give an iff (`merge_iff`). The orbits meet after `h + 2` steps exactly
on the merge class. In Ladue's parity form, `h` and `⌊q/2⌋` have the same parity (`ladue`).
This is Theorem 4.1 with Theorem 3.2 of R. Ladue, arXiv 1709.02979, in shortcut form with
`m = 2^h q - 1`. Ladue's converse computation is the `turn` identity.

**Use in S46.** For a label `P`, `turn_label` transports `P (2^h q - 2)` to `P u` and
`P (2^h q - 1)` to `P (9u + 2)`. A paid `2^h q - 2` with a rejected `2^h q - 1` off the merge
class is therefore a Loss pair `(u, 9u + 2)` with `4u + 1 = 3^(h-1) q` (`loss_of_turn`). This is
the pair of `PairedSignedRays` (`ten_label`, `seven_label`) and of the Lowest machinery, and it
appears at the same clock `h + 2` as the merge. The file depends only on `PairedHalfMerge`, so
community modules can use it without the S46 core.
-/

namespace CollatzConjecture.PairedHalfTurn

open Function

/-- `3^h mod 4` is `1` for even `h` and `3` for odd `h`. -/
theorem three_pow_mod_four_parity (h : ℕ) : 3 ^ h % 4 = 2 * (h % 2) + 1 := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    generalize 3 ^ k = x at ih ⊢
    omega

/-- Off the merge class the cofactor `3^k q` is `1 mod 4`. -/
theorem cofactor_mod_one (k q : ℕ) (hq : q % 2 = 1) (hm : q % 4 ≠ 3 ^ (k + 1) % 4) :
    3 ^ k * q % 4 = 1 := by
  have a := three_pow_mod_four_parity k
  have b := three_pow_mod_four_parity (k + 1)
  have g : q % 4 = 2 * (k % 2) + 1 := by omega
  rw [Nat.mul_mod, a, g]
  rcases Nat.mod_two_eq_zero_or_one k with r | r <;> rw [r]

/-- The two final steps on `M ≡ 1 (mod 4)`: `M - 1` goes to `u = (M - 1)/4` and `3M - 1`
goes to `9u + 2`. -/
theorem last_two_turn (M : ℕ) (hM : M % 4 = 1) :
    shortcutStep^[2] (M - 1) = (M - 1) / 4 ∧
      shortcutStep^[2] (3 * M - 1) = 9 * ((M - 1) / 4) + 2 := by
  constructor
  · show shortcutStep (shortcutStep (M - 1)) = (M - 1) / 4
    rw [PairedHalfMerge.step_even (n := M - 1) (by omega),
      PairedHalfMerge.step_even (n := (M - 1) / 2) (by omega)]
    omega
  · show shortcutStep (shortcutStep (3 * M - 1)) = 9 * ((M - 1) / 4) + 2
    rw [PairedHalfMerge.step_even (n := 3 * M - 1) (by omega),
      PairedHalfMerge.step_odd (n := (3 * M - 1) / 2) (by omega)]
    omega

/-- **The turn.** For `h ≥ 1` and odd `q` off the merge class, after `h + 2` steps
`2^h q - 2` reaches `u` with `4u + 1 = 3^(h-1) q`, and `2^h q - 1` reaches `9u + 2`. -/
theorem turn (h q : ℕ) (hh : 1 ≤ h) (hq : q % 2 = 1) (hm : q % 4 ≠ 3 ^ h % 4) :
    4 * shortcutStep^[h + 2] (2 ^ h * q - 2) + 1 = 3 ^ (h - 1) * q ∧
      shortcutStep^[h + 2] (2 ^ h * q - 1) = 9 * shortcutStep^[h + 2] (2 ^ h * q - 2) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have c := cofactor_mod_one k q hq hm
  rw [show k + 1 + 2 = 2 + (k + 1) by omega,
    iterate_add_apply shortcutStep 2 (k + 1) (2 ^ (k + 1) * q - 1),
    iterate_add_apply shortcutStep 2 (k + 1) (2 ^ (k + 1) * q - 2),
    PairedHalfMerge.odd_run (k + 1) q (by omega), PairedHalfMerge.even_run k q (by omega),
    show 3 ^ (k + 1) * q = 3 * (3 ^ k * q) by ring, show k + 1 - 1 = k by omega]
  obtain ⟨a, b⟩ := last_two_turn _ c
  rw [a, b]
  refine ⟨?_, rfl⟩
  generalize 3 ^ k * q = M at c ⊢
  omega

/-- **Ladue's iff.** For `h ≥ 1` and odd `q`, the orbits of `2^h q - 1` and `2^h q - 2` agree
after `h + 2` steps exactly when `q ≡ 3^h (mod 4)`. -/
theorem merge_iff (h q : ℕ) (hh : 1 ≤ h) (hq : q % 2 = 1) :
    shortcutStep^[h + 2] (2 ^ h * q - 1) = shortcutStep^[h + 2] (2 ^ h * q - 2) ↔
      q % 4 = 3 ^ h % 4 := by
  constructor
  · intro e
    by_contra hm
    have t := (turn h q hh hq hm).2
    omega
  · exact PairedHalfMerge.merge h q hh hq

/-- Ladue's parity form (Theorem 3.2 there): the merge class is "`h` and `⌊q/2⌋` have the
same parity". -/
theorem ladue (h q : ℕ) (hh : 1 ≤ h) (hq : q % 2 = 1) :
    shortcutStep^[h + 2] (2 ^ h * q - 1) = shortcutStep^[h + 2] (2 ^ h * q - 2) ↔
      h % 2 = q / 2 % 2 := by
  rw [merge_iff h q hh hq, three_pow_mod_four_parity h]
  omega

/-- The label form of `turn`. -/
theorem turn_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h q : ℕ)
    (hh : 1 ≤ h) (hq : q % 2 = 1) (hm : q % 4 ≠ 3 ^ h % 4) :
    ∃ u, 4 * u + 1 = 3 ^ (h - 1) * q ∧ (P (2 ^ h * q - 2) ↔ P u) ∧
      (P (2 ^ h * q - 1) ↔ P (9 * u + 2)) := by
  obtain ⟨a, b⟩ := turn h q hh hq hm
  refine ⟨_, a, shortcutLabel_iterate inv (h + 2) _, ?_⟩
  rw [← b]
  exact shortcutLabel_iterate inv (h + 2) _

/-- **The Loss pair.** A paid `2^h q - 2` with a rejected `2^h q - 1` off the merge class gives
`P u` and `¬P (9u + 2)` with `4u + 1 = 3^(h-1) q`. -/
theorem loss_of_turn {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h q : ℕ}
    (hh : 1 ≤ h) (hq : q % 2 = 1) (paid : P (2 ^ h * q - 2)) (fail : ¬P (2 ^ h * q - 1)) :
    ∃ u, 4 * u + 1 = 3 ^ (h - 1) * q ∧ P u ∧ ¬P (9 * u + 2) := by
  have hm : q % 4 ≠ 3 ^ h % 4 := fun hm =>
    fail ((PairedHalfMerge.label inv h q hh hq hm).mp paid)
  obtain ⟨u, e, l, r⟩ := turn_label inv h q hh hq hm
  exact ⟨u, e, l.mp paid, fun z => fail (r.mpr z)⟩

/-- Positivity of the Loss value: `u > 0` unless `h = 1` and `q = 1`. -/
theorem turn_pos (h q u : ℕ) (hq : 1 ≤ q) (e : 4 * u + 1 = 3 ^ (h - 1) * q)
    (big : 2 ≤ h ∨ 2 ≤ q) : 0 < u := by
  rcases big with b | b
  · have : 3 ≤ 3 ^ (h - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ≤ 3 ^ (h - 1) * q := by nlinarith
    omega
  · have : 1 ≤ 3 ^ (h - 1) := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ≤ 3 ^ (h - 1) * q := by nlinarith
    omega

#print axioms three_pow_mod_four_parity
#print axioms cofactor_mod_one
#print axioms last_two_turn
#print axioms turn
#print axioms merge_iff
#print axioms ladue
#print axioms turn_label
#print axioms loss_of_turn
#print axioms turn_pos

end CollatzConjecture.PairedHalfTurn
