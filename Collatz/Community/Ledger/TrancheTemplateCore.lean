import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.TrancheTemplateCore

/- Abstract R6 template core for lean-5dd574ce32ec
(tranche-17 R6 template validity/period/affine).
Exact-verification note: the part text states sequence
length 47, but the printed sequence tokenises to 49
tokens in Python; the sequence itself is therefore NOT
formalised or claimed here. Proved:
(1) affine iterate formula for `f y = 729 * y + 1`:
    `f^[n] y = 729^n * y + ∑ i ∈ range n, 729^i`;
(2) period invariance interface: a validity predicate
    invariant under `y ↦ y + L` is invariant under
    `y ↦ y + L * t`;
(3) class 29 mod 36 members are odd;
(4) modulus arithmetic `746496 = 2^10 * 3^6`.
NOT proved here: tranche-17 sequence validity residues,
exact gain 472, Period 7, path/full cover, callbacks.
Collatz is not proved. -/

theorem affine_iterate (y : ℤ) (n : ℕ) :
    (fun z : ℤ => 729 * z + 1)^[n] y
      = 729 ^ n * y + ∑ i ∈ Finset.range n, (729 : ℤ) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
      have hgeom := geom_sum_mul (729 : ℤ) n
      linear_combination hgeom

theorem validity_periodic {V : ℕ → Prop} {L : ℕ}
    (hV : ∀ y, V (y + L) ↔ V y) (y t : ℕ) :
    V (y + L * t) ↔ V y := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep : y + L * (t + 1) = (y + L * t) + L := by ring
      rw [hstep, hV]
      exact ih

theorem class29_odd (t : ℕ) : Odd (29 + 36 * t) := by
  use 14 + 18 * t
  ring

theorem modulus_factor : 746496 = 2 ^ 10 * 3 ^ 6 := by norm_num

end CollatzConjecture.TrancheTemplateCore
