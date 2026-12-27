import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseEighthCore

/- Repunit ninth staged slice mod 4096
(part lean-d8d5eb25c744). Staged-remainder disclosed.
Order divides 1024; -13 at residue 581 only in
period; 5-mod-16 lifts exact, none -13.
NOT established: repunit states, separation,
correction bounds, transfer. Not proved. -/

namespace CollatzConjecture.RepunitPointwiseNinthCore

theorem three_pow_1024_mod4096 :
    (3 : ZMod 4096) ^ 1024 = 1 := by decide

theorem three_pow_reduce4096 (k r : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + r)
      = (3 : ZMod 4096) ^ r := by
  rw [pow_add, pow_mul, three_pow_1024_mod4096,
    one_pow, one_mul]

theorem class5_values_mod4096 (k : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + 5) = 243
    ∧ (3 : ZMod 4096) ^ (1024 * k + 37) = 1139
    ∧ (3 : ZMod 4096) ^ (1024 * k + 69) = 2035
    ∧ (3 : ZMod 4096) ^ (1024 * k + 101) = 2931
    ∧ (3 : ZMod 4096) ^ (1024 * k + 133) = 3827
    ∧ (3 : ZMod 4096) ^ (1024 * k + 165) = 627
    ∧ (3 : ZMod 4096) ^ (1024 * k + 197) = 1523
    ∧ (3 : ZMod 4096) ^ (1024 * k + 229) = 2419
    ∧ (3 : ZMod 4096) ^ (1024 * k + 581) = -13 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [three_pow_reduce4096] <;> decide

theorem separation_thirtysecond {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 32)
    (hf : |f| < 31 * (13 * 3 ^ S) / 32) :
    a + e ≠ b + f := by
  intro h
  have h1 : |a - b| = |f - e| := by
    have hfe : a - b = f - e := by linarith
    rw [hfe]
  have h2 : |f - e| ≤ |f| + |e| := by
    calc |f - e| ≤ |f| + |-e| := abs_add_le f (-e)
      _ = |f| + |e| := by rw [abs_neg]
  have hpos : (0 : ℝ) < 13 * 3 ^ S := by positivity
  linarith

end CollatzConjecture.RepunitPointwiseNinthCore
