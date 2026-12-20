import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.RayCrtIntersection

/-- CRT intersection for certificate screens: residue conditions
modulo coprime moduli (e.g. a Paid screen modulus and an H600
descent-certificate modulus, supplied as explicit hypotheses)
are simultaneously realised.  Hence a bounded-clock ray cannot
be obstructed by incompatible residues alone when the moduli
are coprime; any obstruction must come from the certificates
themselves. -/
theorem crt_intersection {m n a b : ℕ} (h : Nat.Coprime m n) :
    ∃ x : ℕ, x % m = a % m ∧ x % n = b % n := by
  exact ⟨(Nat.chineseRemainder h a b).1,
    (Nat.chineseRemainder h a b).2.1,
    (Nat.chineseRemainder h a b).2.2⟩

/-- Dyadic/ternary screen form: a binary screen residue and a
ternary screen residue are always simultaneously realised. -/
theorem crt_dyadic_ternary {a b r s : ℕ} :
    ∃ x : ℕ, x % 2 ^ a = r % 2 ^ a ∧ x % 3 ^ b = s % 3 ^ b := by
  have h : Nat.Coprime (2 ^ a) (3 ^ b) := by
    apply Nat.Coprime.pow
    norm_num
  exact crt_intersection h (a := r) (b := s)

end CollatzConjecture.RayCrtIntersection
