import Collatz.Ledger.MixedResiduesMore

namespace OperatorCertificate

/-- Annealed mod-144 target for lift `r + e*144`, e ∈ {0,1}. -/
def tgt (r e : ℕ) : ℕ :=
  (if (r + e * 144) % 2 = 0 then (r + e * 144) / 2
   else (3 * (r + e * 144) + 1) / 2) % 144

def o4 : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 3 | 10 => 1 | 11 => 3 | 12 => 2 | 13 => 2 | 14 => 3 | _ => 4

def vhat (r : ℕ) : ℕ :=
  match o4 (r % 16) with
  | 0 => 111 | 1 => 192 | 2 => 333 | 3 => 577 | _ => 1000

/-- Closed class: residues not divisible by 3 stay not divisible by 3. -/
theorem closed_class : ∀ r < 144, r % 3 ≠ 0 →
    tgt r 0 % 3 ≠ 0 ∧ tgt r 1 % 3 ≠ 0 := by decide

/-- Transient class targets land in residues 0 or 2 mod 3. -/
theorem transient_class : ∀ r < 144, r % 3 = 0 →
    (tgt r 0 % 3 = 0 ∨ tgt r 0 % 3 = 2) ∧
    (tgt r 1 % 3 = 0 ∨ tgt r 1 % 3 = 2) := by decide

/-- Alpha=1 twisted eigenvector, integer form:
    w(r) * (v(t0)+v(t1))/2 = v(r), v = 3^(o4 (r%16)),
    w = 1/2 even, 3/2 odd.  Cross-multiplied by 4. -/
theorem twisted_eigen_alpha1 : ∀ r < 144,
    (if r % 2 = 0 then 1 else 3) *
      (3 ^ o4 (tgt r 0 % 16) + 3 ^ o4 (tgt r 1 % 16))
      = 4 * 3 ^ o4 (r % 16) := by decide

/-- Rational contraction certificate at alpha=1/2, integer form:
    w(r)*(vhat(t0)+vhat(t1))/2 ≤ (497/512)*vhat(r),
    w = 71/100 even, 123/100 odd.  Cross-multiplied. -/
theorem rational_certificate : ∀ r < 144,
    (if r % 2 = 0 then 71 else 123) * 512 *
      (vhat (tgt r 0) + vhat (tgt r 1))
      ≤ 497 * 200 * vhat r := by decide

#print axioms closed_class
#print axioms twisted_eigen_alpha1
#print axioms rational_certificate

end OperatorCertificate
