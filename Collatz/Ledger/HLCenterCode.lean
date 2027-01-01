import Collatz.Ledger.HLCenterRuns

/-!
# Concatenating certified affine numerators

Allows a long certificate to be checked without evaluating an
orbit of a large residue by repeated reduction.
-/

namespace CollatzConjecture.HLCenter

variable {t k e a b h : ℕ}

theorem Valid.join (p : Valid t k e) (q : Valid a b h) :
    Valid (t+a) (k+b) (3^b*e + 2^t*h) := by
  intro x y v
  have eq : 2^t*(2^a*y) = 3^b*(3^k*x+e)+2^t*h := by
    rw [pow_add,pow_add] at v
    linear_combination v
  have l : 2^t ∣ 3^b*(3^k*x+e) :=
    (Nat.dvd_add_left (dvd_mul_right _ h)).mp (eq ▸ dvd_mul_right _ (2^a*y))
  have cp : Nat.Coprime (2^t) (3^b) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨z,w⟩ := cp.dvd_of_dvd_mul_left l
  have f : 2^a*y=3^b*z+h := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^t by positivity)
    rw [eq,w]
    ring
  exact (p x z w.symm).join (q z y f)

theorem bit0 : Valid 1 0 0 := certify 0 (by decide) (by decide) (by decide)
theorem bit1 : Valid 1 1 1 := one_valid

theorem check_code {w : List Bool} {a b h : ℕ}
    (read : w.foldl (fun (s : ℕ × ℕ × ℕ) u =>
        (s.1+1,s.2.1+(if u then 1 else 0),if u then 3*s.2.2+2^s.1 else s.2.2))
        (0,0,0) = (a,b,h)) : Valid a b h := by
  let readBit := fun (s : ℕ × ℕ × ℕ) (u : Bool) =>
    (s.1+1,s.2.1+(if u then 1 else 0),if u then 3*s.2.2+2^s.1 else s.2.2)
  have aux (l : List Bool) (s : ℕ × ℕ × ℕ) (good : Valid s.1 s.2.1 s.2.2) :
      Valid (l.foldl readBit s).1 (l.foldl readBit s).2.1 (l.foldl readBit s).2.2 := by
    induction l generalizing s with
    | nil => exact good
    | cons u tail ih =>
      apply ih
      cases u
      · simpa [readBit] using good.join bit0
      · simpa [readBit] using good.join bit1
  have ini : Valid 0 0 0 := certify 0 (by decide) (by decide) (by decide)
  have ans := aux w (0,0,0) ini
  change w.foldl readBit (0,0,0)=(a,b,h) at read
  rw [read] at ans
  exact ans

#print axioms Valid.join
#print axioms bit0
#print axioms bit1
#print axioms check_code

end CollatzConjecture.HLCenter
