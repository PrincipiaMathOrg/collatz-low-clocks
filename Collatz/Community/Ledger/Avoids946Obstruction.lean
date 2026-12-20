import Mathlib

/-!
# v2=9 predecessor Avoids946 obstruction: CRT core (n-5638e352b1)

The congruence core of the obstruction: a predecessor `c` with
`c % 512 = 434` and `c % 9 = 1` satisfies `c % 4608 = 946`
(since `4608 = 512 * 9`, `gcd(512,9) = 1`, and
`946 % 512 = 434`, `946 % 9 = 1`, `946 % 576 = 370`), so any
`Avoids c S 4608 946` predicate requiring `c % 4608 ≠ 946` fails.
Also `4608 ∣ S` gives `Nat.gcd S 4608 = 4608`.

Deriving `c % 512 = 434` / `c % 9 = 1` from the gate/endpoint
data, the Eligible identification, escape families, and both
row-314 callbacks are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.Avoids946Obstruction

theorem mod_4608_eq_946 {c : ℕ} (h512 : c % 512 = 434)
    (h9 : c % 9 = 1) : c % 4608 = 946 := by
  omega

theorem mod_576_eq_370 {c : ℕ} (h512 : c % 512 = 434)
    (h9 : c % 9 = 1) : c % 576 = 370 := by
  have h := mod_4608_eq_946 h512 h9
  omega

/-- Avoids946 fails: the residue is exactly 946. -/
theorem not_avoids946 {c : ℕ} (h512 : c % 512 = 434)
    (h9 : c % 9 = 1) : ¬ c % 4608 ≠ 946 := by
  rw [mod_4608_eq_946 h512 h9]
  exact fun h => h rfl

theorem gcd_eq_4608 {S : ℕ} (hS : 4608 ∣ S) :
    Nat.gcd S 4608 = 4608 :=
  Nat.gcd_eq_right hS

/-- Assembly: under the stated predecessor congruences and
`4608 ∣ S`, Avoids946 fails and the gcd is maximal. -/
theorem obstruction_core {c S : ℕ} (h512 : c % 512 = 434)
    (h9 : c % 9 = 1) (hS : 4608 ∣ S) :
    c % 4608 = 946 ∧ ¬ c % 4608 ≠ 946 ∧ Nat.gcd S 4608 = 4608 :=
  ⟨mod_4608_eq_946 h512 h9, not_avoids946 h512 h9, gcd_eq_4608 hS⟩

end CollatzConjecture.Avoids946Obstruction
