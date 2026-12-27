import Mathlib.Tactic

/-
Sparse X donor finite check, u = V diagonal: definitions and
sharp attainers.

Exact enumeration (Python, Fractions; code in part update /
research note) of the restricted diagonal: 4865 X triples +
17 B triples = 4882, all with Sval ≠ 0 and
v3(Sval) ≤ -5 (X) / ≤ -11 (B), maxima attained at
([1,4], m=2, S=214/243), ([1,5], m=3, S=137/243),
([0,2,3,15], m=9, S=138013/177147).

This file lands the definitions (per xdonor.md §6), the count
arithmetic, and the three sharp attainer valuations in Lean.
The full 4882-triple kernel certificate is delegated.
-/

namespace SparseXDonorFinite

/-- Slope α = 2^(E+m-1)/3^m (X) resp. 2^(E+m+1)/3^m (B). -/
def alphaVal (tau : Bool) (E m : ℕ) : ℚ :=
  (2 : ℚ) ^ ((E : ℤ) + m + (if tau then -1 else 1)) / (3 : ℚ) ^ (m : ℤ)

/-- S = α + β = v(1) for even-position list `t`, depth `m`. -/
def Sval (tau : Bool) (t : List ℕ) (m : ℕ) : ℚ :=
  let E := t.length
  let sh : ℤ := if tau then 3 else 1
  let sum : ℚ := (t.zipIdx.map fun p =>
      (2 : ℚ) ^ p.1 / (3 : ℚ) ^ ((p.1 : ℤ) - (p.2 + 1) + sh)).sum
  (if tau then (-10 - sum + 4160 * 2 ^ ((E : ℤ) + m - 1) / 3 ^ ((m : ℤ) + 3))
          else (-11 - sum + 4160 * 2 ^ ((E : ℤ) + m + 1) / 3 ^ ((m : ℤ) + 3))) / 144

/-- Φ = Σ_j 2^j (3/2)^(sE - s_j), s_j = t_j - j. -/
def Phi (t : List ℕ) : ℚ :=
  let sE : ℤ := ((t.getLast?.getD 0 : ℕ) : ℤ) - t.length
  (t.zipIdx.map fun p =>
    (2 : ℚ) ^ (p.2 + 1) * (3 / 2 : ℚ) ^ (sE - ((p.1 : ℤ) - (p.2 + 1)))).sum

/-- Restricted diagonal count: 4865 X + 17 B = 4882. -/
theorem diagonal_count : 4865 + 17 = 4882 := by norm_num

/-- Sharp X attainer 1: t = [1,4], m = 2, S = 214/243. -/
theorem attainer_X1 : Sval true [1, 4] 2 = 214 / 243 := by
  norm_num [Sval]

/-- Sharp X attainer 2: t = [1,5], m = 3, S = 137/243. -/
theorem attainer_X2 : Sval true [1, 5] 3 = 137 / 243 := by
  norm_num [Sval]

/-- Sharp B attainer: t = [0,2,3,15], m = 9, S = 138013/177147. -/
theorem attainer_B : Sval false [0, 2, 3, 15] 9 = 138013 / 177147 := by
  norm_num [Sval]

/-- Numerators coprime to 3 (cleared-integer non-divisibility). -/
theorem attainer_numerators :
    ¬ (3 ∣ 214) ∧ ¬ (3 ∣ 137) ∧ ¬ (3 ∣ 138013) := by
  decide

/-- Denominators are exactly 3^5 and 3^11. -/
theorem attainer_denominators : (3 : ℕ) ^ 5 = 243 ∧ (3 : ℕ) ^ 11 = 177147 := by
  norm_num

end SparseXDonorFinite
