import Collatz.Community.Ledger.ThreeHeightSixPositiveResidual

/-! Fixed ordinary charts for row 224 and a retained-314 comparison between two children. -/

namespace CollatzConjecture.ThreeArithmeticCofactorCharts

open ThreeHeightSixPositiveResidual (Q)

private theorem telescope (A B C : Prop) :
    (A ↔ C) ↔ ((A ↔ B) ↔ (B ↔ C)) := by
  classical
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha, hb, hc]

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem clock (m c d o f i z j : ℕ)
    (values : shortcutStep^[m] c = d ∧ ThreeGradeLadder.oddc m c = o ∧
      i = 2^m*f ∧ z = 3^o*f) :
    P (c+i*j) ↔ P (d+z*j) := by
  obtain ⟨run, odd, hin, hout⟩ := values
  simpa only [run, odd, hin, hout, Nat.mul_assoc] using
    (ThreeGradeLadder.affine_run hp m c (f*j))

/-- The literal row-224 comparison at every index. -/
theorem row224_iff_negative_one (k : ℕ) :
    Q P (244+288*k) ↔ (P (433+512*k) ↔ P (3*(433+512*k)-1)) := by
  have lower := clock hp 4 433 244 2 32 512 288 k (by decide)
  have upper := clock hp 5 2195 1853 3 81 2592 2187 k (by decide)
  have other := clock hp 9 1298 1853 6 3 1536 2187 k (by decide)
  change (P (244+288*k) ↔ P (9*(244+288*k)-1)) ↔ _
  rw [show 9*(244+288*k)-1=2195+2592*k by omega,
      show 3*(433+512*k)-1=1298+1536*k by omega, lower, upper, other]

/-- The height-six row-224 specialization at its original parameter. -/
theorem height6_iff_negative_one (t : ℕ) :
    Q P (2836+4608*t) ↔ (P (5041+8192*t) ↔ P (3*(5041+8192*t)-1)) := by
  have b : 244+288*(9+16*t)=2836+4608*t := by ring
  have n : 433+512*(9+16*t)=5041+8192*t := by ring
  simpa only [b, n] using (row224_iff_negative_one hp (9+16*t))

/-- One wide phase-four split, including both strict child inequalities. -/
theorem phase4_split
    (low314 : ∀ z : ℕ, ¬ 2^26 ∣ 46+162*z → Q P (82+288*z)) (j : ℕ) :
    (Q P (175+1296*j) ↔ (Q P (137+1024*j) ↔ Q P (22+162*j))) ∧
      137+1024*j < 175+1296*j ∧ 22+162*j < 175+1296*j := by
  have fee : ¬ 2^26 ∣ 46+162*(17+128*j) := by
    intro hd
    have small : 32 ∣ 46+162*(17+128*j) := dvd_trans (by decide : 32 ∣ (2:ℕ)^26) hd
    omega
  have gate := low314 (17+128*j) fee
  change P (82+288*(17+128*j)) ↔ P (9*(82+288*(17+128*j))-1) at gate
  rw [show 82+288*(17+128*j)=4978+36864*j by ring,
      show 9*(4978+36864*j)-1=44801+331776*j by omega] at gate
  have lower := clock hp 6 137 175 4 16 1024 1296 j (by decide)
  have middle := clock hp 9 1232 22 2 18 9216 162 j (by decide)
  have gateLower := clock hp 11 4978 197 4 18 36864 1458 j (by decide)
  have gateUpper := clock hp 12 44801 886 4 81 331776 6561 j (by decide)
  have parentUpper := clock hp 4 1574 886 2 729 11664 6561 j (by decide)
  have upper := parentUpper.trans (gateUpper.symm.trans (gate.symm.trans gateLower))
  refine ⟨?_, by omega, by omega⟩
  change (P (175+1296*j) ↔ P (9*(175+1296*j)-1)) ↔
    ((P (137+1024*j) ↔ P (9*(137+1024*j)-1)) ↔
      (P (22+162*j) ↔ P (9*(22+162*j)-1)))
  rw [show 9*(175+1296*j)-1=1574+11664*j by omega,
      show 9*(137+1024*j)-1=1232+9216*j by omega,
      show 9*(22+162*j)-1=197+1458*j by omega, lower, middle, upper]
  exact telescope _ _ _

end CollatzConjecture.ThreeArithmeticCofactorCharts
