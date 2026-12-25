import Collatz.Community.Ledger.TriplingSparseWitness
import Collatz.Community.Ledger.TriplingSparseMersenneProgressions

namespace CollatzConjecture.TriplingSparseMersenneMembership
open Function TriplingSparseWitness
set_option maxRecDepth 10000

/-- The entry (12799,6912,948,512) of the original sparse certificate. -/
theorem source_witness (j : ℕ) :
    let J := 253+4374*j
    let k := (2^(J+1)-4)/27
    ∃ m : ℕ, k=948+512*m ∧ 2^J-1=12799+6912*m ∧
      ∀ i ≤ (12799+6912*m).size, 12799+6912*m ≤ shortcutStep^[i] (12799+6912*m) := by
  let a := 245+4374*j
  let J := 253+4374*j
  have eq : J=8+a := by dsimp [a,J]; omega
  have res : Nat.ModEq 27 (2^a) 50 := by
    have base : Nat.ModEq 27 (2^245) 50 := by decide
    have cycle : Nat.ModEq 27 (2^4374) 1 := by decide +kernel
    dsimp [a]; rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using base.mul (cycle.pow j)
  change 2^a%27=50%27 at res
  have big : 2^6 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  let m := (2^a-50)/27
  have am : 2^a=50+27*m := by dsimp [m]; omega
  have power : (2:ℕ)^J=12800+6912*m := by rw [eq,pow_add,am]; ring
  dsimp only
  change ∃ m : ℕ, (2^(J+1)-4)/27=948+512*m ∧ _
  refine ⟨m,by rw [pow_succ,power]; omega,by change 2^J-1=12799+6912*m; omega,?_⟩
  have size : (12799+6912*m).size ≤ J := Nat.size_le.mpr (by omega)
  intro i hi
  have le : i ≤ J := by omega
  have form : 12799+6912*m=2^J*1-1 := by omega
  rw [form,tower_prefix i J 1 le (by decide)]
  have c := Nat.mul_le_mul_right (2^(J-i)) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) i)
  rw [←pow_add,show i+(J-i)=J by omega] at c
  simp only [mul_one]; omega

theorem sparse_merger (j : ℕ) (hj : j%2048=210 ∨ j%2048=419) :
    let J := 253+4374*j
    let k := (2^(J+1)-4)/27
    let B := 10+144*k
    (∃ m : ℕ, k=948+512*m ∧ 2^J-1=12799+6912*m ∧
      ∀ i ≤ (12799+6912*m).size, 12799+6912*m ≤ shortcutStep^[i] (12799+6912*m)) ∧
    shortcutStep^[J+19] B=shortcutStep^[J+19] (9*B-1) :=
  ⟨source_witness j,TriplingSparseMersenneProgressions.published_progressions j hj⟩

end CollatzConjecture.TriplingSparseMersenneMembership
