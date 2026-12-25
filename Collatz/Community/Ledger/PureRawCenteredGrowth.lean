import Collatz.Community.Ledger.PureRawIntermediateModes
import Collatz.Community.Ledger.PureRawInverseComposition

namespace CollatzConjecture.PureRawCenteredGrowth
open PureRawInverseComposition

set_option maxHeartbeats 12000000

def clock (b : Block) (i : Fin 5) (k : ℕ) :=
  b.clock + PureRawIntermediateModes.clock i k

def weightPower (b : Block) (i : Fin 5) (k : ℕ) :=
  b.weightPower + PureRawIntermediateModes.weightPower i k

def deficit (b : Block) (i : Fin 5) (k : ℕ) :=
  PureRawIntermediateModes.modulus i k * PureRawInverseComposition.deficit [b] +
    PureRawIntermediateModes.intercept i k * b.weight

private def growing (b : Block) (i : Fin 5) (k : ℕ) :=
  33412 * (3 : ℕ) ^ (b.weightPower + (PureRawIntermediateModes.suffix i).power + k)

private def stable (b : Block) (i : Fin 5) :=
  (2 : ℕ) ^ (15 + (PureRawIntermediateModes.suffix i).clock) *
    PureRawInverseComposition.deficit [b] +
    (PureRawIntermediateModes.suffix i).offset * 2^15 * b.weight

theorem clockExtend (b : Block) (i : Fin 5) (k j : ℕ) :
    clock b i (k+j) = clock b i k+j := by
  unfold clock PureRawIntermediateModes.clock
  omega

theorem weightExtend (b : Block) (i : Fin 5) (k j : ℕ) :
    weightPower b i (k+j) = weightPower b i k+j := by
  unfold weightPower PureRawIntermediateModes.weightPower
  omega

private theorem deficitDecompose (b : Block) (i : Fin 5) (k : ℕ) :
    deficit b i k = stable b i * 2^k + growing b i k := by
  unfold deficit growing stable PureRawIntermediateModes.modulus PureRawIntermediateModes.clock
    PureRawIntermediateModes.intercept PureRawIntermediateModes.Suffix.weight Block.weight
  rw [show 15+k+(PureRawIntermediateModes.suffix i).clock=
      (15+(PureRawIntermediateModes.suffix i).clock)+k by omega]
  rw [pow_add (2 : ℕ) _ k, pow_add (2 : ℕ) 15 k,
    pow_add (3 : ℕ) _ k, pow_add (3 : ℕ) b.weightPower]
  ring

theorem deficitBound (b : Block) (i : Fin 5) (k j : ℕ) :
    deficit b i (k+j) ≤ 3^j * deficit b i k := by
  rw [deficitDecompose b i (k+j),deficitDecompose b i k]
  unfold growing
  rw [pow_add (2 : ℕ) k j]
  rw [show b.weightPower+(PureRawIntermediateModes.suffix i).power+(k+j)=
      (b.weightPower+(PureRawIntermediateModes.suffix i).power+k)+j by omega]
  rw [pow_add (3 : ℕ) _ j, Nat.mul_add]
  have ordered : (2 : ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
  refine Nat.add_le_add ?_ ?_
  · calc
      _ = (stable b i * 2^k)*2^j := by ring
      _ ≤ (stable b i * 2^k)*3^j := Nat.mul_le_mul_left _ ordered
      _ = _ := by ring
  · exact le_of_eq (by ring)

/-- The same coarse phase works for every longer centered run once the
growing part of the deficit is divisible by its modulus. -/
theorem phaseExtend (b : Block) (i : Fin 5) (k j coarse seed : ℕ)
    (depth : coarse+9 ≤ weightPower b i k)
    (phase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+clock b i k+66*seed)) (deficit b i k)) :
    Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+clock b i (k+j)+66*seed)) (deficit b i (k+j)) := by
  let M := (9:ℕ)*3^coarse
  have modulus : M = 3^(coarse+2) := by unfold M; rw [pow_add]; ring
  have termDiv (l : ℕ) (h : k≤l) : M ∣ growing b i l := by
    unfold weightPower PureRawIntermediateModes.weightPower at depth
    rw [modulus]
    unfold growing
    exact (Nat.pow_dvd_pow 3 (by omega : coarse+2≤b.weightPower+(PureRawIntermediateModes.suffix i).power+l)).mul_left _
  have residual : Nat.ModEq M (2^j * deficit b i k) (deficit b i (k+j)) := by
    change (2^j * deficit b i k)%M=(deficit b i (k+j))%M
    rw [deficitDecompose b i k,deficitDecompose b i (k+j),Nat.mul_add]
    rw [Nat.add_mod (2^j*(stable b i*2^k)) (2^j*growing b i k),
      Nat.add_mod (stable b i*2^(k+j)) (growing b i (k+j))]
    rw [Nat.mod_eq_zero_of_dvd ((termDiv k (by omega)).mul_left _),
      Nat.mod_eq_zero_of_dvd (termDiv (k+j) (by omega))]
    simp only [Nat.add_zero,Nat.mod_mod,pow_add (2 : ℕ) k j]
    congr 1
    ring
  have lhs : (2:ℕ)^(812+clock b i (k+j)+66*seed) =
      2^j * 2^(812+clock b i k+66*seed) := by
    rw [clockExtend,show 812+(clock b i k+j)+66*seed=j+(812+clock b i k+66*seed) by omega,pow_add]
  rw [lhs]
  exact (phase.mul_left (2^j)).trans residual

#print axioms clockExtend
#print axioms weightExtend
#print axioms deficitBound
#print axioms phaseExtend

end CollatzConjecture.PureRawCenteredGrowth
