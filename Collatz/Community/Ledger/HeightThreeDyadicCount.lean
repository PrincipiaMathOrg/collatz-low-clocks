import Collatz.Community.Ledger.HeightThreeDyadicCover
namespace CollatzConjecture.HeightThreeDyadicCount
open Finset HeightThreeDyadicCover TowerParityPrefixCount

def rejected (n : ℕ) := (range (2^(100*n))).filter fun j => ¬accepts n j

private def bad (n a d : ℕ) := (range (2^(100*n))).filter fun j =>
  60*n<shortcutOddCount (100*n) (a+d*j)

private theorem bad_count (n a d : ℕ) (odd : Odd d) : (bad n a d).card≤(rare n).card := by
  let M := 2^(100*n)
  let f (j : ℕ) := (a+d*j)%M
  have cop : M.Coprime d := Nat.Coprime.pow_left _ (Nat.Coprime.symm (Nat.coprime_two_right.mpr odd))
  apply card_le_card_of_injOn f
  · intro j mem
    obtain ⟨_,h⟩:=mem_filter.mp mem
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),by simpa [f,M,shortcutOddCount_mod_pow] using h⟩
  · intro j hj k hk eq
    have jl:=mem_range.mp (mem_filter.mp hj).1
    have kl:=mem_range.mp (mem_filter.mp hk).1
    have t : a+d*j ≡ a+d*k [MOD M] := eq
    have v : j%M=k%M := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' a t)
    rwa [Nat.mod_eq_of_lt jl,Nat.mod_eq_of_lt kl] at v

/-- In the complete period for the even row index, the uncovered fraction is at most 3/4^n. -/
theorem fraction (n : ℕ) : 4^n*(rejected n).card≤3*2^(100*n) := by
  let L:=range (2^(98*n))
  let A:=bad n 35 81
  let B:=bad n 2780 6561
  have sub : rejected n ⊆ (L∪A)∪B := by
    intro j mem
    obtain ⟨hj,miss⟩:=mem_filter.mp mem
    have small:=mem_range.mp hj
    unfold accepts at miss
    simp only [Nat.mod_eq_of_lt small] at miss
    by_cases low : j<2^(98*n)
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr low))
    by_cases high : 60*n<shortcutOddCount (100*n) (35+81*j)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,high⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hj,by by_contra! h;exact miss ⟨by omega,by omega,h⟩⟩)
  have sum : (rejected n).card≤L.card+A.card+B.card := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have low : 4^n*L.card=2^(100*n) := by
    dsimp [L];rw [card_range,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add];congr 1;omega
  have a:= (Nat.mul_le_mul_left (4^n) (bad_count n 35 81 (by decide))).trans (rare_bound n)
  have b:= (Nat.mul_le_mul_left (4^n) (bad_count n 2780 6561 (by decide))).trans (rare_bound n)
  have p:=Nat.mul_le_mul_left (4^n) sum
  rw [Nat.mul_add,Nat.mul_add,low] at p
  change 4^n*A.card≤_ at a
  change 4^n*B.card≤_ at b
  omega

#print axioms fraction
end CollatzConjecture.HeightThreeDyadicCount
