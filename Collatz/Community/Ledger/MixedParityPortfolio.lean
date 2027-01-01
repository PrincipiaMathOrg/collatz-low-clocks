import Collatz.Community.Ledger.MixedParityMesh
namespace CollatzConjecture.MixedParityPortfolio
open Finset MixedParityMesh MixedParityEnergy

def half (n : ℕ) := 2^(cut n-1)
def eligible (n : ℕ) := (Ico (half n) (2^(cut n))).filter fun v=>v%9=1
def good (A c D z n : ℕ) := eligible n \ both A c D z n

private theorem split {n : ℕ} (pos : 0 < n) : 2^(cut n)=2*half n := by
  have eq : cut n=(cut n-1)+1 := by unfold cut;omega
  conv_lhs => rw [eq,pow_succ]
  rw [Nat.mul_comm];rfl

theorem eligible_count {n : ℕ} (np : 0 < n) : half n≤9*(eligible n).card+18 := by
  let q:=(half n-9)/9
  let f:=fun i=>1+9*((half n+8)/9+i)
  have bound : (range q).card≤(eligible n).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have small:=mem_range.mp hi
      have d:=split np
      dsimp [q] at small;apply mem_filter.mpr;dsimp [f];exact ⟨mem_Ico.mpr (by omega),by omega⟩
    intro i _ j _ eq;dsimp [f] at eq;omega
  rw [card_range] at bound;dsimp [q] at bound;omega

theorem count {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (large : 2^22≤n) :
    2^(cut n)≤24*(good A c D z n).card := by
  have pos : 0 < n := by omega
  have loss:=total oa od c z large
  have pop:=eligible_count pos
  have twice:=split pos
  have low:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold cut;omega : 12≤cut n-1)
  change 4096≤half n at low
  have remain : (eligible n).card≤(good A c D z n).card+(both A c D z n).card := by
    rw [good,card_sdiff_add_card];exact card_le_card (subset_union_left ..)
  omega

attribute [local irreducible] mesh both eligible

theorem read {A c D z n v : ℕ} (np : 0 < n) (mem : v∈good A c D z n) :
    half n≤v ∧ v<2^(cut n) ∧ v%9=1 ∧ ∀ h ≤ cut n,
      (c≤A*v → |score h (A*v-c)|≤2*n) ∧ (z≤D*v → |score h (D*v-z)|≤2*n) := by
  change v∈eligible n \ both A c D z n at mem
  obtain ⟨inside,free⟩:=mem_sdiff.mp mem
  unfold eligible at inside
  obtain ⟨interval,one⟩:=mem_filter.mp inside
  obtain ⟨lo,hi⟩:=mem_Ico.mp interval
  refine ⟨lo,hi,one,?_⟩;intro h time
  unfold both at free
  have offA : v∉mesh A c n := fun q=>free (mem_union_left _ q)
  have offD : v∉mesh D z n := fun q=>free (mem_union_right _ q)
  exact ⟨fun ok=>control np hi ok offA time,fun ok=>control np hi ok offD time⟩

theorem cover {v n : ℕ} (np : 0 < n) (lo : half n≤v) : 2^(cut n)≤2*v := by
  have eq:=split np;omega

#print axioms count
#print axioms read
end CollatzConjecture.MixedParityPortfolio
