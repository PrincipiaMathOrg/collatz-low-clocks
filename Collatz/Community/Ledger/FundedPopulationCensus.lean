import Collatz.Community.Ledger.MixedParityMesh
namespace CollatzConjecture.FundedPopulationCensus
open Finset MixedParityMesh MixedParityEnergy

def band (n : ℕ) := (range (2^(cut n))).filter fun v => 3*2^(cut n)≤4*v ∧ v%27=1
def kept (A c D z n : ℕ) := band n \ both A c D z n

theorem band_size (n : ℕ) : 2^(cut n)≤108*(band n).card+216 := by
  let Y:=2^(cut n)
  let M:=(Y-108)/108
  let f:=fun i=>1+27*((3*Y+107)/108+i)
  have inc : (range M).card≤(band n).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have sm:=mem_range.mp hi
      dsimp [M] at sm
      apply mem_filter.mpr
      change f i∈range Y ∧ 3*Y≤4*f i ∧ f i%27=1
      dsimp [f];exact ⟨mem_range.mpr (by omega),by omega,by omega⟩
    intro i _ j _ eq;dsimp [f] at eq;omega
  rw [card_range] at inc;change Y≤_;dsimp [M] at inc;omega

theorem count {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (large : 2^22≤ n) :
    2^(cut n)≤1024*(kept A c D z n).card := by
  have pop:=band_size n
  have loss:=total oa od c z large
  have grow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold cut;omega : 20≤cut n)
  have left : (band n).card≤(kept A c D z n).card+(both A c D z n).card := by
    rw [kept,card_sdiff_add_card];exact card_le_card (subset_union_left ..)
  omega

attribute [local irreducible] band mesh both
theorem read {A c D z n v : ℕ} (np : 0 < n) (mem : v∈kept A c D z n) :
    v<2^(cut n) ∧ 3*2^(cut n)≤4*v ∧ v%27=1 ∧ ∀ h≤cut n,
      (c≤A*v → |score h (A*v-c)|≤2*n) ∧ (z≤D*v → |score h (D*v-z)|≤2*n) := by
  change v∈band n \ both A c D z n at mem
  obtain ⟨inside,free⟩:=mem_sdiff.mp mem
  unfold band at inside
  obtain ⟨interval,lo,phase⟩:=mem_filter.mp inside
  have hi:=mem_range.mp interval
  refine ⟨hi,lo,phase,?_⟩;intro h clock
  unfold both at free
  have a : v∉mesh A c n := fun hit=>free (mem_union_left _ hit)
  have d : v∉mesh D z n := fun hit=>free (mem_union_right _ hit)
  exact ⟨fun ok=>control np hi ok a clock,fun ok=>control np hi ok d clock⟩

#print axioms band_size
#print axioms count
#print axioms read
end CollatzConjecture.FundedPopulationCensus
