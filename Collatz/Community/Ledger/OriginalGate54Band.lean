import Collatz.Community.Ledger.MixedParityMesh
namespace CollatzConjecture.OriginalGate54Band
open Finset MixedParityMesh
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def band (n : ℕ) : Finset ℕ := (range (2^(cut n))).filter fun v =>
  3*2^(cut n)≤4*v ∧ 256*v<193*2^(cut n) ∧ v%27=1

def kept (A c D z n : ℕ) := band n \ both A c D z n

theorem band_size (n : ℕ) : 2^(cut n)≤6912*(band n).card+13824 := by
  let Y:=2^(cut n)
  let M:=(Y-6912)/6912
  let f (i : ℕ) := 1+27*((3*Y+107)/108+i)
  have inc : (range M).card≤(band n).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have sm:=mem_range.mp hi
      apply mem_filter.mpr
      change f i∈range Y ∧ 3*Y≤4*f i ∧ 256*f i<193*Y ∧ f i%27=1
      dsimp [M] at sm
      dsimp [f]
      exact ⟨mem_range.mpr (by omega),by omega,by omega,by omega⟩
    · intro i _ j _ eq
      dsimp [f] at eq
      omega
  rw [card_range] at inc
  change Y≤_
  dsimp [M] at inc
  omega

theorem loss {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (large : 2^30≤n) :
    32768*(both A c D z n).card≤2^(cut n) := by
  have hw:=Nat.mul_le_mul_left (n^2) (card_union_le (mesh A c n) (mesh D z n))
  rw [Nat.mul_add] at hw
  have sum:=hw.trans (Nat.add_le_add (mesh_bound oa c n) (mesh_bound od z n))
  have rhs : 14400*n*2^(cut n)+14400*n*2^(cut n)=n*(28800*2^(cut n)) := by ring
  change n^2*(both A c D z n).card≤_ at sum
  rw [show n^2*(both A c D z n).card=n*(n*(both A c D z n).card) by ring,rhs] at sum
  have one:=Nat.le_of_mul_le_mul_left sum (by omega : 0 < n)
  have f:=Nat.mul_le_mul_right (both A c D z n).card (by omega : 32768*28800≤n)
  have out : 28800*(32768*(both A c D z n).card)≤28800*2^(cut n) := by
    rw [←Nat.mul_assoc,Nat.mul_comm 28800 32768];exact f.trans one
  exact Nat.le_of_mul_le_mul_left out (by decide)

theorem many {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (large : 2^30≤n) :
    2^(cut n)≤16384*(kept A c D z n).card := by
  have bandpop:=band_size n
  have lost:=loss oa od c z large
  have count : (band n).card≤(kept A c D z n).card+(both A c D z n).card := by
    rw [kept,card_sdiff_add_card]
    exact card_le_card (subset_union_left ..)
  have big:=(by decide : 2^18≥200000)
  have Y:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 18≤cut n by unfold cut;omega)
  omega
#print axioms many
#print axioms loss
#print axioms band_size
end CollatzConjecture.OriginalGate54Band
