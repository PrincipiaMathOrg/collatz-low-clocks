import Collatz.Community.Ledger.Mersenne9013SignedCensus
import Collatz.Community.Ledger.Mersenne9013Table1
import Collatz.Community.Ledger.Mersenne9013Table2
import Collatz.Community.Ledger.Mersenne9013Table3
import Collatz.Community.Ledger.Mersenne9013Table4
import Collatz.Community.Ledger.Mersenne9013Table5
import Collatz.Community.Ledger.Mersenne9013Table6
namespace CollatzConjecture.Mersenne9013Sources
open TriplingMersenneSupport TriplingOneFamilySparseRequests

private def suffix (j : ℕ) := filteredChunks (chunks.drop j)

private theorem next_block (j n z : ℕ) (hz : j+n=z) :
    suffix j = block j n ++ suffix z := by
  subst z
  have split := List.take_append_drop n (chunks.drop j)
  calc
    suffix j = filteredChunks (((chunks.drop j).take n) ++ ((chunks.drop j).drop n)) :=
      congrArg filteredChunks split.symm
    _ = _ := by simp only [filteredChunks,suffix,block,List.flatMap_append,List.drop_drop]

theorem paper_filter : paperRequests.filter possible=[rA,rB,rC] := by
  have ini : initialRequests.filter possible=[rA] := by decide +kernel
  have nil : suffix 295=[] := rfl
  have allrows : suffix 0=[rB,rC] := by
    rw [next_block 0 20 20 rfl, block_0_20, next_block 20 20 40 rfl, block_20_40, next_block 40 20 60 rfl, block_40_60, next_block 60 20 80 rfl, block_60_80, next_block 80 20 100 rfl, block_80_100, next_block 100 20 120 rfl, block_100_120, next_block 120 20 140 rfl, block_120_140, next_block 140 20 160 rfl, block_140_160, next_block 160 20 180 rfl, block_160_180, next_block 180 20 200 rfl, block_180_200, next_block 200 20 220 rfl, block_200_220, next_block 220 20 240 rfl, block_220_240, next_block 240 20 260 rfl, block_240_260, next_block 260 20 280 rfl, block_260_280, next_block 280 15 295 rfl, block_280_295, nil]
    rfl
  rw [exposed.property,List.filter_append,ini,List.filter_flatMap]
  exact congrArg ([rA] ++ ·) allrows

theorem original_sources (t : ℕ) (r : RequestRay) (mem : r ∈ paperRequests)
    (u : ℕ) (par : parent r u=helper t) : r=rA ∨ r=rB ∨ r=rC :=
  original_sources_of_filter paper_filter t r mem u par

theorem original_tariff (t : ℕ) :
    S (parent9013 t) ∧ helper t < parent9013 t ∧ ¬S (helper t) ∧ parent9013 t < 9*196609*helper t :=
  ⟨actual_request t,tariff_of_filter paper_filter t⟩
/-- The project rank actually goes up at the unique shallow helper. -/
theorem rank_increases (t : ℕ) :
    rank Nat.size paperRequests 196609 (parent9013 t) <
      rank Nat.size paperRequests 196609 (helper t) := by
  obtain ⟨parentHit,_,outside,cost⟩ := original_tariff t
  change sparse Nat.size paperRequests (parent9013 t)=true at parentHit
  change ¬sparse Nat.size paperRequests (helper t)=true at outside
  simpa only [rank,ite_eq_left parentHit,ite_eq_right outside] using cost


/-- Any numerically affordable fractional lower endpoint in the verified
signed forest strictly increases the original rank. -/
theorem shallow_rank_increases {k u p : ℕ} (path : Mersenne9013Forest.FractionalPath u k p)
    (pos : 1 ≤ k) (cap : k ≤ 16) (price : 2^u ≤ 144*3^k)
    (t l : ℕ) (phys : 3^k*(10+144*l)+p=2^u*X t) :
    rank Nat.size paperRequests 196609 (parent9013 t) <
      rank Nat.size paperRequests 196609 (10+144*l) := by
  obtain ⟨_,_,_,hl⟩ := physical_gate path pos cap price t l phys
  rw [hl]
  exact rank_increases t

end CollatzConjecture.Mersenne9013Sources
