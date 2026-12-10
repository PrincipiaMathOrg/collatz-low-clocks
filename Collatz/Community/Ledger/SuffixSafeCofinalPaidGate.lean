import Collatz.Community.Ledger.SuffixSafeBand10897
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

namespace CollatzConjecture.SuffixSafeWallet.PaidLift10897
open FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
attribute [local irreducible] paperRequests
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

def small (u : ℕ) := 66204110062072717+1247968747541495808*u
def price (u : ℕ) := 16033225626907602311594+302231454903657293676544*u
def landing (u : ℕ) := 5045275877311+95105071448064*u

/-- The same original physical row supplies arbitrarily large lifted first gates. -/
theorem cofinal (K : ℕ) : ∃ u, K<u ∧ S (price u) := by
  have forced : ∀ i ≤ (2295070110674647573856256 : ℕ).factorization 2,
      2^i ≤ shortcutSlope i 1498731309997581035336943 := by
    have fin : ∀ i : Fin 74, 2^(i:ℕ) ≤ shortcutSlope (i:ℕ) 1498731309997581035336943 := by decide +kernel
    have e : (2295070110674647573856256 : ℕ).factorization 2 = 73 := by decide +kernel
    intro i hi
    exact fin ⟨i,by omega⟩
  obtain ⟨n,far,res,live⟩ :=
    (progression_iff 1498731309997581035336943 2295070110674647573856256 (by decide)).mpr forced (1498731309997581035336943+2295070110674647573856256*K)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 1498731309997581035336943 ≤ n)).mp res.symm
  have shape : n=1498731309997581035336943+2295070110674647573856256*u := by omega
  refine ⟨476+729*u,by omega,?_⟩
  let r : RequestRay := ⟨978159,497664,93903274,47775744⟩
  have inside : r ∈ rowsAt 75 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨75,List.mem_range.mpr (by decide),inside⟩)
  have src : source r (3011532499834388331+4611686018427387904*u)=n := by
    change 978159+497664*(3011532499834388331+4611686018427387904*u)=n
    omega
  have par : parent r (3011532499834388331+4611686018427387904*u)=price (476+729*u) := by
    change 93903274+47775744*(3011532499834388331+4611686018427387904*u)=16033225626907602311594+302231454903657293676544*(476+729*u)
    omega
  have profile : parent r (3011532499834388331+4611686018427387904*u)%144=10 := by rw [par];unfold price;omega
  have sz : n.size=n.log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  have sur : drops (source r (3011532499834388331+4611686018427387904*u)) (Nat.size (source r (3011532499834388331+4611686018427387904*u))) (source r (3011532499834388331+4611686018427387904*u))=false := by
    rw [src,sz]
    exact (live_iff_drops live.1).mp live
  have found := sparse_of_request (fuel:=Nat.size) mem (by decide) profile sur
  rw [par] at found
  exact found

end CollatzConjecture.SuffixSafeWallet.PaidLift10897
