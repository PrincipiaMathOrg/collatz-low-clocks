import Collatz.Community.Ledger.SuffixSafeBand10897
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

namespace CollatzConjecture.SuffixSafeWallet.Lift10897
open FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
attribute [local irreducible] paperRequests
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

def small (u : ℕ) := 10897+20920706406*u
def price (u : ℕ) := 2638993834+5066549580791808*u
def landing (u : ℕ) := 1+1594323*u

/-- The same original physical row supplies arbitrarily large lifted first gates. -/
theorem cofinal (K : ℕ) : ∃ u, K<u ∧ S (price u) := by
  have forced : ∀ i ≤ (33397665693696 : ℕ).factorization 2,
      2^i ≤ shortcutSlope i 17395711 := by
    have fin : ∀ i : Fin 38, 2^(i:ℕ) ≤ shortcutSlope (i:ℕ) 17395711 := by decide +kernel
    have e : (33397665693696 : ℕ).factorization 2 = 37 := by decide +kernel
    intro i hi
    exact fin ⟨i,by omega⟩
  obtain ⟨n,far,res,live⟩ :=
    (progression_iff 17395711 33397665693696 (by decide)).mpr forced (17395711+33397665693696*K)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 17395711 ≤ n)).mp res.symm
  have shape : n=17395711+33397665693696*u := by omega
  refine ⟨u,by omega,?_⟩
  let r : RequestRay := ⟨972799,497664,147577258,75497472⟩
  have inside : r ∈ rowsAt 217 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨217,List.mem_range.mpr (by decide),inside⟩)
  have src : source r (33+67108864*u)=n := by
    change 972799+497664*(33+67108864*u)=n
    omega
  have par : parent r (33+67108864*u)=price u := by
    change 147577258+75497472*(33+67108864*u)=2638993834+5066549580791808*u
    omega
  have profile : parent r (33+67108864*u)%144=10 := by rw [par];unfold price;omega
  have sz : n.size=n.log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  have sur : drops (source r (33+67108864*u)) (Nat.size (source r (33+67108864*u))) (source r (33+67108864*u))=false := by
    rw [src,sz]
    exact (live_iff_drops live.1).mp live
  have found := sparse_of_request (fuel:=Nat.size) mem (by decide) profile sur
  rw [par] at found
  exact found

end CollatzConjecture.SuffixSafeWallet.Lift10897
