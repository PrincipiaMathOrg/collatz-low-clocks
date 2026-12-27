import Collatz.Community.Ledger.RegistryRowWordInjection
import Collatz.Community.Ledger.RegistryLiveBarrier
import Collatz.Community.Ledger.RegistryPhysicalWords

/-! A surviving mixed-stride row parameter maps injectively to the
suffix after its fixed parity prefix. The suffix obeys the exact
99/100 barrier at every intermediate point. -/
namespace CollatzConjecture.RegistryPhysicalRow
open RegistryPhysicalWords RegistryRowWordInjection TriplingOneFamilySparseRequests
open FullHorizonOccupancy ParityCylinder

/-- A prefix with a odds-count index fixed at o is followed by the
variable suffix. Inequalities also hold at the empty suffix prefix. -/
def SuffixPass (a o : ℕ) (w : List Bool) :=
  ∀ j ≤ w.length, 99*2^(a+j) ≤ 100*3^(o+(w.take j).count true)

def tail (r : RequestRay) (a q t : ℕ) := (bits (a+q) (source r t)).drop a

@[simp] theorem tail_length (r : RequestRay) (a q t : ℕ) : (tail r a q t).length=q := by simp [tail]

theorem word_split {r : RequestRay} {a q t u : ℕ} (factor : r.sourceStride=2^a*u) :
    bits (a+q) (source r t)=bits a r.sourceBase++tail r a q t := by
  have first := bits_of_code (fixed_prefix factor t)
  calc
    _ = (bits (a+q) (source r t)).take a++tail r a q t := (List.take_append_drop ..).symm
    _ = _ := by rw [take_bits (by omega : a ≤ a+q),first]

theorem suffix_injective {r : RequestRay} {L a q u : ℕ}
    (factor : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2) (width : 2^L ≤ r.parentStride*2^q) :
    Set.InjOn (tail r a q) {t | InBand r L t} := by
  intro t ht v hv same
  apply mixed_injective factor unit width ht hv
  apply code_of_bits
  rw [word_split (t:=t) factor,word_split (t:=v) factor,same]

theorem source_horizon {r : RequestRay} {a b q t : ℕ}
    (base : 2^a*r.parentBase ≤ 2^b*r.sourceBase)
    (stride : 2^a*r.parentStride ≤ 2^b*r.sourceStride)
    (band : InBand r (b+q) t) (positive : 0<source r t) :
    a+q ≤ (source r t).log2+1 := by
  have upper := within_size base stride band
  have eql : (source r t).size=(source r t).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le positive.ne'))
  rwa [eql] at upper

theorem suffix_pass {r : RequestRay} {a q t u : ℕ} (factor : r.sourceStride=2^a*u)
    (large : 615 ≤ source r t) (live : Live (source r t))
    (clock : a+q ≤ (source r t).log2+1) :
    SuffixPass a (shortcutOddCount a r.sourceBase) (tail r a q t) := by
  intro j le
  rw [tail_length] at le
  have within : a+j ≤ a+q := by omega
  have bound := RegistryLiveBarrier.physical_99 large live (within.trans clock)
  have bitsCount := prefix_count (n:=source r t) within
  rw [word_split factor] at bitsCount
  rw [List.take_append,List.take_of_length_le (by simp <;> omega),
    bits_length,Nat.add_sub_cancel_left,List.count_append,bits_count] at bitsCount
  rwa [←bitsCount] at bound

theorem prefix_pass {r : RequestRay} {a q t u : ℕ} (factor : r.sourceStride=2^a*u)
    (large : 615 ≤ source r t) (live : Live (source r t)) (clock : a+q ≤ (source r t).log2+1) :
    ∀ i ≤ a, 99*2^i ≤ 100*3^(shortcutOddCount i r.sourceBase) := by
  intro i hi
  have e := congrArg (fun w : List Bool => (w.take i).count true) (bits_of_code (fixed_prefix factor t))
  simp only [prefix_count hi] at e
  rw [←e]
  exact RegistryLiveBarrier.physical_99 large live (by omega)

end CollatzConjecture.RegistryPhysicalRow
