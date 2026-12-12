import Collatz.Community.Ledger.SourcePriceReduction
import Collatz.Community.Ledger.SourcePriceDeletionFamily
import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

/-! Match the arithmetic survivor family to its actual rows in the original
    paper packet. All CRT tests use the signed-congruence necessary condition,
    so a row with a negative cofactor at the base point is still tested. -/

namespace CollatzConjecture.SourcePriceFamilySupport

open TriplingOneFamilySparseRequests SourcePriceDeletionFamily
open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

abbrev firstRay : RequestRay := ⟨615, 576, 154, 144⟩
abbrev removedRay : RequestRay := ⟨815151, 497664, 171946, 104976⟩

def Isolated : Prop :=
  ∀ r ∈ TriplingMersenneSupport.paperRequests,
    r.parentBase % Nat.gcd r.parentStride 429981696 = 171946 % Nat.gcd r.parentStride 429981696 →
      r = firstRay ∨ r = removedRay

/-- This necessary congruence applies to any two intersecting natural affine rays. -/
theorem necessary_phase {r : RequestRay} {base period t s : ℕ}
    (meeting : parent r t = base + period*s) :
    r.parentBase % Nat.gcd r.parentStride period = base % Nat.gcd r.parentStride period := by
  let g := Nat.gcd r.parentStride period
  have a : (r.parentStride*t) % g = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have b : (period*s) % g = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have same := congrArg (fun x => x % g) meeting
  change (r.parentBase+r.parentStride*t) % g = (base+period*s) % g at same
  simpa only [Nat.add_mod, a, b, Nat.add_zero, Nat.mod_mod] using same

set_option maxRecDepth 120000 in
theorem removed_request : TriplingMersenneSupport.paperRequests[5058]? = some removedRay := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 5058 = 2+5056 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

/-- The surviving request at cofactor 4096s is row 5058 of the original list. -/
theorem old_of_survival (s : ℕ)
    (survives : drops (sourceAt s) (Nat.size (sourceAt s)) (sourceAt s) = false) :
    TriplingMersenneSupport.S (parentAt s) := by
  have src : source removedRay (4096*s) = sourceAt s := by
    dsimp [source, removedRay, sourceAt]
    ring
  have target : parent removedRay (4096*s) = parentAt s := by
    dsimp [parent, removedRay, parentAt]
    ring
  rw [← target]
  apply sparse_of_request (fuel := Nat.size) (List.mem_of_getElem? removed_request) (by decide)
  · rw [target]
    simp [parentAt, Nat.add_mod, Nat.mul_mod]
  · simpa only [src] using survives

/-- Only the first and the deleted ray can intersect the progression. The
    first ray drops within its own source horizon for every cofactor. -/
theorem absent_of_isolation (isolated : Isolated) (s : ℕ) :
    ¬ SourcePriceReduction.Support (parentAt s) := by
  intro hit
  obtain ⟨r, mem, t, _, target, _, live⟩ :=
    (sparse_iff (fuel := Nat.size) (rays := SourcePriceReduction.retained)).mp hit
  obtain ⟨inPaper, kept⟩ := List.mem_filter.mp mem
  have phase := necessary_phase (base := 171946) (period := 429981696) (s := s) target
  rcases isolated r inPaper phase with h | h
  · subst r
    have src : source firstRay t = zeroSource s := by
      change 154+144*t = 171946+429981696*s at target
      change 615+576*t = 687783+1719926784*s
      omega
    rw [src, retained_drops] at live
    exact Bool.noConfusion live
  · subst r
    have deleted : SourcePriceReduction.keep removedRay = false := by decide
    rw [deleted] at kept
    exact Bool.noConfusion kept

theorem cofinal_of_isolation (isolated : Isolated) (N : ℕ) :
    ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧ ¬SourcePriceReduction.Support B := by
  obtain ⟨s, large, survives, _⟩ := cofinal_sources N
  exact ⟨parentAt s, large, old_of_survival s survives, absent_of_isolation isolated s⟩

#print axioms necessary_phase
#print axioms removed_request
#print axioms old_of_survival
#print axioms absent_of_isolation
#print axioms cofinal_of_isolation

end CollatzConjecture.SourcePriceFamilySupport
