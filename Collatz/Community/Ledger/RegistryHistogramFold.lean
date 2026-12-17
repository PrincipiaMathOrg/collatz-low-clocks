import Collatz.Community.Ledger.RegistrySignatureAPI
import Collatz.Community.Ledger.RegistryPhysicalWords

/-! A permutation of the packed canonical signatures transfers every
integer row estimate, with its original occurrence multiplicity. -/
namespace CollatzConjecture.RegistryHistogramFold
open RegistryWeightTable RegistrySignatureAPI RegistryPhysicalWords
open TriplingMersenneSupport TriplingOneFamilySparseRequests

def pick (k : ℕ) : Entry :=
  (entries.find? (fun e => entryTag e == k)).getD ⟨0,0,0,0,0⟩

theorem pick_entry {e : Entry} (mem : e ∈ entries) : pick (entryTag e)=e := by
  have check : entries.all (fun x => decide (pick (entryTag x)=x))=true := by
    set_option maxRecDepth 100000 in decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check e mem)

theorem small_fields {e : Entry} (mem : e ∈ entries) : e.b<64 ∧ e.o<64 := by
  have check : entries.all (fun x => decide (x.b<64 ∧ x.o<64))=true := by
    set_option maxRecDepth 100000 in decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check e mem)

private theorem picked_from (rows : List RequestRay) {r : RequestRay}
    (perm : (rows.filterMap tag).Perm expanded) (row : r ∈ rows)
    (size : dyadic r<64) (yes : accepts r=true) (bsize : bandLog r<64) :
    ∃ e ∈ entries, pick (pack (dyadic r) (bandLog r) (oddCount r))=e ∧
        dyadic r=e.a ∧ bandLog r=e.b ∧ oddCount r=e.o := by
  let k:=pack (dyadic r) (bandLog r) (oddCount r)
  have inp : k ∈ rows.filterMap tag :=
    List.mem_filterMap.mpr ⟨r,row,by simp [tag,yes,k]⟩
  obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp (perm.mem_iff.mp inp)
  have eq : k=entryTag e := by
    by_contra neq
    simpa [neq,Ne.symm neq] using hit
  have osize : oddCount r<64 := by
    have h : (bits (dyadic r) r.sourceBase).count true ≤ (bits (dyadic r) r.sourceBase).length := List.count_le_length ..
    rw [bits_length,bits_count] at h
    exact h.trans_lt size
  have small := small_fields mem
  obtain ⟨ha,hb,ho⟩ := tag_injective bsize osize small.1 small.2 eq
  refine ⟨e,mem,?_,ha,hb,ho⟩
  change pick k=e
  rw [eq,pick_entry mem]

theorem picked {r : RequestRay}
    (perm : (paperRequests.tail.filterMap tag).Perm expanded) (row : r ∈ paperRequests.tail)
    (size : dyadic r<64) (yes : accepts r=true) (bsize : bandLog r<64) :
    ∃ e ∈ entries, pick (pack (dyadic r) (bandLog r) (oddCount r))=e ∧
        dyadic r=e.a ∧ bandLog r=e.b ∧ oddCount r=e.o :=
  picked_from paperRequests.tail perm row size yes bsize

def charge (f : Entry → ℕ) (r : RequestRay) := ((tag r).map (fun k => f (pick k))).getD 0

private theorem sum_charge (f : Entry → ℕ) (xs : List RequestRay) :
    (xs.map (charge f)).sum=((xs.filterMap tag).map (fun k => f (pick k))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filterMap_cons]
    cases h : tag x <;> simp [charge,h]

private theorem total_from (rows : List RequestRay) (perm : (rows.filterMap tag).Perm expanded) (f : Entry → ℕ) :
    (rows.map (charge f)).sum=(entries.map fun e => e.mult*f e).sum := by
  calc
    (rows.map (charge f)).sum = ((rows.filterMap tag).map (fun k => f (pick k))).sum := sum_charge f rows
    _ = (expanded.map (fun k => f (pick k))).sum := (perm.map _).sum_eq
    _ = (entries.map fun e => e.mult*f (pick (entryTag e))).sum := sum_replicates _
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      rw [pick_entry he]

theorem total (perm : (paperRequests.tail.filterMap tag).Perm expanded) (f : Entry → ℕ) :
    (paperRequests.tail.map (charge f)).sum=(entries.map fun e => e.mult*f e).sum :=
  total_from paperRequests.tail perm f

theorem sum_le {α : Type} (xs : List α) (f g : α → ℕ) (bound : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bound x (by simp)) (ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)))

theorem scale_sum {α : Type} (xs : List α) (f : α → ℕ) (N : ℕ) :
    (xs.map fun x => N*f x).sum=N*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

end CollatzConjecture.RegistryHistogramFold
