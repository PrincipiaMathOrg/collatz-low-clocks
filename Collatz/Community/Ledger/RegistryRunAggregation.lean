import Collatz.Community.Ledger.RegistryChunkData

/-! Regroup the 295 chunk summaries on their small table indices, before expanding
each multiplicity. The literal nonzero initial request contributes one extra index zero. -/

/-! An exact radix fingerprint determines a finite multiset when every digit fits.
Here the fixed radix 32768 exceeds the entire number of retained registry rows. -/
namespace CollatzConjecture.RegistryRadixHistogram

def value (xs : List ℕ) := (xs.map fun k=>(32768:ℕ)^k).sum

def down : List ℕ → List ℕ
  | [] => []
  | 0::xs => down xs
  | (k+1)::xs => k::down xs

private theorem down_len (xs : List ℕ) : (down xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [down]
  | cons x xs ih => cases x <;> simp [down] <;> omega

private theorem down_count (xs : List ℕ) (k : ℕ) : (down xs).count k = xs.count (k+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => simp [down,List.count_cons,ih]
    | succ n =>
      by_cases e : n=k <;> simp [down,List.count_cons,ih,e]

private theorem shift (xs : List ℕ) : value xs=xs.count 0+32768*value (down xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero =>
      change 1+value xs = (0::xs).count 0+32768*value (down xs)
      simp only [List.count_cons_self]
      omega
    | succ k =>
      change 32768^(k+1)+value xs = ((k+1)::xs).count 0 + 32768*(32768^k+value (down xs))
      simp [List.count_cons,pow_succ,ih,Nat.mul_add,Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem digit_pair (xs ys : List ℕ) (xsmall : xs.length<32768)
    (ysmall : ys.length<32768) (eq : value xs=value ys) :
    xs.count 0=ys.count 0 ∧ value (down xs)=value (down ys) := by
  have x0 := List.count_le_length (a:=0) (l:=xs)
  have y0 := List.count_le_length (a:=0) (l:=ys)
  have e := (shift xs).symm.trans (eq.trans (shift ys))
  omega

private theorem counts (k : ℕ) (xs ys : List ℕ) (xsmall : xs.length<32768)
    (ysmall : ys.length<32768) (eq : value xs=value ys) : xs.count k=ys.count k := by
  induction k generalizing xs ys with
  | zero => exact (digit_pair xs ys xsmall ysmall eq).1
  | succ k ih =>
    rw [←down_count xs k,←down_count ys k]
    exact ih (down xs) (down ys) ((down_len xs).trans_lt xsmall) ((down_len ys).trans_lt ysmall)
      (digit_pair xs ys xsmall ysmall eq).2

theorem perm_of_value (xs ys : List ℕ) (xsmall : xs.length<32768)
    (ysmall : ys.length<32768) (eq : value xs=value ys) : xs.Perm ys :=
  List.perm_iff_count.mpr (fun k=>counts k xs ys xsmall ysmall eq)

end CollatzConjecture.RegistryRadixHistogram

namespace CollatzConjecture.RegistryRunAggregation
open RegistryChunkData RegistrySignatureAPI RegistryWeightTable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Run := ℕ × ℕ
def unpackCode (v : ℕ) : Run := (v%512,v/512)
def lookupTag (i : ℕ) : ℕ := entryTag (entries.getD i ⟨0,0,0,0,0⟩)
def emit (u : Run) := List.replicate u.2 (lookupTag u.1)
def asTagged (u : Run) : Run := (lookupTag u.1,u.2)
def repeatTag (u : Run) := List.replicate u.2 u.1

def chunkRuns (i : ℕ) := (codes[i]!).map unpackCode
def allRuns : List Run := (0,1)::(List.range 295).flatMap chunkRuns
def refRuns : List Run := entries.zipIdx.map fun u => (u.2,u.1.mult)
def tagTotals := entries.map fun e => (entryTag e,e.mult)
def indices (u : Run) := List.replicate u.2 u.1
def countRuns (rs : List Run) := (rs.map Prod.snd).sum
def checksum (rs : List Run) := (rs.map fun u => u.2*(32768:ℕ)^u.1).sum
open RegistryRadixHistogram

private theorem expanded_length (rs : List Run) : (rs.flatMap indices).length=countRuns rs := by
  induction rs with
  | nil => rfl
  | cons u rs ih =>
    simp only [List.flatMap_cons,List.length_append,indices,List.length_replicate,ih,
      countRuns,List.map_cons,List.sum_cons]

private theorem value_append (xs ys : List ℕ) : value (xs++ys)=value xs+value ys := by
  simp [value]

private theorem value_rep (n k : ℕ) : value (List.replicate n k)=n*32768^k := by
  simp [value]

private theorem expanded_value (rs : List Run) : value (rs.flatMap indices)=checksum rs := by
  induction rs with
  | nil => rfl
  | cons u rs ih =>
    simp only [List.flatMap_cons,value_append,indices,value_rep,ih,checksum,List.map_cons,List.sum_cons]

private theorem map_index (rs : List Run) :
    (rs.flatMap indices).map lookupTag=rs.flatMap emit := by
  induction rs with
  | nil => rfl
  | cons u rs ih => simp [indices,emit,ih]

private theorem map_emit (xs : List Run) :
    (xs.map asTagged).flatMap repeatTag = xs.flatMap emit := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatMap_cons,ih] <;> rfl

private theorem expand_table (es : List Entry) :
    (es.map fun e => (entryTag e,e.mult)).flatMap repeatTag =
      es.flatMap fun e => List.replicate e.mult (entryTag e) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.flatMap_cons,ih] <;> rfl

/-- Exact integer equality in radix 32768. At most 18811 copies occur in total. -/
theorem checksum_eq : checksum allRuns=checksum refRuns := by decide +kernel
theorem masses : countRuns allRuns=18811 ∧ countRuns refRuns=18811 := by decide +kernel
theorem reference_tags : refRuns.map asTagged=tagTotals := by decide +kernel

theorem regroup : (allRuns.flatMap emit).Perm expanded := by
  have small₁ : (allRuns.flatMap indices).length<32768 := by rw [expanded_length,masses.1];decide
  have small₂ : (refRuns.flatMap indices).length<32768 := by rw [expanded_length,masses.2];decide
  have eqn : value (allRuns.flatMap indices)=value (refRuns.flatMap indices) := by
    rw [expanded_value,expanded_value,checksum_eq]
  have p := (perm_of_value _ _ small₁ small₂ eqn).map lookupTag
  rw [map_index allRuns,map_index refRuns,←map_emit refRuns,reference_tags] at p
  have target : tagTotals.flatMap repeatTag=expanded := expand_table entries
  rw [target] at p
  exact p

theorem emit_chunk (i : ℕ) : (chunkRuns i).flatMap emit = expected i := by
  unfold chunkRuns expected
  rw [List.flatMap_map] <;> rfl

end CollatzConjecture.RegistryRunAggregation
