import Collatz.Community.Ledger.Row224PaidCofactorClasses

/-!
Arithmetic census for the packed coverage tables. The separate proof audit
checks the shortcut walks, interval prices, and completeness of the whole
class certificates. This census only inspects decoded residues and periods.
-/

namespace CollatzConjecture.Row224CofactorCensus

open Row224IndependentIntervalWalks Row224PaidCofactorClasses

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def mergeFuel {α : Type} (le : α → α → Bool) :
    ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, a :: xs, b :: ys =>
    if le a b then a :: mergeFuel le fuel xs (b :: ys)
    else b :: mergeFuel le fuel (a :: xs) ys

private def mergeRuns {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: runs => mergeFuel le (a.length + b.length) a b :: mergeRuns le runs
  | runs => runs

private def finishSort {α : Type} (le : α → α → Bool) : ℕ → List (List α) → List α
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [run] => run
  | fuel + 1, runs => finishSort le fuel (mergeRuns le runs)

private def sort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  finishSort le xs.length (xs.map fun x => [x])

private theorem mergeFuel_perm {α : Type} (le : α → α → Bool)
    (fuel : ℕ) (xs ys : List α) :
    List.Perm (mergeFuel le fuel xs ys) (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => exact .rfl
  | succ fuel ih =>
    cases xs with
    | nil => exact .rfl
    | cons a xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons b ys =>
        simp only [mergeFuel]
        split
        · exact (ih xs (b :: ys)).cons a
        · exact ((ih (a :: xs) ys).cons b).trans List.perm_middle.symm

private theorem mergeRuns_perm {α : Type} (le : α → α → Bool) : ∀ runs,
    List.Perm (mergeRuns le runs).flatten runs.flatten
  | [] => .rfl
  | [_] => .rfl
  | a :: b :: runs => by
    simpa only [mergeRuns, List.flatten_cons, List.append_assoc] using
      (mergeFuel_perm le (a.length + b.length) a b).append (mergeRuns_perm le runs)

private theorem finishSort_perm {α : Type} (le : α → α → Bool) (fuel : ℕ)
    (runs : List (List α)) : List.Perm (finishSort le fuel runs) runs.flatten := by
  induction fuel generalizing runs with
  | zero => exact .rfl
  | succ fuel ih =>
    cases runs with
    | nil => exact .rfl
    | cons a runs =>
      cases runs with
      | nil => simp [finishSort]
      | cons b runs =>
        exact (ih (mergeRuns le (a :: b :: runs))).trans
          (mergeRuns_perm le (a :: b :: runs))

private theorem flattenSingletons {α : Type} (xs : List α) :
    (xs.map fun x => [x]).flatten = xs := by
  induction xs <;> simp_all

private theorem sort_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    List.Perm (sort le xs) xs := by
  have h := finishSort_perm le xs.length (xs.map fun x => [x])
  rwa [flattenSingletons] at h

private def sortRows (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  sort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) rows

private def rootRows (depth : ℕ) (whole slices : List Whole) : List (ℕ × ℕ) :=
  sortRows ((whole ++ slices).map (fun row => (depth, row.residue)))

theorem roots19 :
    rootRows 23 classes19 slices19 = sortRows ThreeRow224V1Refine19.rest := by
  decide +kernel

theorem roots21 :
    rootRows 30 classes21 slices21 = sortRows ThreeRow224V1Shell.open21 := by
  decide +kernel

/-- The concatenated packed roots form a permutation of the entire landed exception list. -/
theorem roots19_perm :
    List.Perm ((classes19 ++ slices19).map (fun row => (23, row.residue)))
      ThreeRow224V1Refine19.rest :=
  by
    have left : List.Perm (rootRows 23 classes19 slices19)
        ((classes19 ++ slices19).map (fun row => (23, row.residue))) := sort_perm _ _
    have right : List.Perm (sortRows ThreeRow224V1Refine19.rest) ThreeRow224V1Refine19.rest := sort_perm _ _
    rw [← roots19] at right
    exact left.symm.trans right

theorem roots21_perm :
    List.Perm ((classes21 ++ slices21).map (fun row => (30, row.residue)))
      ThreeRow224V1Shell.open21 :=
  by
    have left : List.Perm (rootRows 30 classes21 slices21)
        ((classes21 ++ slices21).map (fun row => (30, row.residue))) := sort_perm _ _
    have right : List.Perm (sortRows ThreeRow224V1Shell.open21) ThreeRow224V1Shell.open21 := sort_perm _ _
    rw [← roots21] at right
    exact left.symm.trans right

private def validChildren (parent grid : ℕ) (row : Whole) : Bool :=
  row.children.all (fun entry =>
    decide (0 < entry.period) &&
    decide (entry.period % parent = 0) &&
    decide ((parent * grid) % entry.period = 0) &&
    decide (entry.residue % parent = row.residue) &&
    decide (entry.residue < entry.period))

theorem periods19 :
    slices19.all (validChildren 75497472 216) = true := by
  decide +kernel

theorem periods21 :
    slices21.all (validChildren 9663676416 324) = true := by
  decide +kernel

private def childOffsets (parent grid : ℕ) (entry : Entry) : List ℕ :=
  let stride := entry.period / parent
  let offset := entry.residue / parent
  (List.range (grid / stride)).map (fun k => offset + stride*k)

private def distinctCount (xs : List ℕ) : ℕ :=
  ((sort (fun a b => a ≤ b) xs).foldl
    (fun (prev, acc) x => if prev == some x then (prev, acc) else (some x, acc + 1))
    (none, 0)).2

private def partialCount (parent grid : ℕ) (row : Whole) : ℕ :=
  distinctCount (row.children.flatMap (childOffsets parent grid))

/-- Count the covered subdivisions of the slices block by block. -/
private def sliceCount (parent grid : ℕ) (rows : List Whole) : ℕ :=
  (rows.map (partialCount parent grid)).sum

private theorem sliceCount_append (parent grid : ℕ) (a b : List Whole) :
    sliceCount parent grid (a ++ b) = sliceCount parent grid a + sliceCount parent grid b := by
  simp [sliceCount]

/-- Paid subdivision count and population size, in a common grid per root. -/
private def count (parent grid : ℕ) (whole slices : List Whole) : ℕ × ℕ :=
  (grid * whole.length + sliceCount parent grid slices,
    grid * (whole.length + slices.length))

private theorem slices19_0_count : sliceCount 75497472 216 slices19_0 = 3141 := by
  decide +kernel

private theorem slices19_1_count : sliceCount 75497472 216 slices19_1 = 3169 := by
  decide +kernel

private theorem slices19_2_count : sliceCount 75497472 216 slices19_2 = 3192 := by
  decide +kernel

private theorem slices19_3_count : sliceCount 75497472 216 slices19_3 = 3154 := by
  decide +kernel

private theorem slices19_4_count : sliceCount 75497472 216 slices19_4 = 3092 := by
  decide +kernel

private theorem slices19_5_count : sliceCount 75497472 216 slices19_5 = 3153 := by
  decide +kernel

private theorem slices19_6_count : sliceCount 75497472 216 slices19_6 = 3081 := by
  decide +kernel

private theorem slices19_7_count : sliceCount 75497472 216 slices19_7 = 3201 := by
  decide +kernel

private theorem slices19_8_count : sliceCount 75497472 216 slices19_8 = 3217 := by
  decide +kernel

private theorem slices19_9_count : sliceCount 75497472 216 slices19_9 = 3176 := by
  decide +kernel

private theorem slices19_10_count : sliceCount 75497472 216 slices19_10 = 3120 := by
  decide +kernel

private theorem slices19_11_count : sliceCount 75497472 216 slices19_11 = 3118 := by
  decide +kernel

private theorem slices19_12_count : sliceCount 75497472 216 slices19_12 = 3067 := by
  decide +kernel

private theorem slices19_13_count : sliceCount 75497472 216 slices19_13 = 3144 := by
  decide +kernel

private theorem slices19_14_count : sliceCount 75497472 216 slices19_14 = 3111 := by
  decide +kernel

private theorem slices19_15_count : sliceCount 75497472 216 slices19_15 = 1967 := by
  decide +kernel

private theorem classes19_length : classes19.length = 1582 := by
  decide +kernel
private theorem slices19_length : slices19.length = 250 := by
  decide +kernel

theorem census19 :
    count 75497472 216 classes19 slices19 = (390815, 395712) := by
  have countSlices : sliceCount 75497472 216 slices19 = 49103 := by
    change sliceCount 75497472 216
      (slices19_0 ++ slices19_1 ++ slices19_2 ++ slices19_3 ++ slices19_4 ++
        slices19_5 ++ slices19_6 ++ slices19_7 ++ slices19_8 ++ slices19_9 ++
        slices19_10 ++ slices19_11 ++ slices19_12 ++ slices19_13 ++ slices19_14 ++
        slices19_15) = 49103
    simp only [sliceCount_append,
      slices19_0_count, slices19_1_count, slices19_2_count, slices19_3_count, slices19_4_count, slices19_5_count, slices19_6_count, slices19_7_count, slices19_8_count, slices19_9_count, slices19_10_count, slices19_11_count, slices19_12_count, slices19_13_count, slices19_14_count, slices19_15_count]
  rw [count, classes19_length, slices19_length, countSlices]

private theorem slices21_0_count : sliceCount 9663676416 324 slices21_0 = 4823 := by
  decide +kernel

private theorem slices21_1_count : sliceCount 9663676416 324 slices21_1 = 4776 := by
  decide +kernel

private theorem slices21_2_count : sliceCount 9663676416 324 slices21_2 = 4855 := by
  decide +kernel

private theorem slices21_3_count : sliceCount 9663676416 324 slices21_3 = 4824 := by
  decide +kernel

private theorem slices21_4_count : sliceCount 9663676416 324 slices21_4 = 4774 := by
  decide +kernel

private theorem slices21_5_count : sliceCount 9663676416 324 slices21_5 = 4762 := by
  decide +kernel

private theorem classes21_length : classes21.length = 53 := by
  decide +kernel
private theorem slices21_length : slices21.length = 96 := by
  decide +kernel

theorem census21 :
    count 9663676416 324 classes21 slices21 = (45986, 48276) := by
  have countSlices : sliceCount 9663676416 324 slices21 = 28814 := by
    change sliceCount 9663676416 324
      (slices21_0 ++ slices21_1 ++ slices21_2 ++ slices21_3 ++ slices21_4 ++
        slices21_5) = 28814
    simp only [sliceCount_append,
      slices21_0_count, slices21_1_count, slices21_2_count, slices21_3_count, slices21_4_count, slices21_5_count]
  rw [count, classes21_length, slices21_length, countSlices]

#print axioms roots19
#print axioms roots21
#print axioms periods19
#print axioms periods21
#print axioms census19
#print axioms census21

end CollatzConjecture.Row224CofactorCensus
