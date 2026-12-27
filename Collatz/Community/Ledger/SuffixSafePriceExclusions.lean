import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Exact exclusions needed by the literal 10897 and 21794 lower-bound
certificates. Every original request ray is checked at the original
Nat.size horizon, including both initial rays and every decoded chunk. -/

namespace CollatzConjecture.SuffixSafePriceExclusions

open TriplingMersenneSupport (S paperRequests initialRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay liveRay sparse)
open OneFamilyPaperRequestBounds (decodeChunk)

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

def bad : List ℕ :=
  [586, 874, 1162, 2314, 3466, 4186, 5482, 6058,
   8074, 9802, 13834, 25786, 62218, 63658, 65386, 73738,
   81658, 104554, 130762, 197290, 202762, 206794, 217738, 275050,
   275482, 322138, 348778, 489898, 618922, 662410, 799930, 1569898,
   1653130, 2612458, 3353482, 3436138, 3720106, 8371594, 12217258, 18129178,
   19567882, 25465402, 26094250, 29351818, 33024394, 49538026, 74304010, 82467946,
   146609578, 167186314, 222920074]

/-- The list is scanned in descending order. A price below the row
base and every subsequent price fail the same guard in liveRay. -/
private def rejectPrices (r : RequestRay) : List ℕ → Bool
  | [] => true
  | b :: bs =>
      if r.parentBase ≤ b then !liveRay Nat.size r b && rejectPrices r bs
      else true

private theorem rejectPrices_sound (r : RequestRay) {prices : List ℕ}
    (ordered : prices.Pairwise (fun a b => b ≤ a))
    (checked : rejectPrices r prices = true) {B : ℕ} (mem : B ∈ prices) :
    liveRay Nat.size r B = false := by
  induction prices with
  | nil => simp at mem
  | cons b bs ih =>
      obtain ⟨before, tailOrdered⟩ := List.pairwise_cons.mp ordered
      rw [rejectPrices] at checked
      split at checked
      · obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
        rcases List.mem_cons.mp mem with eq | later
        · subst B
          simpa using head
        · exact ih tailOrdered tail later
      · rename_i tooSmall
        have hb : B ≤ b := (List.mem_cons.mp mem).elim (fun eq => eq.le) (before B)
        have hB : ¬ r.parentBase ≤ B := fun ge => tooSmall (ge.trans hb)
        simp [liveRay, hB]

private def rowChecked (r : RequestRay) : Bool := rejectPrices r bad.reverse

private theorem orderedPrices : bad.reverse.Pairwise (fun a b => b ≤ a) := by
  decide +kernel

private def checkAt (i : ℕ) : Bool := (decodeChunk chunks[i]!).all rowChecked

private def checkRange (first length : ℕ) : Bool :=
  (List.range' first length).all checkAt

private theorem checkRange_append {first left right : ℕ}
    (hleft : checkRange first left = true)
    (hright : checkRange (first+left) right = true) :
    checkRange first (left+right) = true := by
  unfold checkRange at *
  rw [← List.range'_append, Nat.one_mul, List.all_append, hleft, hright] <;> rfl

private theorem initChecked : initialRequests.all rowChecked = true := by
  decide +kernel

private theorem chunkCount : chunks.length = 295 := by decide +kernel

private theorem checked_000 : checkRange 0 5 = true := by decide +kernel
private theorem checked_005 : checkRange 5 5 = true := by decide +kernel
private theorem checked_010 : checkRange 10 5 = true := by decide +kernel
private theorem checked_015 : checkRange 15 5 = true := by decide +kernel
private theorem checked_020 : checkRange 20 5 = true := by decide +kernel
private theorem checked_025 : checkRange 25 5 = true := by decide +kernel
private theorem checked_030 : checkRange 30 5 = true := by decide +kernel
private theorem checked_035 : checkRange 35 5 = true := by decide +kernel
private theorem checked_040 : checkRange 40 5 = true := by decide +kernel
private theorem checked_045 : checkRange 45 5 = true := by decide +kernel
private theorem checked_050 : checkRange 50 5 = true := by decide +kernel
private theorem checked_055 : checkRange 55 5 = true := by decide +kernel
private theorem checked_060 : checkRange 60 5 = true := by decide +kernel
private theorem checked_065 : checkRange 65 5 = true := by decide +kernel
private theorem checked_070 : checkRange 70 5 = true := by decide +kernel
private theorem checked_075 : checkRange 75 5 = true := by decide +kernel
private theorem checked_080 : checkRange 80 5 = true := by decide +kernel
private theorem checked_085 : checkRange 85 5 = true := by decide +kernel
private theorem checked_090 : checkRange 90 5 = true := by decide +kernel
private theorem checked_095 : checkRange 95 5 = true := by decide +kernel
private theorem checked_100 : checkRange 100 5 = true := by decide +kernel
private theorem checked_105 : checkRange 105 5 = true := by decide +kernel
private theorem checked_110 : checkRange 110 5 = true := by decide +kernel
private theorem checked_115 : checkRange 115 5 = true := by decide +kernel
private theorem checked_120 : checkRange 120 5 = true := by decide +kernel
private theorem checked_125 : checkRange 125 5 = true := by decide +kernel
private theorem checked_130 : checkRange 130 5 = true := by decide +kernel
private theorem checked_135 : checkRange 135 5 = true := by decide +kernel
private theorem checked_140 : checkRange 140 5 = true := by decide +kernel
private theorem checked_145 : checkRange 145 5 = true := by decide +kernel
private theorem checked_150 : checkRange 150 5 = true := by decide +kernel
private theorem checked_155 : checkRange 155 5 = true := by decide +kernel
private theorem checked_160 : checkRange 160 5 = true := by decide +kernel
private theorem checked_165 : checkRange 165 5 = true := by decide +kernel
private theorem checked_170 : checkRange 170 5 = true := by decide +kernel
private theorem checked_175 : checkRange 175 5 = true := by decide +kernel
private theorem checked_180 : checkRange 180 5 = true := by decide +kernel
private theorem checked_185 : checkRange 185 5 = true := by decide +kernel
private theorem checked_190 : checkRange 190 5 = true := by decide +kernel
private theorem checked_195 : checkRange 195 5 = true := by decide +kernel
private theorem checked_200 : checkRange 200 5 = true := by decide +kernel
private theorem checked_205 : checkRange 205 5 = true := by decide +kernel
private theorem checked_210 : checkRange 210 5 = true := by decide +kernel
private theorem checked_215 : checkRange 215 5 = true := by decide +kernel
private theorem checked_220 : checkRange 220 5 = true := by decide +kernel
private theorem checked_225 : checkRange 225 5 = true := by decide +kernel
private theorem checked_230 : checkRange 230 5 = true := by decide +kernel
private theorem checked_235 : checkRange 235 5 = true := by decide +kernel
private theorem checked_240 : checkRange 240 5 = true := by decide +kernel
private theorem checked_245 : checkRange 245 5 = true := by decide +kernel
private theorem checked_250 : checkRange 250 5 = true := by decide +kernel
private theorem checked_255 : checkRange 255 5 = true := by decide +kernel
private theorem checked_260 : checkRange 260 5 = true := by decide +kernel
private theorem checked_265 : checkRange 265 5 = true := by decide +kernel
private theorem checked_270 : checkRange 270 5 = true := by decide +kernel
private theorem checked_275 : checkRange 275 5 = true := by decide +kernel
private theorem checked_280 : checkRange 280 5 = true := by decide +kernel
private theorem checked_285 : checkRange 285 5 = true := by decide +kernel
private theorem checked_290 : checkRange 290 5 = true := by decide +kernel

attribute [local irreducible] checkRange

private theorem allChecked : checkRange 0 295 = true :=
  (checkRange_append (first := 0) (left := 145) (right := 150)
    (checkRange_append (first := 0) (left := 70) (right := 75)
      (checkRange_append (first := 0) (left := 35) (right := 35)
        (checkRange_append (first := 0) (left := 15) (right := 20)
          (checkRange_append (first := 0) (left := 5) (right := 10)
            checked_000
            (checkRange_append (first := 5) (left := 5) (right := 5)
              checked_005
              checked_010))
          (checkRange_append (first := 15) (left := 10) (right := 10)
            (checkRange_append (first := 15) (left := 5) (right := 5)
              checked_015
              checked_020)
            (checkRange_append (first := 25) (left := 5) (right := 5)
              checked_025
              checked_030)))
        (checkRange_append (first := 35) (left := 15) (right := 20)
          (checkRange_append (first := 35) (left := 5) (right := 10)
            checked_035
            (checkRange_append (first := 40) (left := 5) (right := 5)
              checked_040
              checked_045))
          (checkRange_append (first := 50) (left := 10) (right := 10)
            (checkRange_append (first := 50) (left := 5) (right := 5)
              checked_050
              checked_055)
            (checkRange_append (first := 60) (left := 5) (right := 5)
              checked_060
              checked_065))))
      (checkRange_append (first := 70) (left := 35) (right := 40)
        (checkRange_append (first := 70) (left := 15) (right := 20)
          (checkRange_append (first := 70) (left := 5) (right := 10)
            checked_070
            (checkRange_append (first := 75) (left := 5) (right := 5)
              checked_075
              checked_080))
          (checkRange_append (first := 85) (left := 10) (right := 10)
            (checkRange_append (first := 85) (left := 5) (right := 5)
              checked_085
              checked_090)
            (checkRange_append (first := 95) (left := 5) (right := 5)
              checked_095
              checked_100)))
        (checkRange_append (first := 105) (left := 20) (right := 20)
          (checkRange_append (first := 105) (left := 10) (right := 10)
            (checkRange_append (first := 105) (left := 5) (right := 5)
              checked_105
              checked_110)
            (checkRange_append (first := 115) (left := 5) (right := 5)
              checked_115
              checked_120))
          (checkRange_append (first := 125) (left := 10) (right := 10)
            (checkRange_append (first := 125) (left := 5) (right := 5)
              checked_125
              checked_130)
            (checkRange_append (first := 135) (left := 5) (right := 5)
              checked_135
              checked_140)))))
    (checkRange_append (first := 145) (left := 75) (right := 75)
      (checkRange_append (first := 145) (left := 35) (right := 40)
        (checkRange_append (first := 145) (left := 15) (right := 20)
          (checkRange_append (first := 145) (left := 5) (right := 10)
            checked_145
            (checkRange_append (first := 150) (left := 5) (right := 5)
              checked_150
              checked_155))
          (checkRange_append (first := 160) (left := 10) (right := 10)
            (checkRange_append (first := 160) (left := 5) (right := 5)
              checked_160
              checked_165)
            (checkRange_append (first := 170) (left := 5) (right := 5)
              checked_170
              checked_175)))
        (checkRange_append (first := 180) (left := 20) (right := 20)
          (checkRange_append (first := 180) (left := 10) (right := 10)
            (checkRange_append (first := 180) (left := 5) (right := 5)
              checked_180
              checked_185)
            (checkRange_append (first := 190) (left := 5) (right := 5)
              checked_190
              checked_195))
          (checkRange_append (first := 200) (left := 10) (right := 10)
            (checkRange_append (first := 200) (left := 5) (right := 5)
              checked_200
              checked_205)
            (checkRange_append (first := 210) (left := 5) (right := 5)
              checked_210
              checked_215))))
      (checkRange_append (first := 220) (left := 35) (right := 40)
        (checkRange_append (first := 220) (left := 15) (right := 20)
          (checkRange_append (first := 220) (left := 5) (right := 10)
            checked_220
            (checkRange_append (first := 225) (left := 5) (right := 5)
              checked_225
              checked_230))
          (checkRange_append (first := 235) (left := 10) (right := 10)
            (checkRange_append (first := 235) (left := 5) (right := 5)
              checked_235
              checked_240)
            (checkRange_append (first := 245) (left := 5) (right := 5)
              checked_245
              checked_250)))
        (checkRange_append (first := 255) (left := 20) (right := 20)
          (checkRange_append (first := 255) (left := 10) (right := 10)
            (checkRange_append (first := 255) (left := 5) (right := 5)
              checked_255
              checked_260)
            (checkRange_append (first := 265) (left := 5) (right := 5)
              checked_265
              checked_270))
          (checkRange_append (first := 275) (left := 10) (right := 10)
            (checkRange_append (first := 275) (left := 5) (right := 5)
              checked_275
              checked_280)
            (checkRange_append (first := 285) (left := 5) (right := 5)
              checked_285
              checked_290))))))

private theorem paperRowChecked {r : RequestRay} (hr : r ∈ paperRequests) :
    rowChecked r = true := by
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk at hr
  rcases List.mem_append.mp hr with initial | decoded
  · exact List.all_eq_true.mp initChecked r initial
  · obtain ⟨chunk, hchunk, hrow⟩ := List.mem_flatMap.mp decoded
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hchunk
    have small : i < 295 := by simpa only [chunkCount] using hi
    have indexed : i ∈ List.range' 0 295 :=
      List.mem_range'.mpr ⟨i, small, by simp⟩
    have whole := allChecked
    unfold checkRange at whole
    have chunkOK := List.all_eq_true.mp whole i indexed
    unfold checkAt at chunkOK
    rw [getElem!_pos chunks i hi, eq] at chunkOK
    exact List.all_eq_true.mp chunkOK r hrow

theorem reject {B : ℕ} (mem : B ∈ bad) : ¬ S B := by
  intro h
  change (paperRequests.any (fun r => liveRay Nat.size r B)) = true at h
  obtain ⟨r, hr, live⟩ := List.any_eq_true.mp h
  have misses := rejectPrices_sound r orderedPrices (paperRowChecked hr)
    (List.mem_reverse.mpr mem)
  rw [misses] at live
  contradiction

#print axioms reject
end CollatzConjecture.SuffixSafePriceExclusions
