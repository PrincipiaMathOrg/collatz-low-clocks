import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.TriplingFullHorizonOddSaturation

namespace CollatzConjecture.TriplingPaperOccupancyCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option Elab.async false

open TriplingPaperTernarySharpness

def centerRow (r : RequestRay) : Bool :=
  decide (r.sourceStride < r.sourceBase ∧ r.parentStride ≤ r.parentBase ∧
    r.parentBase < 2*r.parentStride) && !scanPrefixes 178 (r.sourceBase-r.sourceStride) 1 1

def strideRow (r : RequestRay) : Bool := decide (0<r.sourceStride ∧ 0<r.parentStride ∧
  r.parentBase%144=10 ∧ 144∣r.parentStride ∧
  (r.parentStride / 2^(r.parentStride.primeFactorsList.count 2)) ∣ 3^16)

def paperExtra (r : RequestRay) : Bool := emptyRowAllowed r && (centerRow r && strideRow r)

def readNumber (p : PackedChunk) := certifiedReader p.count p.start p.bits
def scoreGroup (ps : List PackedChunk) := censusScore paperExtra (ps.flatMap readNumber)


theorem checked00 : scoreGroup numericGroup00 = (0,true) := by decide +kernel
theorem checked01 : scoreGroup numericGroup01 = (0,true) := by decide +kernel
theorem checked02 : scoreGroup numericGroup02 = (0,true) := by decide +kernel
theorem checked03 : scoreGroup numericGroup03 = (0,true) := by decide +kernel
theorem checked04 : scoreGroup numericGroup04 = (0,true) := by decide +kernel
theorem checked05 : scoreGroup numericGroup05 = (0,true) := by decide +kernel
theorem checked06 : scoreGroup numericGroup06 = (0,true) := by decide +kernel
theorem checked07 : scoreGroup numericGroup07 = (0,true) := by decide +kernel
theorem checked08 : scoreGroup numericGroup08 = (0,true) := by decide +kernel
theorem checked09 : scoreGroup numericGroup09 = (0,true) := by decide +kernel
theorem checked10 : scoreGroup numericGroup10 = (0,true) := by decide +kernel
theorem checked11 : scoreGroup numericGroup11 = (0,true) := by decide +kernel
theorem checked12 : scoreGroup numericGroup12 = (0,true) := by decide +kernel
theorem checked13 : scoreGroup numericGroup13 = (0,true) := by decide +kernel
theorem checked14 : scoreGroup numericGroup14 = (8,true) := by decide +kernel
theorem checked15 : scoreGroup numericGroup15 = (0,true) := by decide +kernel
theorem checked16 : scoreGroup numericGroup16 = (0,true) := by decide +kernel
theorem checked17 : scoreGroup numericGroup17 = (2,true) := by decide +kernel
theorem checked18 : scoreGroup numericGroup18 = (0,true) := by decide +kernel

private theorem score_flatten (xs : List (List PackedChunk)) :
    censusScore paperExtra (xs.flatten.flatMap readNumber) =
      xs.foldr (fun a b => combineScores (scoreGroup a) b) (0,true) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatten_cons, List.flatMap_append, censusScore_append, ih]
    rfl

private theorem fold_evidence (numericGroup00 numericGroup01 numericGroup02 numericGroup03 numericGroup04 numericGroup05 numericGroup06 numericGroup07 numericGroup08 numericGroup09 numericGroup10 numericGroup11 numericGroup12 numericGroup13 numericGroup14 numericGroup15 numericGroup16 numericGroup17 numericGroup18 : List PackedChunk)
    (h00 : scoreGroup numericGroup00 = (0,true))
    (h01 : scoreGroup numericGroup01 = (0,true))
    (h02 : scoreGroup numericGroup02 = (0,true))
    (h03 : scoreGroup numericGroup03 = (0,true))
    (h04 : scoreGroup numericGroup04 = (0,true))
    (h05 : scoreGroup numericGroup05 = (0,true))
    (h06 : scoreGroup numericGroup06 = (0,true))
    (h07 : scoreGroup numericGroup07 = (0,true))
    (h08 : scoreGroup numericGroup08 = (0,true))
    (h09 : scoreGroup numericGroup09 = (0,true))
    (h10 : scoreGroup numericGroup10 = (0,true))
    (h11 : scoreGroup numericGroup11 = (0,true))
    (h12 : scoreGroup numericGroup12 = (0,true))
    (h13 : scoreGroup numericGroup13 = (0,true))
    (h14 : scoreGroup numericGroup14 = (8,true))
    (h15 : scoreGroup numericGroup15 = (0,true))
    (h16 : scoreGroup numericGroup16 = (0,true))
    (h17 : scoreGroup numericGroup17 = (2,true))
    (h18 : scoreGroup numericGroup18 = (0,true)) :
    ([numericGroup00,numericGroup01,numericGroup02,numericGroup03,numericGroup04,numericGroup05,numericGroup06,numericGroup07,numericGroup08,numericGroup09,numericGroup10,numericGroup11,numericGroup12,numericGroup13,numericGroup14,numericGroup15,numericGroup16,numericGroup17,numericGroup18] : List (List PackedChunk)).foldr (fun a b => combineScores (scoreGroup a) b) (0,true) = (10,true) := by
  simp only [List.foldr_cons,List.foldr_nil,h00,h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18]
  decide

private theorem score_from_evidence (raw init : List RequestRay) (headers : List PaperChunk)
    (xs : List (List PackedChunk))
    (original : raw = init ++ headers.flatMap (fun r => certifiedReader r.1 r.2.1 (originalUnpack r.2.2)))
    (strings : xs.flatten.map PackedChunk.render = headers)
    (fits : xs.flatten.all (fun p => decide (p.bits < 64^p.width)) = true)
    (hi : censusScore paperExtra init = (0,true))
    (hs : xs.foldr (fun a b => combineScores (scoreGroup a) b) (0,true) = (10,true)) :
    censusScore paperExtra raw = (10,true) := by
  rw [original, ← strings,
    decode_rendered certifiedReader _ (by simpa only [List.all_eq_true,decide_eq_true_eq] using fits),
    censusScore_append,hi]
  change combineScores (0,true) (censusScore paperExtra (xs.flatten.flatMap readNumber)) = _
  rw [score_flatten,hs]
  rfl

/-- Kernel verification of the original occupancy tally and physical sibling incidence. -/
theorem original_census : censusScore paperExtra paperRequests = (10,true) :=
  score_from_evidence paperRequests initialRequests chunks verifiedPackedGroups original_table_from_reader
    verifiedPackedGroups_render verifiedPackedGroups_fit (by decide +kernel)
    (fold_evidence numericGroup00 numericGroup01 numericGroup02 numericGroup03 numericGroup04 numericGroup05 numericGroup06 numericGroup07 numericGroup08 numericGroup09 numericGroup10 numericGroup11 numericGroup12 numericGroup13 numericGroup14 numericGroup15 numericGroup16 numericGroup17 numericGroup18
      checked00 checked01 checked02 checked03 checked04 checked05 checked06 checked07 checked08 checked09 checked10 checked11 checked12 checked13 checked14 checked15 checked16 checked17 checked18)

section
variable (rows : List RequestRay) (paper_count : rows.length = 18822) (original_census : censusScore paperExtra rows = (10,true))
include original_census
/-- Exact count of empty rows in the original, ordered physical request table. -/
private theorem empty_count_of_score : rows.countP isExcluded = 10 :=
  congrArg Prod.fst original_census

include paper_count in
/-- Exactly this many of the original ordered rays have cofinal full-horizon sources. -/
private theorem retained_count_of_score : (rows.filter (fun r => !isExcluded r)).length = 18812 := by
  have count := List.length_eq_countP_add_countP isExcluded (l := rows)
  rw [paper_count,empty_count_of_score rows original_census] at count
  rw [← List.countP_eq_length_filter]
  change 18822 = 10 + rows.countP (fun r => !isExcluded r) at count
  omega

private theorem other_cofinal_of_score (r : RequestRay) (mem : r ∈ rows)
    (keep : isExcluded r = false) :
    ∀ K, ∃ t, K < source r t ∧ Live (source r t) := by
  have allGood := congrArg Prod.snd original_census
  change rows.all (fun r => coveredEntry r && paperExtra r) = true at allGood
  have row := List.all_eq_true.mp allGood r mem
  simp only [Bool.and_eq_true] at row
  have h := row.1
  simp only [coveredEntry,keep,Bool.false_or] at h
  have hp := h
  simp only [fastCofinal,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact (sourceCofinalTest_iff r hp.1.1).1 (fastCofinal_sound r h)

/-- Discharges the physical empty-sibling theorem's incidence hypothesis. -/
private theorem all_extra_of_score : rows.all paperExtra = true := by
  have allGood := congrArg Prod.snd original_census
  change rows.all (fun r => coveredEntry r && paperExtra r) = true at allGood
  apply List.all_eq_true.mpr
  intro r hr
  have row := List.all_eq_true.mp allGood r hr
  simp only [Bool.and_eq_true] at row
  exact row.2

end

private theorem extra_at (r : RequestRay) (hr : r∈paperRequests) :
    emptyRowAllowed r=true ∧ centerRow r=true ∧ strideRow r=true := by
  have hh := List.all_eq_true.mp (all_extra_of_score paperRequests original_census) r hr
  simpa only [paperExtra,Bool.and_eq_true] using hh

/-- Exact number of empty rows in the ordered paper table. -/
theorem original_empty_count : paperRequests.countP isExcluded = 10 :=
  empty_count_of_score paperRequests original_census

/-- Exact number of original ordered rays with cofinal full-horizon sources. -/
theorem original_retained_count : (paperRequests.filter (fun r => !isExcluded r)).length = 18812 :=
  retained_count_of_score paperRequests paper_count original_census

theorem every_other_row_cofinal (r : RequestRay) (mem : r ∈ paperRequests)
    (keep : isExcluded r = false) : ∀ K, ∃ t, K < source r t ∧ Live (source r t) :=
  other_cofinal_of_score paperRequests original_census r mem keep

private theorem physical_of_cofinal (r : RequestRay) (hr : r∈paperRequests)
    (sources : ∀ K, ∃ t, K < source r t ∧ Live (source r t)) (K : ℕ) :
    ∃ t, K < parent r t ∧ Live (source r t) ∧ S (parent r t) := by
  obtain ⟨_,hp,hb,hd⟩ := physical_profile r hr
  obtain ⟨t,large,alive⟩ := sources (source r K)
  have hKt : K<t := by
    by_contra! h
    exact (Nat.not_le_of_gt large) (Nat.add_le_add_left (Nat.mul_le_mul_left r.sourceStride h) _)
  have ht : t ≤ parent r t := by
    have small := Nat.mul_le_mul_right t (show 1≤r.parentStride by omega)
    change t ≤ r.parentBase+r.parentStride*t
    omega
  refine ⟨t,hKt.trans_le ht,alive,?_⟩
  unfold S
  rw [sparse_size_eq_log2]
  apply sparse_of_request hr hp
  · obtain ⟨v,hv⟩ := hd
    simp [parent,hv,Nat.add_mod,Nat.mul_assoc,hb]
  · exact (live_iff_drops alive.1).1 alive

/-- Each of the 18,812 retained original rows supplies unbounded physical
requests in S, with the full source horizon tested for the same parameter. -/
theorem every_other_parent_cofinal (r : RequestRay) (hr : r∈paperRequests)
    (keep : isExcluded r=false) (K : ℕ) :
    ∃ t, K < parent r t ∧ Live (source r t) ∧ S (parent r t) :=
  physical_of_cofinal r hr (every_other_row_cofinal r hr keep) K

theorem original_empty_sibling_certificate : emptyTableCertificate = true :=
  List.all_eq_true.mpr (fun r hr => (extra_at r hr).1)

theorem original_odd_stride_certificate : paperOddStrideCertificate = true :=
  List.all_eq_true.mpr (fun r hr => (extra_at r hr).2.2)

theorem every_original_center (r : RequestRay) (hr : r∈paperRequests) :
    r.sourceStride < r.sourceBase ∧ r.parentStride ≤ r.parentBase ∧
      r.parentBase < 2*r.parentStride ∧ scanPrefixes 178 (r.sourceBase-r.sourceStride) 1 1 = false := by
  have good := (extra_at r hr).2.1
  simp only [centerRow,Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨good.1.1,good.1.2.1,good.1.2.2,Bool.eq_false_of_not_eq_true' good.2⟩

private theorem depth15_insufficient_of_check (verified : emptyTableCertificate = true) :
    MixedOccupancy paperRequests 20 1047290 (3^15) 20764441 ∧
      ¬ MixedOccupancy paperRequests 20 1047290 (3^16) 20764441 := by
  constructor
  · intro K
    obtain ⟨c,large,cell,live⟩ := physical_occupied K
    refine ⟨c,large,?_,live⟩
    simp only [ParentCylinder,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq] at cell ⊢
    refine ⟨cell.1,?_⟩
    exact (Nat.ModEq.of_dvd (by decide : (3:ℕ)^15 ∣ 3^16) cell.2).trans shared_depth15
  · intro occupied
    obtain ⟨c,_,cell,live⟩ := occupied 0
    simp only [ParentCylinder,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq, Nat.ModEq] at cell
    exact physical_empty verified cell.1 cell.2 live

private theorem weaken_ternary_occupancy {j a b v w : ℕ} (le : v≤w)
    (hit : MixedOccupancy paperRequests j a (3^w) b) : MixedOccupancy paperRequests j a (3^v) b := by
  intro K
  obtain ⟨c,large,cell,live⟩ := hit K
  refine ⟨c,large,?_,live⟩
  simp only [ParentCylinder,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at cell ⊢
  exact ⟨cell.1,Nat.ModEq.of_dvd (pow_dvd_pow 3 le) cell.2⟩

private theorem threshold_of_check (verified : emptyTableCertificate=true) (E : ℕ) :
    (∀ j a w b, MixedOccupancy paperRequests j a (3^w) b ↔
       MixedOccupancy paperRequests j a (3^min w E) b) ↔ 16≤E := by
  constructor
  · intro common
    by_contra! bad
    obtain ⟨present,missing⟩ := depth15_insufficient_of_check verified
    apply missing ((common 20 1047290 16 20764441).2 ?_)
    rw [Nat.min_eq_right (by omega : E≤16)]
    exact weaken_ternary_occupancy (by omega : E≤15) present
  · intro lower j a w b
    have h := original_ternary_saturation j a (min w E) b
    rw [show min (min w E) 16 = min w 16 by omega] at h
    exact (original_ternary_saturation j a w b).trans h.symm

/-- Sixteen is the least ternary exponent that preserves cofinality uniformly
in the dyadic observation, ternary precision, and physical target residue. -/
theorem exact_ternary_saturation_threshold (E : ℕ) :
    (∀ j a w b, MixedOccupancy paperRequests j a (3^w) b ↔
       MixedOccupancy paperRequests j a (3^min w E) b) ↔ 16≤E :=
  threshold_of_check original_empty_sibling_certificate E

#print axioms exact_ternary_saturation_threshold
#print axioms every_original_center
#print axioms original_census
#print axioms every_other_row_cofinal
#print axioms original_empty_sibling_certificate
end CollatzConjecture.TriplingPaperOccupancyCensus
