import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Strict deletion of 19 source-price rays from the paper sparse request table (part 1 of 2).

Data lemma requested by @Neil-001 (part lean-74f98317a051). For a request ray `r`,
`keep r` says the ray is NOT priced by its source, i.e. it is not the case that
`4*parentBase ≤ sourceBase` and `4*parentStride ≤ sourceStride`. On the exact accepted
list `TriplingMersenneSupport.paperRequests` (18,822 rows) exactly 19 rays are deleted;
the parent 171946 is in the paper survivor set `S`, but no retained ray makes it live,
so the retained support is strictly smaller. The survivor is zero-based row 5058
(first row of chunk 79): source 815151, source stride 497664, parent 171946,
parent stride 104976. The Huffman decoder (TriplingMersenneSupport, its author's) is
consumed unchanged through `OneFamilyPaperRequestBounds.decodeChunk`; each chunk is
checked separately by the kernel. This file holds the definitions, the composition
lemma and chunks 0..146; `SparseSourcePriceDeletionB` holds chunks 147..294 and the
final theorem `strict_deletion`. Only finite table facts; no source rule is proved here.
-/
namespace CollatzConjecture.SparseSourcePriceDeletion
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- A ray is kept unless it is priced by its source. -/
def keep (r : RequestRay) : Bool :=
  decide (¬(4*r.parentBase ≤ r.sourceBase ∧ 4*r.parentStride ≤ r.sourceStride))

/-- Per-chunk number of deleted rays (computed offline, checked below). -/
def deletedPerChunk : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem deletedPerChunk_length : deletedPerChunk.length = 295 := by decide

theorem deletedPerChunk_sum : deletedPerChunk.sum = 19 := by decide

theorem chunks_length : chunks.length = 295 := by decide +kernel

/-- Single-pass check: exactly `n` deleted rays, and no kept ray is live at `c`. -/
def chk (c : ℕ) : List RequestRay → ℕ → Bool
  | [], n => n == 0
  | r :: rs, n =>
    if keep r then (!liveRay Nat.size r c && chk c rs n)
    else match n with
      | 0 => false
      | m + 1 => chk c rs m

theorem chk_sound (c : ℕ) (rs : List RequestRay) (n : ℕ) (h : chk c rs n = true) :
    (rs.filter (fun r => !keep r)).length = n ∧
    (rs.filter keep).any (fun r => liveRay Nat.size r c) = false := by
  induction rs generalizing n with
  | nil =>
    have hn : n = 0 := by simpa [chk] using h
    subst hn
    exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    simp only [chk] at h
    by_cases hk : keep r = true
    · rw [if_pos hk] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ih1, ih2⟩ := ih n h2
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp [hk])]
        exact ih1
      · rw [List.filter_cons_of_pos hk, List.any_cons, ih2, Bool.or_false]
        simpa using h1
    · rw [if_neg hk] at h
      cases n with
      | zero => simp at h
      | succ m =>
        obtain ⟨ih1, ih2⟩ := ih m h
        refine ⟨?_, ?_⟩
        · rw [List.filter_cons_of_pos (by simpa using hk), List.length_cons, ih1]
        · rw [List.filter_cons_of_neg hk]
          exact ih2

/-- One chunk: its deleted count is as tabulated and no retained ray of it is live at 171946. -/
def goodAt (i : ℕ) : Bool := chk 171946 (decodeChunk chunks[i]!) deletedPerChunk[i]!

theorem chunks_of_good (h : ∀ i : Fin 295, goodAt i.val = true) :
    (chunks.flatMap fun c => (decodeChunk c).filter (fun r => !keep r)).length = 19 ∧
    (chunks.flatMap fun c => (decodeChunk c).filter keep).any
      (fun r => liveRay Nat.size r 171946) = false := by
  have H : ∀ i (hi : i < chunks.length),
      ((decodeChunk chunks[i]).filter (fun r => !keep r)).length = deletedPerChunk[i]! ∧
      ((decodeChunk chunks[i]).filter keep).any (fun r => liveRay Nat.size r 171946) = false := by
    intro i hi
    have g := h ⟨i, by rw [chunks_length] at hi; exact hi⟩
    unfold goodAt at g
    rw [getElem!_pos chunks i hi] at g
    exact chk_sound _ _ _ g
  constructor
  · rw [List.length_flatMap]
    have hmap : chunks.map (fun c => ((decodeChunk c).filter (fun r => !keep r)).length)
        = deletedPerChunk := by
      apply List.ext_getElem
      · rw [List.length_map, chunks_length, deletedPerChunk_length]
      · intro i h1 h2
        rw [List.getElem_map, (H i (by simpa using h1)).1]
        exact getElem!_pos deletedPerChunk i h2
    change (chunks.map (fun c => ((decodeChunk c).filter (fun r => !keep r)).length)).sum = 19
    rw [hmap]
    exact deletedPerChunk_sum
  · rw [List.any_flatMap, List.any_eq_false]
    intro c mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [Bool.not_eq_true]
    exact (H i hi).2

theorem liveRay_fuel_congr {f g : ℕ → ℕ} (r : RequestRay) (c : ℕ)
    (h : f (source r ((c - r.parentBase) / r.parentStride)) =
      g (source r ((c - r.parentBase) / r.parentStride))) :
    liveRay f r c = liveRay g r c := by
  unfold liveRay
  split
  · simp only [h]
  · rfl

theorem size_687783 : Nat.size 687783 = 20 :=
  le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.succ_le_of_lt (Nat.lt_size.2 (by norm_num)))

theorem size_815151 : Nat.size 815151 = 20 :=
  le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.succ_le_of_lt (Nat.lt_size.2 (by norm_num)))

/-- The survivor ray: zero-based row 5058 of `paperRequests`, first row of chunk 79. -/
def survivor : RequestRay := ⟨815151, 497664, 171946, 104976⟩

theorem survivor_head : (decodeChunk chunks[79]!).head? = some survivor := by decide +kernel

theorem survivor_deleted : keep survivor = false := by decide

theorem survivor_mem : survivor ∈ paperRequests := by
  change survivor ∈ initialRequests ++ chunks.flatMap decodeChunk
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨chunks[79]!, ?_, List.mem_of_mem_head? survivor_head⟩)
  rw [getElem!_pos chunks 79 (by rw [chunks_length]; decide)]
  exact List.getElem_mem ..

theorem survivor_live : liveRay Nat.size survivor 171946 = true := by
  rw [liveRay_fuel_congr (g := fun _ => 20) survivor 171946 size_815151]
  decide +kernel

theorem S_171946 : S 171946 :=
  List.any_eq_true.mpr ⟨survivor, survivor_mem, survivor_live⟩

theorem initial_deleted : initialRequests.filter (fun r => !keep r) = [] := by decide +kernel

theorem initial_kept_dead :
    (initialRequests.filter keep).any (fun r => liveRay Nat.size r 171946) = false := by
  have e : initialRequests.filter keep = initialRequests := by decide +kernel
  have h0 : liveRay Nat.size ⟨615,576,154,144⟩ 171946 = false := by
    rw [liveRay_fuel_congr (g := fun _ => 20) _ 171946 size_687783]
    decide +kernel
  have h1 : liveRay Nat.size ⟨12799,6912,136522,73728⟩ 171946 = false := by decide +kernel
  rw [e]
  show (liveRay Nat.size ⟨615,576,154,144⟩ 171946 ||
    (liveRay Nat.size ⟨12799,6912,136522,73728⟩ 171946 || false)) = false
  rw [h0, h1]; rfl

theorem good0 : goodAt 0 = true := by decide +kernel
theorem good1 : goodAt 1 = true := by decide +kernel
theorem good2 : goodAt 2 = true := by decide +kernel
theorem good3 : goodAt 3 = true := by decide +kernel
theorem good4 : goodAt 4 = true := by decide +kernel
theorem good5 : goodAt 5 = true := by decide +kernel
theorem good6 : goodAt 6 = true := by decide +kernel
theorem good7 : goodAt 7 = true := by decide +kernel
theorem good8 : goodAt 8 = true := by decide +kernel
theorem good9 : goodAt 9 = true := by decide +kernel
theorem good10 : goodAt 10 = true := by decide +kernel
theorem good11 : goodAt 11 = true := by decide +kernel
theorem good12 : goodAt 12 = true := by decide +kernel
theorem good13 : goodAt 13 = true := by decide +kernel
theorem good14 : goodAt 14 = true := by decide +kernel
theorem good15 : goodAt 15 = true := by decide +kernel
theorem good16 : goodAt 16 = true := by decide +kernel
theorem good17 : goodAt 17 = true := by decide +kernel
theorem good18 : goodAt 18 = true := by decide +kernel
theorem good19 : goodAt 19 = true := by decide +kernel
theorem good20 : goodAt 20 = true := by decide +kernel
theorem good21 : goodAt 21 = true := by decide +kernel
theorem good22 : goodAt 22 = true := by decide +kernel
theorem good23 : goodAt 23 = true := by decide +kernel
theorem good24 : goodAt 24 = true := by decide +kernel
theorem good25 : goodAt 25 = true := by decide +kernel
theorem good26 : goodAt 26 = true := by decide +kernel
theorem good27 : goodAt 27 = true := by decide +kernel
theorem good28 : goodAt 28 = true := by decide +kernel
theorem good29 : goodAt 29 = true := by decide +kernel
theorem good30 : goodAt 30 = true := by decide +kernel
theorem good31 : goodAt 31 = true := by decide +kernel
theorem good32 : goodAt 32 = true := by decide +kernel
theorem good33 : goodAt 33 = true := by decide +kernel
theorem good34 : goodAt 34 = true := by decide +kernel
theorem good35 : goodAt 35 = true := by decide +kernel
theorem good36 : goodAt 36 = true := by decide +kernel
theorem good37 : goodAt 37 = true := by decide +kernel
theorem good38 : goodAt 38 = true := by decide +kernel
theorem good39 : goodAt 39 = true := by decide +kernel
theorem good40 : goodAt 40 = true := by decide +kernel
theorem good41 : goodAt 41 = true := by decide +kernel
theorem good42 : goodAt 42 = true := by decide +kernel
theorem good43 : goodAt 43 = true := by decide +kernel
theorem good44 : goodAt 44 = true := by decide +kernel
theorem good45 : goodAt 45 = true := by decide +kernel
theorem good46 : goodAt 46 = true := by decide +kernel
theorem good47 : goodAt 47 = true := by decide +kernel
theorem good48 : goodAt 48 = true := by decide +kernel
theorem good49 : goodAt 49 = true := by decide +kernel
theorem good50 : goodAt 50 = true := by decide +kernel
theorem good51 : goodAt 51 = true := by decide +kernel
theorem good52 : goodAt 52 = true := by decide +kernel
theorem good53 : goodAt 53 = true := by decide +kernel
theorem good54 : goodAt 54 = true := by decide +kernel
theorem good55 : goodAt 55 = true := by decide +kernel
theorem good56 : goodAt 56 = true := by decide +kernel
theorem good57 : goodAt 57 = true := by decide +kernel
theorem good58 : goodAt 58 = true := by decide +kernel
theorem good59 : goodAt 59 = true := by decide +kernel
theorem good60 : goodAt 60 = true := by decide +kernel
theorem good61 : goodAt 61 = true := by decide +kernel
theorem good62 : goodAt 62 = true := by decide +kernel
theorem good63 : goodAt 63 = true := by decide +kernel
theorem good64 : goodAt 64 = true := by decide +kernel
theorem good65 : goodAt 65 = true := by decide +kernel
theorem good66 : goodAt 66 = true := by decide +kernel
theorem good67 : goodAt 67 = true := by decide +kernel
theorem good68 : goodAt 68 = true := by decide +kernel
theorem good69 : goodAt 69 = true := by decide +kernel
theorem good70 : goodAt 70 = true := by decide +kernel
theorem good71 : goodAt 71 = true := by decide +kernel
theorem good72 : goodAt 72 = true := by decide +kernel
theorem good73 : goodAt 73 = true := by decide +kernel
theorem good74 : goodAt 74 = true := by decide +kernel
theorem good75 : goodAt 75 = true := by decide +kernel
theorem good76 : goodAt 76 = true := by decide +kernel
theorem good77 : goodAt 77 = true := by decide +kernel
theorem good78 : goodAt 78 = true := by decide +kernel
theorem good79 : goodAt 79 = true := by decide +kernel
theorem good80 : goodAt 80 = true := by decide +kernel
theorem good81 : goodAt 81 = true := by decide +kernel
theorem good82 : goodAt 82 = true := by decide +kernel
theorem good83 : goodAt 83 = true := by decide +kernel
theorem good84 : goodAt 84 = true := by decide +kernel
theorem good85 : goodAt 85 = true := by decide +kernel
theorem good86 : goodAt 86 = true := by decide +kernel
theorem good87 : goodAt 87 = true := by decide +kernel
theorem good88 : goodAt 88 = true := by decide +kernel
theorem good89 : goodAt 89 = true := by decide +kernel
theorem good90 : goodAt 90 = true := by decide +kernel
theorem good91 : goodAt 91 = true := by decide +kernel
theorem good92 : goodAt 92 = true := by decide +kernel
theorem good93 : goodAt 93 = true := by decide +kernel
theorem good94 : goodAt 94 = true := by decide +kernel
theorem good95 : goodAt 95 = true := by decide +kernel
theorem good96 : goodAt 96 = true := by decide +kernel
theorem good97 : goodAt 97 = true := by decide +kernel
theorem good98 : goodAt 98 = true := by decide +kernel
theorem good99 : goodAt 99 = true := by decide +kernel
theorem good100 : goodAt 100 = true := by decide +kernel
theorem good101 : goodAt 101 = true := by decide +kernel
theorem good102 : goodAt 102 = true := by decide +kernel
theorem good103 : goodAt 103 = true := by decide +kernel
theorem good104 : goodAt 104 = true := by decide +kernel
theorem good105 : goodAt 105 = true := by decide +kernel
theorem good106 : goodAt 106 = true := by decide +kernel
theorem good107 : goodAt 107 = true := by decide +kernel
theorem good108 : goodAt 108 = true := by decide +kernel
theorem good109 : goodAt 109 = true := by decide +kernel
theorem good110 : goodAt 110 = true := by decide +kernel
theorem good111 : goodAt 111 = true := by decide +kernel
theorem good112 : goodAt 112 = true := by decide +kernel
theorem good113 : goodAt 113 = true := by decide +kernel
theorem good114 : goodAt 114 = true := by decide +kernel
theorem good115 : goodAt 115 = true := by decide +kernel
theorem good116 : goodAt 116 = true := by decide +kernel
theorem good117 : goodAt 117 = true := by decide +kernel
theorem good118 : goodAt 118 = true := by decide +kernel
theorem good119 : goodAt 119 = true := by decide +kernel
theorem good120 : goodAt 120 = true := by decide +kernel
theorem good121 : goodAt 121 = true := by decide +kernel
theorem good122 : goodAt 122 = true := by decide +kernel
theorem good123 : goodAt 123 = true := by decide +kernel
theorem good124 : goodAt 124 = true := by decide +kernel
theorem good125 : goodAt 125 = true := by decide +kernel
theorem good126 : goodAt 126 = true := by decide +kernel
theorem good127 : goodAt 127 = true := by decide +kernel
theorem good128 : goodAt 128 = true := by decide +kernel
theorem good129 : goodAt 129 = true := by decide +kernel
theorem good130 : goodAt 130 = true := by decide +kernel
theorem good131 : goodAt 131 = true := by decide +kernel
theorem good132 : goodAt 132 = true := by decide +kernel
theorem good133 : goodAt 133 = true := by decide +kernel
theorem good134 : goodAt 134 = true := by decide +kernel
theorem good135 : goodAt 135 = true := by decide +kernel
theorem good136 : goodAt 136 = true := by decide +kernel
theorem good137 : goodAt 137 = true := by decide +kernel
theorem good138 : goodAt 138 = true := by decide +kernel
theorem good139 : goodAt 139 = true := by decide +kernel
theorem good140 : goodAt 140 = true := by decide +kernel
theorem good141 : goodAt 141 = true := by decide +kernel
theorem good142 : goodAt 142 = true := by decide +kernel
theorem good143 : goodAt 143 = true := by decide +kernel
theorem good144 : goodAt 144 = true := by decide +kernel
theorem good145 : goodAt 145 = true := by decide +kernel
theorem good146 : goodAt 146 = true := by decide +kernel

#print axioms chunks_of_good
#print axioms S_171946
end CollatzConjecture.SparseSourcePriceDeletion
