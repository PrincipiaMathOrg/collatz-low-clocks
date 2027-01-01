import Collatz.Community.Ledger.TriplingFullHorizonNaturalCenters
import Collatz.Community.Ledger.TriplingPaperGlobalOccupancy
import Collatz.Community.Ledger.TriplingFullHorizonOddSaturation
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-!
# Original sparse-parent occupancy consequences

Kernel checks on the original request table establish the numerical mixed
neighborhood bound, its matching logarithmic-order lower bound, and the
discontinuity of the actual tariff at the natural parent 154. This file also
keeps the natural-center and finite-exclusion theorems on the same original
objects.
-/

/-! Unconditional natural-center classification for the original 18,822 physical
request rays. Full-horizon occupancy is taken at fixed ternary precision 16
and every binary precision. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests TriplingMersenneSupport
  TriplingPaperStrideBounds TriplingPaperOccupancyCensus

/-- The running slope checker is exact, including its initial and last prefixes. -/
private theorem scanPrefixes_iff (k n d a : ℕ) :
    scanPrefixes k n d a = true ↔ ∀ i ≤ k, d*2^i ≤ a*shortcutSlope i n := by
  induction k generalizing n d a with
  | zero => simp [scanPrefixes,shortcutSlope]
  | succ k ih =>
    rw [scanPrefixes,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨h₀,hs⟩ (_|i) hi
      · simpa [shortcutSlope] using h₀
      · have h := hs i (by omega)
        rw [pow_succ,shortcutSlope]
        simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    · intro h
      refine ⟨by simpa [shortcutSlope] using h 0 (by omega), ?_⟩
      intro i hi
      have h' := h (i+1) (by omega)
      rw [pow_succ,shortcutSlope] at h'
      simpa only [mul_comm,mul_left_comm,mul_assoc] using h'

private theorem contracting_of_scan_false {k n : ℕ} (h : scanPrefixes k n 1 1 = false) :
    ∃ i ≤ k, shortcutSlope i n < 2^i := by
  by_contra! h'
  have pass : scanPrefixes k n 1 1 = true := (scanPrefixes_iff ..).2 (by simpa using h')
  simp_all


/-- Moving every original ray back by one parameter gives its least parent
residue and leaves a nonnegative source base. -/
theorem paper_rewind_properties : RewindBounds paperRequests := by
  intro r hr
  obtain ⟨hs,hp,hmax,_⟩ := every_original_center r hr
  exact ⟨hs.le,hp,hmax⟩

/-- The newly introduced source at parameter zero on every rewound row has a
contracting affine prefix by depth 178. -/
theorem paper_rewind_contracts178 : ∀ r∈paperRequests, ∃ i≤178,
    shortcutSlope i (r.sourceBase-r.sourceStride) < 2^i := by
  intro r hr
  exact contracting_of_scan_false (every_original_center r hr).2.2.2

private theorem paper_contracts : RewoundContracts paperRequests := by
  intro r hr
  obtain ⟨i,_,hit⟩ := paper_rewind_contracts178 r hr
  exact ⟨i,hit⟩

private theorem paper_smooth (r : RequestRay) (hr : r∈paperRequests) :
    r.parentStride ∣ 2^45*3^16 := (every_paper_ray hr).2.2.2.2

/-- Every natural center is tested against an actual unshifted original source. -/
theorem paper_all_natural_centers_iff (c : ℕ) :
    (∀ j, MixedOccupancy paperRequests j c (3^16) c) ↔
      ∃ r∈paperRequests, ∃ t, parent r t=c ∧
        ∀ i, 2^i ≤ shortcutSlope i (source r t) :=
  all_natural_centers_iff paperRequests c 45 16 physical_profile paper_smooth
    paper_rewind_properties paper_contracts

/-- A natural accumulation center belongs to the paper's original sparse set. -/
theorem paper_sparse_of_all_centers (c : ℕ)
    (center : ∀ j, MixedOccupancy paperRequests j c (3^16) c) : S c :=
  sparse_of_all_centers paperRequests c 45 16 physical_profile paper_smooth
    paper_rewind_properties paper_contracts center

/-- Every ordinary natural outside S has a mixed neighborhood disjoint from S. -/
theorem paper_closed_outside (c : ℕ) (outside : ¬ S c) :
    ∃ j, ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD 3^16] → ¬ S p := by
  have miss : sparse Nat.size paperRequests c=false := by
    cases hs : sparse Nat.size paperRequests c with
    | false => rfl
    | true => exact False.elim (outside hs)
  obtain ⟨j,empty⟩ := empty_cylinder_of_not_sparse paperRequests c 45 16 physical_profile
    paper_smooth paper_rewind_properties paper_contracts miss
  refine ⟨j, fun p hd ht hp => ?_⟩
  exact Bool.noConfusion ((empty p hd ht).symm.trans hp)


/-- The specified effective binary depth excludes every actual sparse parent
sharing the outside center's ternary residue. -/
theorem paper_outside_at_monotoneDepth (c : ℕ) (outside : ¬ S c) {p : ℕ}
    (hd : p ≡ c [MOD 2^(monotoneDepth paperRequests 45 178 c)])
    (ho : p ≡ c [MOD 3^16]) : ¬ S p := by
  have hc : sparse Nat.size paperRequests c = false := by
    cases hs : sparse Nat.size paperRequests c with
    | false => rfl
    | true => exact False.elim (outside hs)
  have hp := outside_at_monotoneDepth paperRequests 45 16 178 c physical_profile
    paper_rewind_properties paper_smooth paper_rewind_contracts178 hc hd ho
  exact fun hit => Bool.noConfusion (hp.symm.trans hit)

/-- Under no divergence, at every natural center a mixed neighborhood meets
the actual paper set only at that center, if anywhere. -/
theorem paper_no_divergence_discrete (bounded : NoDivergentOrbit) (c : ℕ) :
    ∃ j, ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD 3^16] → S p → p=c :=
  all_centers_discrete_of_noDivergentOrbit paperRequests c 45 16 physical_profile
    paper_smooth paper_rewind_properties bounded

#print axioms paper_rewind_properties
#print axioms paper_rewind_contracts178
#print axioms paper_all_natural_centers_iff
#print axioms paper_outside_at_monotoneDepth
#print axioms paper_closed_outside
#print axioms paper_no_divergence_discrete
end CollatzConjecture.FullHorizonOccupancy

namespace CollatzConjecture.TriplingPaperOccupancyCensus
open TriplingOneFamilySparseRequests TriplingMersenneSupport

private def selected (rs : List RequestRay) (o : ℕ) : List ℕ :=
  (rs.zipIdx o).filterMap (fun (r,i) => if isExcluded r then some i else none)

private theorem selected_length (rs : List RequestRay) (o : ℕ) :
    (selected rs o).length = rs.countP isExcluded := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    cases h : isExcluded r <;> simp [selected,List.zipIdx_cons,h, ← ih (o+1)]

private theorem index_mem {r : RequestRay} {i : ℕ}
    (get : paperRequests[i]? = some r) (h : isExcluded r=true) : i ∈ excludedIndices := by
  exact List.mem_filterMap.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr get,by simp [h]⟩

def namedEmptyIds : List ℕ := [15063,15064,15162,15163,15164,15280,15281,15282,17680,17681]

private theorem named_subset : namedEmptyIds ⊆ excludedIndices := by
  simp only [namedEmptyIds,List.cons_subset,List.nil_subset,and_true]
  exact ⟨index_mem original_15063 (by decide),index_mem original_15064 (by decide),
    index_mem original_15162 (by decide),index_mem original_15163 (by decide),
    index_mem original_15164 (by decide),index_mem original_15280 (by decide),
    index_mem original_15281 (by decide),index_mem original_15282 (by decide),
    index_mem original_17680 (by decide),index_mem original_17681 (by decide)⟩

/-- Exactly these ten zero-based indices are excluded in the original order. -/
theorem index_excluded_iff (i : ℕ) : i ∈ excludedIndices ↔ i ∈ namedEmptyIds := by
  refine ⟨?_, fun h => named_subset h⟩
  intro h
  by_contra hn
  have distinct := List.nodup_cons.mpr ⟨hn,show namedEmptyIds.Nodup from by decide⟩
  have sub : i::namedEmptyIds ⊆ excludedIndices := List.cons_subset.mpr ⟨h,named_subset⟩
  have bound := distinct.length_le_of_subset sub
  have total : excludedIndices.length=10 := (selected_length paperRequests 0).trans original_empty_count
  rw [total] at bound
  change 11 ≤ 10 at bound
  omega

#print axioms index_excluded_iff
end CollatzConjecture.TriplingPaperOccupancyCensus

/-! Every odd residue of the profile index contains unboundedly many original
sparse parents. A single concrete request ray witnesses the assertion. -/
namespace CollatzConjecture.TriplingPaperOddResidueOccupancy
open FullHorizonOccupancy TriplingMersenneSupport TriplingOneFamilySparseRequests

private def first : RequestRay := ⟨615,576,154,144⟩
private theorem first_mem : first ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]? = some first from rfl)

private theorem first_cofinal : ∀ K, ∃ t, K<t ∧ Live (615+576*t) := by
  intro K
  have good : sourceCofinalTest first = true := by decide +kernel
  obtain ⟨t, ht, hl⟩ := ((sourceCofinalTest_iff first (by decide)).1 good) (615+576*K)
  change 615+576*K < 615+576*t at ht
  exact ⟨t,by omega,hl⟩

/-- For any positive odd modulus O and any requested residue b, the same
first ray supplies cofinally many physical parents 10+144k in the original S. -/
theorem every_odd_profile_residue (O b : ℕ) (hp : 0<O) (ho : Odd O) (K : ℕ) :
    ∃ k, K<k ∧ k ≡ b [MOD O] ∧ S (10+144*k) := by
  let a := b+O-1
  obtain ⟨e, he, live⟩ := ((parameter_odd_restriction_iff 615 576 O a (by decide) hp ho).1
    first_cofinal) K
  let t := a+O*e
  have ht : e≤t := by
    have step : e≤O*e := by simpa using Nat.mul_le_mul_right e hp
    dsimp [t]; omega
  have ha : 1+a=b+O := by dsimp[a]; omega
  have hc : 1+t ≡ b [MOD O] := by
    change 1+(a+O*e) ≡ b [MOD O]
    rw [← Nat.add_assoc,ha]
    simp [Nat.ModEq]
  refine ⟨1+t,by omega,hc,?_⟩
  have parent_id : parent first t=10+144*(1+t) := by change 154+144*t = _; omega
  unfold S
  rw [sparse_size_eq_log2,←parent_id]
  apply sparse_of_request first_mem (by decide)
  · rw [parent_id]; omega
  · exact (live_iff_drops live.1).1 live

#print axioms every_odd_profile_residue
end CollatzConjecture.TriplingPaperOddResidueOccupancy

/-! Centering a physical paper ray at its least natural parent residue
introduces a single new parameter. A finite slope certificate excludes that
parameter as a center of cofinal occupancy. -/
namespace CollatzConjecture.TriplingPaperLeastBases

open TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

/-- The running slope checker is exact, including its initial and last prefixes. -/
theorem scanPrefixes_iff (k n d a : ℕ) :
    scanPrefixes k n d a = true ↔ ∀ i ≤ k, d*2^i ≤ a*shortcutSlope i n := by
  induction k generalizing n d a with
  | zero => simp [scanPrefixes,shortcutSlope]
  | succ k ih =>
    rw [scanPrefixes,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨h₀,hs⟩ (_|i) hi
      · simpa [shortcutSlope] using h₀
      · have h := hs i (by omega)
        rw [pow_succ,shortcutSlope]
        simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    · intro h
      refine ⟨by simpa [shortcutSlope] using h 0 (by omega), ?_⟩
      intro i hi
      have h' := h (i+1) (by omega)
      rw [pow_succ,shortcutSlope] at h'
      simpa only [mul_comm,mul_left_comm,mul_assoc] using h'

theorem contracting_of_scan_false {k n : ℕ} (h : scanPrefixes k n 1 1 = false) :
    ∃ i ≤ k, shortcutSlope i n < 2^i := by
  by_contra! h'
  have pass : scanPrefixes k n 1 1 = true := (scanPrefixes_iff ..).2 (by simpa using h')
  simp_all

/-- Rewind the two affine functions by exactly one original parameter step. -/
def rewound (r : RequestRay) : RequestRay :=
  ⟨r.sourceBase-r.sourceStride,r.sourceStride,r.parentBase-r.parentStride,r.parentStride⟩

theorem rewound_source_succ (r : RequestRay) (hs : r.sourceStride≤r.sourceBase) (t : ℕ) :
    source (rewound r) (t+1) = source r t := by
  simp only [source,rewound,Nat.mul_add,Nat.mul_one]
  omega

theorem rewound_parent_succ (r : RequestRay) (hp : r.parentStride≤r.parentBase) (t : ℕ) :
    parent (rewound r) (t+1) = parent r t := by
  simp only [parent,rewound,Nat.mul_add,Nat.mul_one]
  omega

/-- The new base is precisely the least nonnegative parent residue. -/
theorem rewound_parent_mod (r : RequestRay) (lo : r.parentStride≤r.parentBase)
    (hi : r.parentBase<2*r.parentStride) :
    (rewound r).parentBase = r.parentBase % r.parentStride := by
  have hr : r.parentBase-r.parentStride < r.parentStride := by omega
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt hr]
  rfl

theorem rewound_positive_and_contracting (r : RequestRay) (hs : r.sourceStride<r.sourceBase)
    (stops : scanPrefixes 178 (r.sourceBase-r.sourceStride) 1 1 = false) :
    0 < source (rewound r) 0 ∧ ∃ i ≤ 178, shortcutSlope i (source (rewound r) 0) < 2^i := by
  simpa [source,rewound] using And.intro (Nat.sub_pos_of_lt hs) (contracting_of_scan_false stops)



/-- Logical content of a successful whole-table certificate for the original
physical rays. The row is selected from the original paper request list. -/
theorem original_center_of_checks
    (checks : ∀ r ∈ TriplingMersenneSupport.paperRequests,
      r.sourceStride < r.sourceBase ∧ r.parentStride ≤ r.parentBase ∧
        r.parentBase < 2*r.parentStride ∧ scanPrefixes 178 (r.sourceBase-r.sourceStride) 1 1 = false)
    {r : RequestRay} (mem : r ∈ TriplingMersenneSupport.paperRequests) :
    r.sourceStride < r.sourceBase ∧
      r.parentStride ≤ r.parentBase ∧ r.parentBase < 2*r.parentStride ∧
      (rewound r).parentBase = r.parentBase % r.parentStride ∧
      0 < source (rewound r) 0 ∧
      ∃ i ≤ 178, shortcutSlope i (source (rewound r) 0) < 2^i := by
  obtain ⟨hs,hp,hmax,stop⟩ := checks r mem
  exact ⟨hs,hp,hmax,rewound_parent_mod r hp hmax,rewound_positive_and_contracting r hs stop⟩

/-- This row attains the maximum first contraction depth from the full census. -/
def sharpRow : RequestRay := ⟨21766911,17915904,1673586442,1377495072⟩

private theorem from_packed_chunk (p : PackedChunk) (r : RequestRay)
    (hr : PackedChunk.render p ∈ TriplingMersenneSupport.chunks)
    (fits : p.bits<64^p.width) (occurs : r ∈ certifiedReader p.count p.start p.bits) :
    r ∈ TriplingMersenneSupport.paperRequests := by
  rw [original_table_from_reader]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨p.render,hr,by simpa [PackedChunk.render,unpack_render _ _ fits] using occurs⟩

private def sharpChunk : PackedChunk := ⟨64,21994623,244,77612428053185571786195501081253676052824987392164027824979774151859097075118793663411743254898106344492622497008151835736551450412122301054593767029814530542545950574508586923099025738672623760139852603508065802094418369552930882123162921650333176853423158310313289910641280272989616627035397255067171082956638882431267154255339108487457929585439833343525286312195768905631521500841352905220950991504913871118795690072560103412139461329907⟩

set_option maxRecDepth 120000 in
theorem sharpRow_mem : sharpRow ∈ TriplingMersenneSupport.paperRequests := by
  apply from_packed_chunk sharpChunk
  · apply List.mem_of_getElem?
    show TriplingMersenneSupport.chunks[284]? = some sharpChunk.render
    rfl
  · decide +kernel
  · apply List.mem_of_getElem?
    show (certifiedReader sharpChunk.count sharpChunk.start sharpChunk.bits)[51]? = some sharpRow
    rfl

theorem sharp_row_depth :
    (∀ i ≤ 177, 2^i ≤ shortcutSlope i (sharpRow.sourceBase-sharpRow.sourceStride)) ∧
    shortcutSlope 178 (sharpRow.sourceBase-sharpRow.sourceStride) < 2^178 := by
  have hpass : scanPrefixes 177 3851007 1 1 = true := by decide +kernel
  have hstop : scanPrefixes 178 3851007 1 1 = false := by decide +kernel
  have hall := (scanPrefixes_iff _ _ _ _).mp hpass
  have earlier : ∀ i ≤ 177, 2^i ≤ shortcutSlope i 3851007 := by simpa using hall
  obtain ⟨i,hi,hit⟩ := contracting_of_scan_false hstop
  have i178 : i=178 := by
    by_contra! h
    exact (Nat.not_lt_of_ge (earlier i (by omega))) hit
  exact ⟨earlier, i178 ▸ hit⟩

#print axioms sharpRow_mem
#print axioms sharp_row_depth

#print axioms contracting_of_scan_false
#print axioms rewound_positive_and_contracting
end CollatzConjecture.TriplingPaperLeastBases

/-! The cost in binary digits of excluding an ordinary parent is sharp in
order, even with ternary precision fixed at 16. -/
namespace CollatzConjecture.TriplingPaperSharpBinaryOrder

open FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingPaperOccupancyCensus

def baseRay : RequestRay := ⟨615,576,154,144⟩

def isolated154Row (r : RequestRay) : Bool :=
  decide (r = baseRay) ||
  decide (r.parentBase % Nat.gcd r.parentStride 32768 ≠ 154 % Nat.gcd r.parentStride 32768) ||
  decide (r.parentBase % Nat.gcd r.parentStride 43046721 ≠ 154 % Nat.gcd r.parentStride 43046721)

/-- A cylinder disjoint from a set at the named binary and odd precisions. -/
def EmptyAt (P : ℕ → Prop) (O c j : ℕ) : Prop :=
  ∀ p, p ≡ c [MOD 2^j] → p ≡ c [MOD O] → ¬P p

/-- Moving one odd multiple of 2^d from an isolated point gives a center for
which precisely the observations finer than d are empty. -/
theorem sharp_depth_of_isolated {P : ℕ → Prop} {a O s : ℕ} (hO : Odd O) (ha : P a)
    (isolated : ∀ p, p ≡ a [MOD 2^s] → p ≡ a [MOD O] → P p → p=a)
    (d j : ℕ) (hd : s≤d) : EmptyAt P O (a+O*2^d) j ↔ d<j := by
  let c := a+O*2^d
  have binary : c ≡ a [MOD 2^d] := by
    dsimp [c]; rw [Nat.mul_comm O]; exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have ternary : c ≡ a [MOD O] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have next : ¬ a ≡ c [MOD 2^(d+1)] := by
    intro eqv
    have hn := (Nat.modEq_iff_dvd' (show a≤c from Nat.le_add_right _ _)).mp eqv
    change 2^(d+1) ∣ (a+O*2^d)-a at hn
    rw [Nat.add_sub_cancel_left,pow_succ,Nat.mul_comm O] at hn
    exact hO.not_two_dvd_nat ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos d)).mp hn)
  constructor
  · intro empty
    by_contra! le
    exact empty a (binary.of_dvd (pow_dvd_pow 2 le)).symm ternary.symm ha
  · intro lt p dy tri hp
    have orig := isolated p ((dy.of_dvd (pow_dvd_pow 2 (by omega : s≤j))).trans
      (binary.of_dvd (pow_dvd_pow 2 hd))) (tri.trans ternary) hp
    rw [orig] at dy
    exact next (dy.of_dvd (pow_dvd_pow 2 (by omega)))

theorem baseRay_mem : baseRay ∈ paperRequests := List.mem_of_getElem? (show paperRequests[0]?=some baseRay from rfl)

theorem member154 : S 154 := by
  change sparse Nat.size paperRequests (parent baseRay 0) = true
  exact sparse_of_request baseRay_mem (by decide) (by decide) (by decide)

private theorem incidence {r : RequestRay} {t m a : ℕ} (h : parent r t ≡ a [MOD m]) :
    r.parentBase ≡ a [MOD Nat.gcd r.parentStride m] := by
  have h₁ : parent r t ≡ r.parentBase [MOD Nat.gcd r.parentStride m] :=
    Nat.add_modEq_left_iff.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
  exact h₁.symm.trans (h.of_dvd (Nat.gcd_dvd_right _ _))

/-- The only arithmetic candidate contracts after twelve steps except for
bounded live sources. The dyadic congruence excludes all its positive cofactors. -/
theorem isolated154_of_table (cert : paperRequests.all isolated154Row=true) (p : ℕ)
    (dy : p ≡ 154 [MOD 2^15]) (tri : p ≡ 154 [MOD 3^16]) (hp : S p) : p=154 := by
  unfold S at hp
  rw [sparse_size_eq_log2] at hp
  obtain ⟨r,hr,t,_,heq,_,hd⟩ := sparse_iff.mp hp
  have dy' : parent r t ≡ 154 [MOD 32768] := heq ▸ dy
  have tri' : parent r t ≡ 154 [MOD 43046721] := heq ▸ tri
  have chk := List.all_eq_true.mp cert r hr
  simp only [isolated154Row,Bool.or_eq_true,decide_eq_true_eq] at chk
  rcases chk with (he | hbad) | hbad
  · subst r
    change (154+144*t)%32768=154 at dy'
    have hsmod : source baseRay t ≡ 615 [MOD 2^12] := by
      change (615+576*t)%4096=615
      omega
    have hl : Live (source baseRay t) := (live_iff_drops (show 0<source baseRay t by
      change 0<615+576*t; omega)).2 hd
    have bound := contracting_bound hsmod (show shortcutSlope 12 615<2^12 by decide) hl
    change source baseRay t ≤ max (2^(12-1)-1) (offset 12 615 / (2^12-shortcutSlope 12 615)) at bound
    have val : max (2^(12-1)-1) (offset 12 615 / (2^12-shortcutSlope 12 615))=2047 := by decide
    rw [val] at bound
    change 615+576*t≤2047 at bound
    change 154+144*t=p at heq
    omega
  · exact False.elim (hbad (incidence dy'))
  · exact False.elim (hbad (incidence tri'))

theorem exact_order_of_table (cert : paperRequests.all isolated154Row=true) (d j : ℕ) (hd : 15≤d) :
    EmptyAt S (3^16) (154+3^16*2^d) j ↔ d<j :=
  sharp_depth_of_isolated ((show Odd (3:ℕ) by decide).pow) member154
    (isolated154_of_table cert) d j hd


def depth14Ray : RequestRay := ⟨629863,497664,11944090,9437184⟩

private def depth14Chunk : PackedChunk := numericGroup09[11]'(by decide)

set_option maxRecDepth 200000 in
theorem depth14Ray_mem : depth14Ray ∈ paperRequests := by
  have grp : numericGroup09 ∈ verifiedPackedGroups :=
    List.mem_of_getElem? (show verifiedPackedGroups[9]?=some numericGroup09 from rfl)
  have ch : depth14Chunk ∈ numericGroup09 :=
    List.mem_of_getElem? (show numericGroup09[11]?=some depth14Chunk from rfl)
  have row : (certifiedReader depth14Chunk.count depth14Chunk.start depth14Chunk.bits)[37]?=some depth14Ray := rfl
  rw [original_numeric_rows]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨depth14Chunk,List.mem_flatten.mpr ⟨numericGroup09,grp,ch⟩,List.mem_of_getElem? row⟩)

private theorem qval : (2380311484416:ℕ).factorization 2=11 := by
  rw [show (2380311484416:ℕ)=2^11*3^19 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow]
  simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three]

/-- Reducing the binary precision from 15 to 14 at the same ternary residue
gives arbitrarily large actual sparse parents, from original ray 9959. -/
theorem depth14_cofinal (K : ℕ) :
    ∃ p, K<p ∧ p ≡ 154 [MOD 2^14] ∧ p ≡ 154 [MOD 3^16] ∧ S p := by
  have pass : (List.range 12).all (fun i => decide (2^i ≤ shortcutSlope i 929809173607)) = true := by decide
  have unbounded := (progression_iff 929809173607 2380311484416 (by decide)).mpr
    (fun i hi => of_decide_eq_true ((List.all_eq_true.mp pass) i
      (List.mem_range.mpr (by rw [qval] at hi; omega))))
  obtain ⟨n,large,modulo,alive⟩ := unbounded (929809173607+2380311484416*K)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 929809173607≤n)).mp modulo.symm
  let t := 1868346+4782969*z
  have hs : source depth14Ray t = n := by dsimp [depth14Ray,source,t]; omega
  let p := parent depth14Ray t
  have hp : p=11944090+9437184*(1868346+4782969*z) := rfl
  have hK : K<z := by omega
  refine ⟨p, by omega, ?_, ?_, ?_⟩
  · change p%16384=154; omega
  · change p%43046721=154; omega
  · unfold S
    rw [sparse_size_eq_log2]
    apply sparse_of_request depth14Ray_mem (by decide) (by change p%144=10; omega)
    rw [hs]
    exact (live_iff_drops alive.1).mp alive

#print axioms sharp_depth_of_isolated
#print axioms exact_order_of_table
#print axioms depth14_cofinal

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private def decode (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def pass (xs : List PackedChunk) := (xs.flatMap decode).all isolated154Row

private theorem all_groups (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap decode).all isolated154Row = xss.all pass := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp only [List.flatten_cons,List.flatMap_append,List.all_append,List.all_cons,ih,pass]
private theorem g00 : pass numericGroup00 = true := by decide +kernel
private theorem g01 : pass numericGroup01 = true := by decide +kernel
private theorem g02 : pass numericGroup02 = true := by decide +kernel
private theorem g03 : pass numericGroup03 = true := by decide +kernel
private theorem g04 : pass numericGroup04 = true := by decide +kernel
private theorem g05 : pass numericGroup05 = true := by decide +kernel
private theorem g06 : pass numericGroup06 = true := by decide +kernel
private theorem g07 : pass numericGroup07 = true := by decide +kernel
private theorem g08 : pass numericGroup08 = true := by decide +kernel
private theorem g09 : pass numericGroup09 = true := by decide +kernel
private theorem g10 : pass numericGroup10 = true := by decide +kernel
private theorem g11 : pass numericGroup11 = true := by decide +kernel
private theorem g12 : pass numericGroup12 = true := by decide +kernel
private theorem g13 : pass numericGroup13 = true := by decide +kernel
private theorem g14 : pass numericGroup14 = true := by decide +kernel
private theorem g15 : pass numericGroup15 = true := by decide +kernel
private theorem g16 : pass numericGroup16 = true := by decide +kernel
private theorem g17 : pass numericGroup17 = true := by decide +kernel
private theorem g18 : pass numericGroup18 = true := by decide +kernel

theorem original_isolated154_certificate : paperRequests.all isolated154Row = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all isolated154Row && (verifiedPackedGroups.flatten.flatMap decode).all isolated154Row)=true
  rw [all_groups]
  have init : initialRequests.all isolated154Row = true := by decide
  simp only [init,verifiedPackedGroups,List.all_cons,List.all_nil,Bool.true_and,g00,g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18]



/-- At the fixed ternary precision the binary-depth-15 cylinder is exactly
the singleton parent 154 in the original sparse set. -/
theorem isolated154 (p : ℕ) (dy : p ≡ 154 [MOD 2^15]) (tri : p ≡ 154 [MOD 3^16]) :
    S p ↔ p=154 :=
  ⟨isolated154_of_table original_isolated154_certificate p dy tri,fun he => he ▸ member154⟩

/-- In an unbounded explicit family, the least sufficient binary depth is
exactly d+1. This includes every finer and every coarser binary window. -/
theorem sharp_binary_order (d j : ℕ) (hd : 15≤d) :
    EmptyAt S (3^16) (154+3^16*2^d) j ↔ d<j :=
  exact_order_of_table original_isolated154_certificate d j hd

theorem shifted_parent_outside (d : ℕ) (hd : 15≤d) : ¬S (154+3^16*2^d) :=
  ((sharp_binary_order d (d+1) hd).mpr (by omega)) _ .rfl .rfl

/-- The bit length of these exceptional parents gives an exact additive
constant for the least sufficient precision. -/
theorem shifted_parent_log2 (d : ℕ) : (154+3^16*2^d : ℕ).log2 = d+25 := by
  have hm : 0<(2:ℕ)^d := by positivity
  have hpos : (154+3^16*2^d : ℕ)≠0 := by positivity
  have l : 2^(d+25) ≤ 154+3^16*2^d := by
    rw [pow_add]
    norm_num
    omega
  have u : 154+3^16*2^d < 2^(d+26) := by
    rw [pow_add]
    norm_num
    omega
  have low := (Nat.le_log2 hpos).mpr l
  have up := (Nat.log2_lt hpos).mpr u
  omega

theorem shifted_parent_exact_log_cost (d j : ℕ) (hd : 15≤d) :
    EmptyAt S (3^16) (154+3^16*2^d) j ↔ (154+3^16*2^d : ℕ).log2-24≤j := by
  rw [sharp_binary_order d j hd,shifted_parent_log2]
  omega

#print axioms original_isolated154_certificate
#print axioms isolated154
#print axioms sharp_binary_order
#print axioms shifted_parent_exact_log_cost

end CollatzConjecture.TriplingPaperSharpBinaryOrder

/-! Two different values of the original tariff decision at ordinary parents
agreeing to arbitrarily fine binary precision and at the fixed ternary precision. -/
namespace CollatzConjecture.TriplingPaperSharpBinaryOrder

open TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- The actual sparse test selects the low tariff at 154 and the high tariff
at every member of the sharp lower-bound family. -/
theorem rank_across_family (K d : ℕ) (hd : 15≤d) :
    rank Nat.size paperRequests K 154 = 154 ∧
    rank Nat.size paperRequests K (154+3^16*2^d) = 9*K*(154+3^16*2^d) := by
  refine ⟨rank_at_sparse member154,?_⟩
  exact ite_eq_right (shifted_parent_outside d hd)

/-- The original paper sets K=196609, making the price multiplier 1769481. -/
theorem original_rank_across_family (d : ℕ) (hd : 15≤d) :
    rank Nat.size paperRequests 196609 154 = 154 ∧
    rank Nat.size paperRequests 196609 (154+3^16*2^d) = 1769481*(154+3^16*2^d) :=
  rank_across_family 196609 d hd


private theorem moved_mods (d e : ℕ) :
    154+3^e*2^d ≡ 154 [MOD 2^d] ∧ 154+3^e*2^d ≡ 154 [MOD 3^e] := by
  constructor
  · rw [Nat.mul_comm (3^e)]; exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  · exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

/-- Interior exclusion of the shifted point holds as the ternary precision
varies too, because it already shares the singleton's 16 ternary digits. -/
theorem mixed_shift_outside (d e : ℕ) (hd : 15≤d) (he : 16≤e) :
    ¬S (154+3^e*2^d) := by
  intro hit
  obtain ⟨h₂,h₃⟩ := moved_mods d e
  have eq := (isolated154 _ (h₂.of_dvd (pow_dvd_pow 2 hd))
    (h₃.of_dvd (pow_dvd_pow 3 he))).mp hit
  have pos : 0<(3:ℕ)^e*2^d := by positivity
  omega

theorem original_tariff_mixed_shift (d e : ℕ) (hd : 15≤d) (he : 16≤e) :
    rank Nat.size paperRequests 196609 154 = 154 ∧
    rank Nat.size paperRequests 196609 (154+3^e*2^d) = 1769481*(154+3^e*2^d) := by
  exact ⟨rank_at_sparse member154, ite_eq_right (mixed_shift_outside d e hd he)⟩

/-- Every mixed neighborhood of the actual low-price parent 154 contains
arbitrarily large actual natural parents at the high price. Both precisions
and the size threshold are freely prescribed. -/
theorem tariff_discontinuous_at154 (j k K : ℕ) :
    ∃ p, max K 154 < p ∧ p ≡ 154 [MOD 2^j] ∧ p ≡ 154 [MOD 3^k] ∧ ¬S p ∧
      rank Nat.size paperRequests 196609 154 = 154 ∧
      rank Nat.size paperRequests 196609 p = 1769481*p := by
  let d := max (max j K) 15
  let e := max k 16
  have dj : j≤d := (le_max_left j K).trans (le_max_left _ _)
  have dK : K≤d := (le_max_right j K).trans (le_max_left _ _)
  have d15 : 15≤d := le_max_right _ _
  have e16 : 16≤e := le_max_right _ _
  have kd : K<2^d := dK.trans_lt Nat.lt_two_pow_self
  have gap : 2^d≤3^e*2^d := by
    simpa using Nat.mul_le_mul_right (2^d) (show 1≤(3:ℕ)^e from Nat.one_le_pow _ _ (by decide))
  obtain ⟨h₂,h₃⟩ := moved_mods d e
  refine ⟨_, ?_, h₂.of_dvd (pow_dvd_pow _ dj), h₃.of_dvd (pow_dvd_pow _ (le_max_left k 16)),
    mixed_shift_outside d e d15 e16, original_tariff_mixed_shift d e d15 e16⟩
  omega


/-- Even the residue of the numerical tariff modulo 3 is discontinuous at
154 in the mixed input topology. -/
theorem rank_mod_three_discontinuous_at154 :
    ¬∃ j k, ∀ p, p ≡ 154 [MOD 2^j] → p ≡ 154 [MOD 3^k] →
      rank Nat.size paperRequests 196609 p ≡ rank Nat.size paperRequests 196609 154 [MOD 3] := by
  rintro ⟨j,k,h⟩
  obtain ⟨p,_,dy,tri,_,lo,hi⟩ := tariff_discontinuous_at154 j k 0
  have eq := h p dy tri
  rw [lo,hi] at eq
  change (1769481*p)%3 = 154%3 at eq
  omega

#print axioms original_rank_across_family
#print axioms mixed_shift_outside
#print axioms tariff_discontinuous_at154
#print axioms rank_mod_three_discontinuous_at154

end CollatzConjecture.TriplingPaperSharpBinaryOrder

/-! A kernel-verified constant for the binary precision sufficient to certify
a negative physical-parent test on the original finite request table. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus

private def withinPaperCaps (r : RequestRay) : Bool := decide
  (r.sourceBase ≤ 13276179271 ∧ r.sourceStride ≤ 7739670528 ∧
   r.parentBase ≤ 543178972174762 ∧ r.parentStride ≤ 316659348799488)

private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def boundedChunkGroup (xs : List PackedChunk) := (xs.flatMap readChunk).all withinPaperCaps

private theorem bounded_groups (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap readChunk).all withinPaperCaps = xss.all boundedChunkGroup := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,List.all_cons,ih,boundedChunkGroup]

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem caps00 : boundedChunkGroup numericGroup00 = true := by decide +kernel
private theorem caps01 : boundedChunkGroup numericGroup01 = true := by decide +kernel
private theorem caps02 : boundedChunkGroup numericGroup02 = true := by decide +kernel
private theorem caps03 : boundedChunkGroup numericGroup03 = true := by decide +kernel
private theorem caps04 : boundedChunkGroup numericGroup04 = true := by decide +kernel
private theorem caps05 : boundedChunkGroup numericGroup05 = true := by decide +kernel
private theorem caps06 : boundedChunkGroup numericGroup06 = true := by decide +kernel
private theorem caps07 : boundedChunkGroup numericGroup07 = true := by decide +kernel
private theorem caps08 : boundedChunkGroup numericGroup08 = true := by decide +kernel
private theorem caps09 : boundedChunkGroup numericGroup09 = true := by decide +kernel
private theorem caps10 : boundedChunkGroup numericGroup10 = true := by decide +kernel
private theorem caps11 : boundedChunkGroup numericGroup11 = true := by decide +kernel
private theorem caps12 : boundedChunkGroup numericGroup12 = true := by decide +kernel
private theorem caps13 : boundedChunkGroup numericGroup13 = true := by decide +kernel
private theorem caps14 : boundedChunkGroup numericGroup14 = true := by decide +kernel
private theorem caps15 : boundedChunkGroup numericGroup15 = true := by decide +kernel
private theorem caps16 : boundedChunkGroup numericGroup16 = true := by decide +kernel
private theorem caps17 : boundedChunkGroup numericGroup17 = true := by decide +kernel
private theorem caps18 : boundedChunkGroup numericGroup18 = true := by decide +kernel

private theorem original_caps : paperRequests.all withinPaperCaps = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all withinPaperCaps &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all withinPaperCaps) = true
  rw [bounded_groups]
  have init : initialRequests.all withinPaperCaps = true := by decide
  simp only [init, verifiedPackedGroups, List.all_cons, List.all_nil, Bool.true_and,caps00,caps01,caps02,caps03,caps04,caps05,caps06,caps07,caps08,caps09,caps10,caps11,caps12,caps13,caps14,caps15,caps16,caps17,caps18]

private theorem fieldMax_le (f : RequestRay → ℕ) (rs : List RequestRay) (b : ℕ)
    (h : ∀ r∈rs, f r≤b) : fieldMax f rs ≤ b := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    change max (f r) (fieldMax f rs) ≤ b
    exact max_le (h _ (by simp)) (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

/-- Upper envelopes of the four columns of the original 18,822 physical
request rays. No profile information beyond the packed source is used. -/
theorem paper_coefficient_caps :
    fieldMax RequestRay.sourceBase paperRequests ≤ 13276179271 ∧
    fieldMax RequestRay.sourceStride paperRequests ≤ 7739670528 ∧
    fieldMax RequestRay.parentBase paperRequests ≤ 543178972174762 ∧
    fieldMax RequestRay.parentStride paperRequests ≤ 316659348799488 := by
  have h (r : RequestRay) (hr : r∈paperRequests) :
      r.sourceBase ≤ 13276179271 ∧ r.sourceStride ≤ 7739670528 ∧
      r.parentBase ≤ 543178972174762 ∧ r.parentStride ≤ 316659348799488 :=
    of_decide_eq_true ((List.all_eq_true.mp original_caps) r hr)
  exact ⟨fieldMax_le _ _ _ (fun r hr => (h r hr).1),
    fieldMax_le _ _ _ (fun r hr => (h r hr).2.1),
    fieldMax_le _ _ _ (fun r hr => (h r hr).2.2.1),
    fieldMax_le _ _ _ (fun r hr => (h r hr).2.2.2)⟩

private theorem coefficient_log_mono {x y : ℕ} (h : x≤y) : x.log2≤y.log2 := by
  by_cases hx : x=0
  · simp [hx]
  have hy : y≠0 := by omega
  exact (Nat.le_log2 hy).mpr ((Nat.log2_self_le hx).trans h)

private theorem numeric_log_cap {A B C D : ℕ} (a : A ≤ 13276179271) (b : B ≤ 7739670528)
    (h : C ≤ 543178972174762) (k : D ≤ 316659348799488) :
    max (45+178+(A+B+1).log2+2) ((C+D*3^178).log2+1) ≤ 331 := by
  apply max_le
  · have hsum := Nat.add_le_add_right (Nat.add_le_add a b) 1
    have hlog := coefficient_log_mono hsum
    have val : (13276179271+7739670528+1:ℕ).log2=34 := by decide
    rw [val] at hlog
    omega
  · have hsum := Nat.add_le_add h (Nat.mul_le_mul_right (3^178) k)
    have hlog := coefficient_log_mono hsum
    have val : (543178972174762+316659348799488*3^178:ℕ).log2=330 := by decide
    exact Nat.succ_le_succ (hlog.trans (Nat.le_of_eq val))

/-- On the actual table the additive constant 331 covers every center,
including the small centers controlled by the finite rewind budget. -/
theorem paper_precision_cap (c : ℕ) : monotoneDepth paperRequests 45 178 c ≤ (c+1).log2+331 := by
  obtain ⟨a,b,h,k⟩ := paper_coefficient_caps
  exact (monotoneDepth_log_bound paperRequests 45 178 c).trans
    (Nat.add_le_add_left (numeric_log_cap a b h k) _)

#print axioms paper_coefficient_caps
#print axioms paper_precision_cap

end CollatzConjecture.FullHorizonOccupancy

/-! Uniform numerical precision for the original set of sparse parents. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

/-- The penultimate original row attains all four coefficient maxima at once. -/
def maximumPaperRay : RequestRay :=
  ⟨13276179271,7739670528,543178972174762,316659348799488⟩

private def maximumChunk : PackedChunk := numericGroup18[6]'(by decide)

set_option maxRecDepth 200000 in
theorem maximumPaperRay_mem : maximumPaperRay ∈ paperRequests := by
  have hg : numericGroup18 ∈ verifiedPackedGroups :=
    List.mem_of_getElem? (show verifiedPackedGroups[18]?=some numericGroup18 from rfl)
  have hc : maximumChunk ∈ numericGroup18 :=
    List.mem_of_getElem? (show numericGroup18[6]?=some maximumChunk from rfl)
  have hr : (certifiedReader maximumChunk.count maximumChunk.start maximumChunk.bits)[2]? =
      some maximumPaperRay := rfl
  rw [original_numeric_rows]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨maximumChunk,List.mem_flatten.mpr ⟨numericGroup18,hg,hc⟩,List.mem_of_getElem? hr⟩)

private theorem attained_le_max (f : RequestRay → ℕ) {r : RequestRay} {rs : List RequestRay}
    (hr : r ∈ rs) : f r ≤ fieldMax f rs := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    change f r ≤ max (f a) (fieldMax f rs)
    rcases List.mem_cons.mp hr with eq | mem
    · subst r; exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

theorem exact_paper_coefficient_maxima :
    fieldMax RequestRay.sourceBase paperRequests = 13276179271 ∧
    fieldMax RequestRay.sourceStride paperRequests = 7739670528 ∧
    fieldMax RequestRay.parentBase paperRequests = 543178972174762 ∧
    fieldMax RequestRay.parentStride paperRequests = 316659348799488 := by
  obtain ⟨a,b,h,k⟩ := paper_coefficient_caps
  exact ⟨a.antisymm (attained_le_max RequestRay.sourceBase maximumPaperRay_mem),
    b.antisymm (attained_le_max RequestRay.sourceStride maximumPaperRay_mem),
    h.antisymm (attained_le_max RequestRay.parentBase maximumPaperRay_mem),
    k.antisymm (attained_le_max RequestRay.parentStride maximumPaperRay_mem)⟩

/-- In the original table, an excluded natural parent is separated from
every actual sparse parent using 16 ternary digits and floor(log₂(c+1))+331
binary digits. -/
theorem paper_outside_at_331 (c : ℕ) (outside : ¬S c) {p : ℕ}
    (hd : p ≡ c [MOD 2^((c+1).log2+331)]) (ho : p ≡ c [MOD 3^16]) : ¬S p :=
  paper_outside_at_monotoneDepth c outside (hd.of_dvd (pow_dvd_pow 2 (paper_precision_cap c))) ho

#print axioms exact_paper_coefficient_maxima
#print axioms paper_outside_at_331

end CollatzConjecture.FullHorizonOccupancy

/-! The fixed cutoff and the logarithmically growing observation depth on
the original sparse parent set. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests TriplingMersenneSupport

private theorem log_mono_nat {x y : ℕ} (h : x≤y) : x.log2≤y.log2 := by
  by_cases hx : x=0
  · simp [hx]
  have hy : y≠0 := by omega
  exact (Nat.le_log2 hy).mpr ((Nat.log2_self_le hx).trans h)

private theorem source_bits_envelope (c : ℕ) :
    (13276179271+7739670528*c).log2+1 ≤ max 178 ((c+1).log2+34) := by
  by_cases small : c<6
  · have h := log_mono_nat (show 13276179271+7739670528*c ≤ 13276179271+7739670528*5 by omega)
    have val : (13276179271+7739670528*5:ℕ).log2=35 := by decide
    rw [val] at h
    omega
  · have hscale : 13276179271+7739670528*c ≤ 2^33*(c+1) := by norm_num; omega
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=c+1))
      (by decide : 0<(2:ℕ)^33)
    have hpow : 13276179271+7739670528*c < 2^(33+((c+1).log2+1)) := by
      rw [pow_add]
      exact hscale.trans_lt h
    have hlog := (Nat.log2_lt (by positivity : (13276179271+7739670528*c:ℕ)≠0)).mpr hpow
    omega

private theorem numeric_envelope (c : ℕ) :
    nearOptimalDepth 45 (max 178 ((13276179271+7739670528*c).log2+1)) c
      (543178972174762+316659348799488*3^178) ≤ max 331 ((c+1).log2+79) := by
  have h := source_bits_envelope c
  have hc : c.log2 ≤ (c+1).log2 := log_mono_nat (Nat.le_succ c)
  have u : (543178972174762+316659348799488*3^178:ℕ).log2=330 := by decide
  unfold nearOptimalDepth
  rw [u]
  omega

/-- The finite exceptional-cofactor cutoff costs at most 331 bits. The
center-dependent term costs at most 79 bits beyond floor(log₂(c+1)). -/
theorem paper_precision_envelope (c : ℕ) :
    monotoneDepth paperRequests 45 178 c ≤ max 331 ((c+1).log2+79) := by
  obtain ⟨a,b,h,k⟩ := exact_paper_coefficient_maxima
  unfold monotoneDepth sourceDepth
  rw [a,b,h,k]
  exact numeric_envelope c

theorem paper_outside_at_envelope (c : ℕ) (outside : ¬S c) {p : ℕ}
    (hd : p ≡ c [MOD 2^(max 331 ((c+1).log2+79))]) (ho : p ≡ c [MOD 3^16]) : ¬S p :=
  paper_outside_at_monotoneDepth c outside
    (hd.of_dvd (pow_dvd_pow 2 (paper_precision_envelope c))) ho

#print axioms paper_precision_envelope
#print axioms paper_outside_at_envelope

end CollatzConjecture.FullHorizonOccupancy
