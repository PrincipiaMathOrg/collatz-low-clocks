import Collatz.Community.Ledger.RegistryRowZeroWordCount
import Collatz.Community.Ledger.RegistryRowWordInjection
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! The original sparse set in one physical band is bounded by its
literal row zero, plus the sum of the actual surviving parameter counts
over every other occurrence in the canonical table. -/
set_option maxRecDepth 15000
set_option maxHeartbeats 500000
namespace CollatzConjecture.RegistryParentCover
open TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryRowZeroWordCount
open FullHorizonOccupancy RegistryRowWordInjection Finset

def first : RequestRay := ⟨615,576,154,144⟩

theorem table_split : paperRequests=first::paperRequests.tail := rfl

attribute [local irreducible] paperRequests

noncomputable def params (r : RequestRay) (L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^(L+1))).filter fun t => InBand r L t ∧ Live (source r t)

noncomputable def bandOf (p : ℕ → Prop) (L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^L) (2^(L+1))).filter p

noncomputable def actual (L : ℕ) := bandOf S L

noncomputable def unionRows (L : ℕ) : List RequestRay → Finset ℕ
  | [] => ∅
  | r::rs => (params r L).image (parent r) ∪ unionRows L rs

theorem in_union {r : RequestRay} {rs : List RequestRay} {L t : ℕ}
    (row : r ∈ rs) (ht : t ∈ params r L) : parent r t ∈ unionRows L rs := by
  induction rs with
  | nil => simp at row
  | cons q rs ih => 
    rcases List.mem_cons.mp row with e|mem
    · subst q;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
    · exact Finset.mem_union_right _ (ih mem)

private theorem cover_occurrence {rs : List RequestRay} {r : RequestRay} {t L x : ℕ}
    (row : r ∈ first::rs) (pos : 0<r.parentStride) (hpar : parent r t=x)
    (band : x ∈ Finset.Ico (2^L) (2^(L+1))) (live : Live (source r t)) :
    x ∈ rowZeroBand L ∪ unionRows L rs := by
  classical
  have bin := Finset.mem_Ico.mp band
  have tv : t ≤ parent r t := by
    have v:=Nat.mul_le_mul_right t (show 1 ≤ r.parentStride by omega)
    simp only [Nat.one_mul] at v
    unfold parent
    omega
  rcases List.mem_cons.mp row with e|other
  · subst r
    have shape : 4*x-1=source first t := by
      change 154+144*t=x at hpar
      change 4*x-1=615+576*t
      omega
    have firstX : 154 ≤ x ∧ x%144=10 := by
      change 154+144*t=x at hpar
      omega
    have alive : Live (4*x-1) := by rw [shape]; exact live
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨band,firstX.1,firstX.2,alive⟩)
  · apply Finset.mem_union_right
    rw [←hpar]
    apply in_union other
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(show InBand r L t by unfold InBand; rwa [hpar]),live⟩

private theorem subset_of_rows (p : ℕ → Prop) (rows rs : List RequestRay) (K L : ℕ)
    (split : rows=first::rs) (support : ∀ x, p x → sparse Nat.size rows x=true)
    (bounds : RayBounds rows K) : bandOf p L ⊆ rowZeroBand L ∪ unionRows L rs := by
  classical
  intro x hx
  have parts : x ∈ Finset.Ico (2^L) (2^(L+1)) ∧ p x := Finset.mem_filter.mp hx
  obtain ⟨r,mem,t,pos,hpar,_,survive⟩ := sparse_iff.mp (support x parts.2)
  have row : r ∈ first::rs := split ▸ mem
  apply cover_occurrence row pos hpar parts.1
  have rb := (bounds r mem).2 t
  have positive : 0<source r t := by
    by_contra! h
    have n : source r t=0 := by omega
    have less := rb.2.2
    rw [n,Nat.mul_zero] at less
    omega
  have eql : (source r t).size=(source r t).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le positive.ne'))
  change drops (source r t) (source r t).size (source r t)=false at survive
  rw [eql] at survive
  exact (live_iff_drops positive).mpr survive

theorem original_subset (L : ℕ) : actual L ⊆ rowZeroBand L ∪ unionRows L paperRequests.tail :=
  subset_of_rows S paperRequests paperRequests.tail 196609 L table_split
    (fun _ h => h) OneFamilyPaperRequestBounds.paper_ray_bounds

theorem union_bound (L : ℕ) (rs : List RequestRay) :
    (unionRows L rs).card ≤ (rs.map fun r => (params r L).card).sum := by
  induction rs with
  | nil => simp [unionRows]
  | cons r rs ih => 
    simp only [unionRows,List.map_cons,List.sum_cons]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le ih)

private theorem covered_count (A : Finset ℕ) (rs : List RequestRay) (L : ℕ)
    (sub : A ⊆ rowZeroBand L ∪ unionRows L rs) :
    A.card ≤ (rowZeroBand L).card+(rs.map fun r => (params r L).card).sum :=
  (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (union_bound L rs) _))

theorem actual_count (L : ℕ) : (actual L).card ≤ (rowZeroBand L).card+
    (paperRequests.tail.map fun r => (params r L).card).sum :=
  covered_count (actual L) paperRequests.tail L (original_subset L)

/-- Every member of the literal row-zero denominator is one actual row-zero
occurrence. This lets the finite middle DP include its (6,7,5) signature. -/
theorem zero_count_le_params (L : ℕ) : (rowZeroBand L).card ≤ (params first L).card := by
  classical
  have subset : rowZeroBand L ⊆ (params first L).image (parent first) := by
    intro B hb
    obtain ⟨band,gate⟩ := Finset.mem_filter.mp hb
    obtain ⟨least,phase,live⟩ := gate
    let t:=(B-154)/144
    have shape : 154+144*t=B := by
      have spl := Nat.mod_add_div B 144
      dsimp [t];omega
    have eq : parent first t=B := shape
    have src : source first t=4*B-1 := by change 615+576*t=_;omega
    have high := (Finset.mem_Ico.mp band).2
    apply Finset.mem_image.mpr
    refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩,eq⟩
    · unfold InBand; rw [eq]; exact Finset.mem_Ico.mp band
    · rwa [src]
  exact (Finset.card_le_card subset).trans Finset.card_image_le

private theorem include_first (A z : ℕ) (rows rs : List RequestRay) (L : ℕ)
    (eq : rows=first::rs) (cover : A ≤ z+(rs.map fun r => (params r L).card).sum)
    (head : z ≤ (params first L).card) : A ≤ (rows.map fun r => (params r L).card).sum := by
  rw [eq,List.map_cons,List.sum_cons]
  exact cover.trans (Nat.add_le_add_right head _)

theorem all_occurrences (L : ℕ) :
    (actual L).card ≤ (paperRequests.map fun r => (params r L).card).sum :=
  include_first (actual L).card (rowZeroBand L).card paperRequests paperRequests.tail L
    table_split (actual_count L) (zero_count_le_params L)

end CollatzConjecture.RegistryParentCover
