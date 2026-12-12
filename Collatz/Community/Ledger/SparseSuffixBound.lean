import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection

namespace CollatzConjecture.SparseSuffixBound
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open Finset
set_option maxHeartbeats 950000

def bits (n : ℕ) : Finset (List Bool) :=
  (univ : Finset (Fin n → Bool)).image List.ofFn

theorem bits_size (n : ℕ) : (bits n).card=2^n := by
  rw [bits,card_image_of_injective _ List.ofFn_injective]
  simp

theorem bits_iff (n : ℕ) (v : List Bool) : v∈bits n ↔ v.length=n := by
  unfold bits
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩:=mem_image.mp h
    simp
  · rintro rfl
    exact mem_image.mpr ⟨v.get,mem_univ _,List.ofFn_get _⟩

def cyl (L : ℕ) (w : List Bool) := (bits (L-w.length)).image (· ++ w)

theorem cyl_size (L : ℕ) (w : List Bool) : (cyl L w).card=2^(L-w.length) := by
  unfold cyl
  rw [card_image_of_injective _ (by intro a b h;exact List.append_cancel_right h),bits_size]

theorem disjoint_words {R : ℕ} {u v : List Bool} (a : First R u) (b : First R v)
    (ne : u ≠ v) (L : ℕ) : Disjoint (cyl L u) (cyl L v) := by
  apply Finset.disjoint_left.mpr
  intro z zu zv
  obtain ⟨s,_,eq⟩:=mem_image.mp zu
  obtain ⟨t,_,eq'⟩:=mem_image.mp zv
  rcases List.append_eq_append_iff.mp (eq.trans eq'.symm) with ⟨p,_,ep⟩|⟨p,_,ep⟩
  · exact a.2 p v ep (by intro h;rw [h,List.nil_append] at ep;exact ne ep) b.1
  · exact b.2 p u ep (by intro h;rw [h,List.nil_append] at ep;exact ne ep.symm) a.1

theorem kraft {R L : ℕ} (s : Finset (List Bool)) (ok : ∀ w∈s, First R w)
    (len : ∀ w∈s,w.length≤L) : ∑ w∈s, 2^(L-w.length) ≤ (2:ℕ)^L := by
  have dis : (↑s : Set (List Bool)).PairwiseDisjoint (cyl L) :=
    fun u hu v hv ne => disjoint_words (ok u hu) (ok v hv) ne L
  have inc : s.biUnion (cyl L) ⊆ bits L := by
    intro z zh
    obtain ⟨w,hw,zw⟩:=mem_biUnion.mp zh
    obtain ⟨v,h,rfl⟩:=mem_image.mp zw
    rw [bits_iff,List.length_append,(bits_iff _ _).mp h,Nat.sub_add_cancel (len w hw)]
  have bound:=card_le_card inc
  rw [card_biUnion dis,bits_size] at bound
  simpa only [cyl_size] using bound

#print axioms kraft
end CollatzConjecture.SparseSuffixBound
