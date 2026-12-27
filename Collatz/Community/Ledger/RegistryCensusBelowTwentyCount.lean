import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.RegistryCensusBelowTwentyData
import Collatz.Community.Ledger.RegistryCensusBelowTwentyLower

/-! Counting core of the census below band twenty (part lean-703981cf2fcb):
`S B` splits into a live row-zero parent or an occurrence on one of the other
18,821 rays (`split`), whence `#S_L ≤ #S0_L + occ L rest` (`census_le`); and the
explicit live cofactors inject into `S0_L` (`lower_le`). -/
namespace CollatzConjecture.RegistryCensusBelowTwenty

open Finset TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem below_spec {r : RequestRay} (h : 0 < r.parentStride) (X t : ℕ) :
    t < below X r ↔ parent r t < X := by
  unfold below parent
  split_ifs with hb
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le h, Nat.mul_comm t]
    omega
  · constructor
    · intro h'; omega
    · intro h'; omega

theorem ray_band_card (L : ℕ) (r : RequestRay) [DecidablePred (fun B => ∃ t, 0 < r.parentStride ∧ parent r t = B)] :
    ((Ico (2^L) (2^(L+1))).filter (fun B => ∃ t, 0 < r.parentStride ∧ parent r t = B)).card
      ≤ bandOcc L r := by
  by_cases h : 0 < r.parentStride
  · calc _ ≤ ((Ico (below (2^L) r) (below (2^(L+1)) r)).image (parent r)).card := by
          apply card_le_card
          intro B hB
          simp only [mem_filter, mem_Ico] at hB
          obtain ⟨⟨lo, hi⟩, t, -, rfl⟩ := hB
          refine mem_image.mpr ⟨t, mem_Ico.mpr ⟨?_, (below_spec h _ _).mpr hi⟩, rfl⟩
          exact Nat.le_of_not_lt (fun h' => absurd ((below_spec h _ _).mp h') (by omega))
      _ ≤ (Ico (below (2^L) r) (below (2^(L+1)) r)).card := card_image_le
      _ = bandOcc L r := by simp [bandOcc]
  · have e : (Ico (2^L) (2^(L+1))).filter (fun B => ∃ t, 0 < r.parentStride ∧ parent r t = B) = ∅ := by
      apply filter_false_of_mem
      rintro B - ⟨t, ht, -⟩
      exact h ht
    rw [e]
    simp

open Classical in
theorem union_card (L : ℕ) (l : List RequestRay) :
    ((Ico (2^L) (2^(L+1))).filter
      (fun B => ∃ r ∈ l, ∃ t, 0 < r.parentStride ∧ parent r t = B)).card ≤ occ L l := by
  induction l with
  | nil => simp [occ]
  | cons r l ih =>
    calc _ ≤ ((Ico (2^L) (2^(L+1))).filter (fun B => ∃ t, 0 < r.parentStride ∧ parent r t = B) ∪
            (Ico (2^L) (2^(L+1))).filter
              (fun B => ∃ r ∈ l, ∃ t, 0 < r.parentStride ∧ parent r t = B)).card := by
          apply card_le_card
          intro B
          simp only [mem_filter, mem_union, List.mem_cons]
          rintro ⟨hB, r', hr', ht⟩
          rcases hr' with rfl | hr'
          · exact Or.inl ⟨hB, ht⟩
          · exact Or.inr ⟨hB, r', hr', ht⟩
      _ ≤ _ := card_union_le _ _
      _ ≤ bandOcc L r + occ L l := Nat.add_le_add (ray_band_card L r) ih
      _ = occ L (r :: l) := by simp [occ]

/-- The other 18,821 rows of the request table (all but row zero). -/
def rest : List RequestRay := mersenneRay :: chunks.flatMap decodeChunk

theorem paper_eq : paperRequests = ⟨615,576,154,144⟩ :: rest := rfl

theorem size_eq_log2_succ {n : ℕ} (hn : 0 < n) : Nat.size n = n.log2 + 1 := by
  have h1 : Nat.size n ≤ n.log2 + 1 := Nat.size_le.mpr (Nat.lt_log2_self)
  have h2 : n.log2 < Nat.size n := Nat.lt_size.mpr (Nat.log2_self_le (by omega))
  omega

/-- Row-zero support: the literal right-hand set of the census. -/
def R0 (B : ℕ) : Prop := 154 ≤ B ∧ B % 144 = 10 ∧ FullHorizonOccupancy.Live (4*B-1)

theorem split {B : ℕ} (h : S B) :
    R0 B ∨ ∃ r ∈ rest, ∃ t, 0 < r.parentStride ∧ parent r t = B := by
  obtain ⟨r, hr, t, hs, hp, hm, hd⟩ := sparse_iff.mp h
  rw [paper_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · left
    change 154 + 144*t = B at hp
    change drops (615+576*t) (Nat.size (615+576*t)) (615+576*t) = false at hd
    have e : 4*B-1 = 615+576*t := by omega
    refine ⟨by omega, hm, ?_⟩
    rw [e, FullHorizonOccupancy.live_iff_drops (by omega)]
    rwa [size_eq_log2_succ (by omega)] at hd
  · exact Or.inr ⟨r, hr, t, hs, hp⟩

open Classical in
theorem census_le (L : ℕ) :
    ((Ico (2^L) (2^(L+1))).filter S).card ≤
      ((Ico (2^L) (2^(L+1))).filter R0).card + occ L rest := by
  calc _ ≤ ((Ico (2^L) (2^(L+1))).filter R0 ∪ (Ico (2^L) (2^(L+1))).filter
            (fun B => ∃ r ∈ rest, ∃ t, 0 < r.parentStride ∧ parent r t = B)).card := by
          apply card_le_card
          intro B
          simp only [mem_filter, mem_union]
          rintro ⟨hB, hS⟩
          rcases split hS with h | h
          · exact Or.inl ⟨hB, h⟩
          · exact Or.inr ⟨hB, h⟩
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (union_card L rest) _

theorem log2_eq {n k : ℕ} (lo : 2^k ≤ n) (hi : n < 2^(k+1)) : n.log2 = k := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  have h1 : n.log2 < k+1 := (Nat.log2_lt hn).mpr hi
  have h2 : k ≤ n.log2 := (Nat.le_log2 hn).mpr lo
  omega

open Classical in
theorem lower_le (L : ℕ) : lowerCount L ≤ ((Ico (2^L) (2^(L+1))).filter R0).card := by
  unfold lowerCount
  apply card_le_card_of_injOn (fun t => 154+144*t)
  · intro t ht
    simp only [coe_filter, mem_coe, mem_filter, mem_range, mem_Ico, Set.mem_setOf_eq] at ht ⊢
    obtain ⟨-, lo, hi, hd⟩ := ht
    unfold R0
    refine ⟨⟨by omega, hi⟩, by omega, by omega, ?_⟩
    have p2 : 2^(L+2) = 4*2^L := by ring
    have p3 : 2^(L+3) = 4*2^(L+1) := by ring
    have hl : (4*(154+144*t)-1).log2 + 1 = L+3 := by
      rw [log2_eq (k := L+2) (by omega) (by omega)]
    rw [FullHorizonOccupancy.live_iff_drops (by omega), hl]
    exact hd
  · intro a _ b _ h
    simp only at h
    omega

#print axioms census_le
#print axioms lower_le

end CollatzConjecture.RegistryCensusBelowTwenty
