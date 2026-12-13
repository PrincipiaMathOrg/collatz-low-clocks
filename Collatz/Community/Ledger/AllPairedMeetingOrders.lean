import Collatz.Community.Ledger.PermutedMeetingShareCeiling
import Collatz.Community.Ledger.ShortPairedMeetingWords

/-!
# Relative count of every balanced ordered block construction

The same cutoff Y is used throughout. A long enough original source
admits an injective reverse copy for each of 2^64 tags. Short original
sources have only two choices per lower block through most of the bit
length of their physical parent. These estimates apply simultaneously to
every finite ordered list, including all permutations of every pair of
block multiplicities and every surviving terminal parity suffix.
-/
namespace CollatzConjecture.AllPairedMeetingOrders

open TriplingMersenneSupport (S)
open ShortPairedMeetingWords (Grammar head ShortPath)
open PermutedMeetingShareCeiling (Occurrence Full)
open BalancedMeetingShareCeiling (upTo)

def Covered (g : Grammar) (q a : List Bool → ℕ) (B : ℕ) :=
  ∃ w X t, Occurrence q a w B X t ∧ (head g w).length=PermutedMeetingShareCeiling.length w ∧
    ∃ z, Monks.Path (head g w) B z

private theorem split {g : Grammar} {q a : List Bool → ℕ} {B : ℕ} (h : Covered g q a B) :
    Full q a B ∨ ShortPath g B := by
  obtain ⟨w,X,t,occ,len,z,run⟩ := h
  by_cases large : PermutedMeetingShareCeiling.p w ≤ Nat.size X
  · exact Or.inl ⟨w,X,t,occ,large⟩
  · have sm : Nat.size X < PermutedMeetingShareCeiling.length w+16 := Nat.lt_of_not_ge large
    have small := ShortPairedMeetingWords.short_size occ.arith.source_pos occ.arith.source_eq sm
    exact Or.inr ⟨w,z,run,by rwa [len]⟩

private theorem count_split (g : Grammar) (q a : List Bool → ℕ) (Y : ℕ) :
    (upTo (Covered g q a) Y).card ≤ (upTo (Full q a) Y).card+(upTo (ShortPath g) Y).card := by
  classical
  have contained : upTo (Covered g q a) Y ⊆ upTo (Full q a) Y ∪ upTo (ShortPath g) Y := by
    intro B mem
    obtain ⟨range,yes⟩ := Finset.mem_filter.mp mem
    obtain left|right := split yes
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨range,left⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨range,right⟩)
  exact (Finset.card_le_card contained).trans (Finset.card_union_le ..)

/-- A finite estimate with the original S at Y and a uniform quarter-power
exception for the entire ordered language. -/
theorem finite (g : Grammar) (q a : List Bool → ℕ) (Y : ℕ) :
    2^64*(upTo (Covered g q a) Y).card ≤ (upTo S Y).card+2^(6*(Nat.size Y/24)+136) := by
  have scale := Nat.mul_le_mul_left (2^64) (count_split g q a Y)
  rw [Nat.mul_add] at scale
  have lang := Nat.mul_le_mul_left (2^64) (ShortPairedMeetingWords.finite_count g Y)
  rw [←pow_add,show 64+(6*(Nat.size Y/24)+72)=6*(Nat.size Y/24)+136 by omega] at lang
  exact scale.trans (Nat.add_le_add (PermutedMeetingShareCeiling.full_count q a Y) lang)

/-- As K increases, this gives the upper limiting original-set share
1/2^64 for the union over all word lengths and all word orders. -/
theorem limiting_bound (K Y : ℕ) (large : 2^(197+256*(K*2^64+40)) ≤ Y)
    (g : Grammar) (q a : List Bool → ℕ) :
    K*2^64*(upTo (Covered g q a) Y).card ≤ (K+1)*(upTo S Y).card := by
  have scale := Nat.mul_le_mul_left (K*2^64) (count_split g q a Y)
  rw [Nat.mul_add] at scale
  have full := Nat.mul_le_mul_left K (PermutedMeetingShareCeiling.full_count q a Y)
  rw [←Nat.mul_assoc] at full
  have small := ShortPairedMeetingWords.negligible (K*2^64) Y large g
  have res := scale.trans (Nat.add_le_add full small)
  rwa [Nat.add_mul,Nat.one_mul]

theorem eventual (K : ℕ) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ g q a,
    K*2^64*(upTo (Covered g q a) Y).card ≤ (K+1)*(upTo S Y).card :=
  ⟨_,fun Y large g q a => limiting_bound K Y large g q a⟩

/-- The full language falls below the project threshold at every suitably
large cutoff, uniformly in the two block words and their addresses. -/
theorem below_one_per_thousand : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ g q a,
    1000*(upTo (Covered g q a) Y).card < (upTo S Y).card := by
  obtain ⟨Z,upper⟩ := eventual 1
  refine ⟨max Z (2^197),?_⟩
  intro Y large g q a
  have lim := upper Y ((le_max_left Z _).trans large) g q a
  have base : 2^197 ≤ Y := (le_max_right Z _).trans large
  have lo : 2^(94*((Y.log2-197)/256)) ≤ (upTo S Y).card := SparseOriginalCountGrowth.physical_lower Y base
  have pos : 0 < (2:ℕ)^(94*((Y.log2-197)/256)) := by positivity
  norm_num at lim
  omega

#print axioms finite
#print axioms limiting_bound
#print axioms below_one_per_thousand
end CollatzConjecture.AllPairedMeetingOrders
