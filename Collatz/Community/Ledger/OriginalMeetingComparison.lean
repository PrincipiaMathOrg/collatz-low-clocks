import Collatz.Community.Ledger.AllPairedMeetingOrders
import Collatz.Community.Ledger.LiteralPairedMeetingWords
import Collatz.Community.Ledger.OriginalMeetingClockShares

/-!
# A separate family for every exact ordinary clock and an upper bound for every paired ordering

The two families occupy opposite 15th parity addresses. Every exact
clock J≥39 has positive lower relative share on original row 6138,
disjoint from every surviving balanced ordering on the original row12210
mechanism. At J=39 alone the new numerator eventually exceeds five
quarters of the entire old numerator at the same physical cutoff.
-/
namespace CollatzConjecture.OriginalMeetingComparison

open Function
open TriplingOneFamilySparseRequests (parent)
open TriplingMersenneSupport (S)
open SparseRow6138Meeting (row)
open OriginalMeetingClockShares (Optimal targetFloor optimal_of_large_target)
open OriginalSourceShareTransfer (sites funded)
open BalancedMeetingShareCeiling (upTo)
open OriginalDirectMeetingShares (ChartFamily chart_relative_share)

/-- All ordered lists, with literal positive row arithmetic, the actual
lower path, the terminal tie of the source, and its inclusive survival. -/
def Paired (B : ℕ) := ∃ w X t, LiteralPairedMeetingWords.Physical w B X t

def Row6138 (B : ℕ) := ∃ r, B=parent row r

def SeparateClock (J B : ℕ) := Row6138 B ∧ Optimal J B ∧ ¬Paired B

private theorem covered {B : ℕ} (h : Paired B) :
    AllPairedMeetingOrders.Covered LiteralPairedMeetingWords.grammar
      LiteralPairedMeetingWords.q LiteralPairedMeetingWords.a B := by
  obtain ⟨w,X,t,occ⟩ := h
  exact ⟨w,X,t,LiteralPairedMeetingWords.occurrence occ,LiteralPairedMeetingWords.length_eq w,
    LiteralPairedMeetingWords.path_of_physical occ⟩

private theorem covered_count (Y : ℕ) :
    (upTo Paired Y).card ≤ (upTo (AllPairedMeetingOrders.Covered LiteralPairedMeetingWords.grammar
      LiteralPairedMeetingWords.q LiteralPairedMeetingWords.a) Y).card := by
  classical
  apply Finset.card_le_card
  intro B mem
  obtain ⟨rng,yes⟩ := Finset.mem_filter.mp mem
  exact Finset.mem_filter.mpr ⟨rng,covered yes⟩

/-- An explicit finite bound on the entire concrete language. -/
theorem paired_finite (Y : ℕ) :
    2^64*(upTo Paired Y).card ≤ (sites Y).card+2^(6*(Nat.size Y/24)+136) :=
  (Nat.mul_le_mul_left (2^64) (covered_count Y)).trans (AllPairedMeetingOrders.finite ..)

/-- The limiting upper relative share is at most 1/2^64. -/
theorem paired_upper (K : ℕ) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    K*2^64*(upTo Paired Y).card ≤ (K+1)*(sites Y).card := by
  obtain ⟨Z,bound⟩ := AllPairedMeetingOrders.eventual K
  refine ⟨Z,fun Y big => (Nat.mul_le_mul_left _ (covered_count Y)).trans (bound Y big _ _ _)⟩

/-- The 15-step starter forces B=3978 mod 32768. The whole second
physical row instead has residue 20362, in the other half of the same
residue modulo 16384. This separation holds at every cutoff. -/
theorem row_disjoint {B : ℕ} (r : Row6138 B) : ¬Paired B := by
  obtain ⟨s,rfl⟩ := r
  rintro ⟨w,X,t,occ⟩
  obtain ⟨z,start,_⟩ := (Monks.path_append_iff _ _ _ _).mp occ.path
  have eq := start.equation
  rw [LiteralPairedMeetingWords.starter_spec.1,LiteralPairedMeetingWords.starter_spec.2.1,
    LiteralPairedMeetingWords.starter_spec.2.2] at eq
  change 81*(408866698+301989888*s)+5462=32768*z at eq
  omega

private theorem row_chart {g : ℕ} (deep : 21 ≤ g) :
    ChartFamily (SeparateClock (g+18)) (g+18) (SparseRow6138Transplant.modulus g)
      (SparseRow6138Transplant.residue g) (targetFloor (g+18)) := by
  intro n h t ch high survives
  obtain ⟨s,_,_,_,_,sp,cap,hit⟩ := SparseRow6138Transplant.transfer_row deep
    (SparseRow6138Transplant.residue_spec g).2 ch survives
  have inside : Row6138 (parent row s) := ⟨s,rfl⟩
  have pos : 0 < parent row s := by change 0 < 408866698+301989888*s;omega
  exact ⟨parent row s,pos,sp,⟨inside,optimal_of_large_target hit high,row_disjoint inside⟩,cap,hit.lower⟩

/-- These lower bounds count only genuine new row6138 parents at their
least maximum of two independent clocks. Every one is outside the full
paired-word construction. -/
theorem separate_clock_share {J : ℕ} (deep : 39 ≤ J) :
    (∀ Y, 51208120046 ≤ Y → (sites Y).card ≤
      18822*max (10*3^(J-10)) (20*targetFloor J) +
        (188220*3^(J-10))*(funded (SeparateClock J) Y).card) ∧
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, (sites Y).card ≤
      (376440*3^(J-10))*(funded (SeparateClock J) Y).card := by
  let g:=J-18
  have depth : 21 ≤ g := by dsimp [g];omega
  have len : g+18=J := by dsimp [g];omega
  have Q : SparseRow6138Transplant.modulus g=3^(J-10) := by
    rw [SparseRow6138Transplant.modulus,show g+8=J-10 by dsimp [g];omega]
  have pos : 0 < SparseRow6138Transplant.modulus g := by rw [Q];positivity
  have cop : (SparseRow6138Transplant.modulus g).Coprime 2 := by
    rw [Q];exact (by decide : Nat.Coprime 3 2).pow_left _
  simpa only [len,Q] using chart_relative_share pos cop (row_chart depth)

/-- At clock 39 the new disjoint population alone eventually exceeds
five quarters of the population from all paired words and all tails. -/
theorem clock39_exceeds_paired : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    5*(upTo Paired Y).card < 4*(funded (SeparateClock 39) Y).card := by
  let cost:=18822*max (10*3^29) (20*targetFloor 39)
  obtain ⟨x,growth⟩ := SparseOriginalCountGrowth.dominates_log (64*cost)
  obtain ⟨z,upper⟩ := paired_upper 64
  refine ⟨max 51208120046 (max x z),?_⟩
  intro Y big
  have eligible := (le_max_left 51208120046 (max x z)).trans big
  have tail := (le_max_right 51208120046 (max x z)).trans big
  have pop := growth Y ((le_max_left x z).trans tail)
  have mass : 64*cost ≤ (sites Y).card :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < Y.log2+25)).trans pop
  have upper' := upper Y ((le_max_right x z).trans tail)
  have low : (sites Y).card ≤ cost+(188220*3^29)*(funded (SeparateClock 39) Y).card :=
    (separate_clock_share (J:=39) (by decide)).1 Y eligible
  have pos : 0 < cost := by dsimp only [cost];positivity
  norm_num at upper' low
  omega

#print axioms paired_finite
#print axioms paired_upper
#print axioms row_disjoint
#print axioms separate_clock_share
#print axioms clock39_exceeds_paired
end CollatzConjecture.OriginalMeetingComparison
