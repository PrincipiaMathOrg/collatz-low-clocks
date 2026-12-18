import Collatz.Community.Ledger.EvenCoverParentDensity
import Collatz.Community.Ledger.WholeParentSharpEndpoint
import Collatz.Community.Ledger.WholeParentRarePrefix
import Collatz.Community.Ledger.WholeParentPowerBlocks

namespace CollatzConjecture.WholeParentSaving
open Finset EvenCoverParentDensity TriplingNineStackedThree WholeParentPowerBlocks
open Function

private theorem ready_at {B k o : ℕ} (size : 2^k≤B)
    (endpoints : ∀ x, 0<x → x≤9*B → shortcutOddCount k x≤o →
      0<shortcutStep^[k] x ∧ CommonRankParentTail.budget*shortcutStep^[k] x<B)
    (low : shortcutOddCount k B ≤ o) (high : shortcutOddCount k (9*B-1) ≤ o) : Ready B=true := by
  have bp : 0<B := (Nat.two_pow_pos _).trans_le size
  obtain ⟨p,q⟩:=endpoints B bp (by omega) low
  obtain ⟨r,s⟩:=endpoints (9*B-1) (by omega) (by omega) high
  have clock := (Nat.le_log2 bp.ne').mpr size
  apply ready_of (j:=k) (clock.trans (le_max_right _ _))
  exact decide_eq_true ⟨p,r,q,s⟩

theorem parent100 {n B : ℕ} (large : 32≤n) (size : 2^(100*n)≤B)
    (low : shortcutOddCount (100*n) B ≤ 60*n) (high : shortcutOddCount (100*n) (9*B-1) ≤ 60*n) :
    Ready B=true :=
  ready_at size (fun _ => WholeParentSharpEndpoint.endpoint large size) low high

theorem parent680 {n B : ℕ} (large : 2420≤n) (size : 2^(680*n)≤B)
    (low : shortcutOddCount (680*n) B ≤ 429*n) (high : shortcutOddCount (680*n) (9*B-1) ≤ 429*n) :
    Ready B=true :=
  ready_at size (fun _ => WholeParentSharpEndpoint.strong_endpoint large size) low high

private theorem small (X : ℕ) : (exceptional X).card ≤ X := by
  exact (card_filter_le ..).trans (by simp)

theorem partial100 (n : ℕ) (large : 32≤n) (X : ℕ) (room : 2^(100*n)≤X) :
    4^n*(exceptional X).card ≤ 4^n*(exceptional (2^(100*n))).card+6*X := by
  have sub : exceptional X ⊆ exceptional (2^(100*n)) ∪ CommonRankParentTail.bad n X := by
    intro B hb
    obtain ⟨within,bot,unpaid⟩:=mem_filter.mp hb
    by_cases early : B≤2^(100*n)
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp within).1,early⟩,bot,unpaid⟩
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨within,?_⟩
      by_contra! good
      exact unpaid (accepts_of (parent100 large (by omega) good.1 good.2))
  have ub:=(card_le_card sub).trans (card_union_le ..)
  have sum:=Nat.mul_le_mul_left (4^n) ub
  rw [Nat.mul_add] at sum
  have cap:=CommonRankParentTail.counts n X
  change 4^n*(CommonRankParentTail.bad n X).card ≤ 2*(X+1+2^(100*n)) at cap
  have pos:=Nat.two_pow_pos (100*n)
  omega

theorem partial_block (n : ℕ) (large : 2420≤n) (X : ℕ) (room : period^n≤X) :
    gain^n*(exceptional X).card ≤ gain^n*(exceptional (period^n)).card+6*X := by
  have width : period^n=2^(680*n) := by unfold period;rw [pow_mul]
  have sub : exceptional X ⊆ exceptional (period^n) ∪ WholeParentRarePrefix.bad n X := by
    intro B hb
    obtain ⟨within,bot,unpaid⟩:=mem_filter.mp hb
    by_cases early : B≤period^n
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp within).1,early⟩,bot,unpaid⟩
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨within,?_⟩
      by_contra! good
      exact unpaid (accepts_of (parent680 large (by omega) good.1 good.2))
  have ub:=(card_le_card sub).trans (card_union_le ..)
  have sum:=Nat.mul_le_mul_left (gain^n) ub
  rw [Nat.mul_add] at sum
  have cap:=WholeParentRarePrefix.counts n X
  change gain^n*(WholeParentRarePrefix.bad n X).card ≤ 2*(X+1+2^(680*n)) at cap
  have pos:=Nat.two_pow_pos (680*n)
  omega

/-- This bounds the exact finite same-rank classifier for all original parents. -/
theorem power_saving {X : ℕ} (large : cutoff≤X) :
    (exceptional X).card^20 ≤ constant*X^19 :=
  power (fun X => (exceptional X).card) small partial_block large

/-- The requested 49/50 exponent, with explicit constants. -/
theorem requested {X : ℕ} (large : cutoff≤X) :
    (exceptional X).card^50 ≤ constant^2*X^49 := by
  have high := Nat.pow_le_pow_left (power_saving large) 2
  have lo := Nat.pow_le_pow_left (small X) 10
  have combined := Nat.mul_le_mul high lo
  have positive : 0<cutoff := by unfold cutoff;exact Nat.pow_pos (Nat.two_pow_pos _)
  have px := positive.trans_le large
  have extra : X^48 ≤ X^49 := Nat.pow_le_pow_right px (by decide)
  calc
    _ = ((exceptional X).card^20)^2*(exceptional X).card^10 := by ring
    _ ≤ (constant*X^19)^2*X^10 := combined
    _ = constant^2*X^48 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ extra

/-- The same exponent for any original arithmetic row in its own index. -/
theorem progression_saving (a d N : ℕ) (pd : 0<d) (large : cutoff≤N) :
    (progression a d N).card^20 ≤ (constant*(a+d)^19)*N^19 := by
  have inject : (progression a d N).card ≤ (exceptional (a+d*N)).card := by
    apply card_le_card_of_injOn (fun k => a+d*k) _
      (by intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left pd (Nat.add_left_cancel e))
    intro k hk
    obtain ⟨within,flags⟩:=mem_filter.mp hk
    obtain ⟨pos,small⟩:=mem_Icc.mp within
    change a+d*k ∈ exceptional (a+d*N)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith only [Nat.mul_pos pd pos],Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _⟩,flags⟩
  have room := Nat.le_mul_of_pos_left N pd
  have bound:=power_saving (X:=a+d*N) (by omega)
  have pc : 0<cutoff := by unfold cutoff;exact Nat.pow_pos (Nat.two_pow_pos _)
  have lower : 0<N := pc.trans_le large
  have one:=Nat.le_mul_of_pos_right a lower
  have size : a+d*N ≤ (a+d)*N := by rw [Nat.add_mul];omega
  calc
    _ ≤ _ := (Nat.pow_le_pow_left inject 20).trans bound
    _ ≤ constant*((a+d)*N)^19 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 19)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

end CollatzConjecture.WholeParentSaving
