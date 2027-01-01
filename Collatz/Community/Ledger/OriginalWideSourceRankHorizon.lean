import Collatz.Community.Ledger.OriginalPrimitiveRankOwnership
import Collatz.Community.Ledger.WidePaidEnumeration
import Collatz.Community.Ledger.OriginalWideIncomingHorizon

/-! # Smaller partners of the actual least live source on the wide residual

The wide address determines the parent modulo `2^12*3^8`. Only row
zero owns an incident paper request on this entire progression. Thus
the lower bound for all smaller incoming trajectories applies with the
least live source itself as both the rank cutoff and the visited orbit.
-/
namespace CollatzConjecture.OriginalWideSourceRankHorizon

open Function WidePaidProgression
open WidePaidEnumeration (term count first_spec parent_gt_parameter)
open TriplingMersenneSupport (S paperRequests)
open OriginalPrimitiveRankOwnership (Wide wide_tau_eq)
local notation "T" => shortcutStep

noncomputable abbrev rank (B : ℕ) := LeastLiveSourceRank.tau Nat.size paperRequests B

/-- The two parts of the published address force the full residue at
which the complete paper table has just one possible source row. -/
theorem parent_class {m w : ℕ} (hm : 1 ≤ m) (ph : Phase m w) : Wide (parent m w) := by
  let B:=parent m w
  obtain ⟨row,addr⟩:=WidePaidProgression.address hm ph
  have eqn : 243*B+34=32*(2^(1000*m)*w) := by rw [row];unfold B parent;omega
  have multiple : 2^12∣243*B+34 := by
    rw [eqn]
    exact ((pow_dvd_pow (2:ℕ) (by omega : 12 ≤ 1000*m)).mul_right w).mul_left 32
  have binary : B ≡ 4753450 [MOD 4096] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : (4096:ℕ).Coprime 243)
    apply Nat.ModEq.add_right_cancel' 34
    exact (Nat.modEq_zero_iff_dvd.mpr multiple).trans (by decide +kernel : 0 ≡ 243*4753450+34 [MOD 4096])
  have sub : 6*B-1 ≡ 32 [MOD 3*6561] := addr.of_dvd (pow_dvd_pow (3:ℕ) (by omega : 9 ≤ 10*m))
  have pos : 1 ≤ 6*B := by unfold B parent;omega
  have sum : 6*B ≡ 33 [MOD 3*6561] := by simpa only [Nat.sub_add_cancel pos] using sub.add_right 1
  have smaller : 2*B ≡ 11 [MOD 6561] := Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0)
    (by simpa only [←Nat.mul_assoc] using sum : 3*(2*B) ≡ 3*11 [MOD 3*6561])
  have ternary : B ≡ 4753450 [MOD 6561] := Nat.ModEq.cancel_left_of_coprime (by decide : (6561:ℕ).Coprime 2)
    (smaller.trans (by decide +kernel : 11 ≡ 2*4753450 [MOD 6561]))
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (4096:ℕ).Coprime 6561)).mp ⟨binary,ternary⟩

/-- This phase is valid at every index, including beyond the selected finite block. -/
theorem index_class {m : ℕ} (hm : 1 ≤ m) (t : ℕ) : Wide (parent m (term m t)) :=
  parent_class hm (phase_add (first_spec m).2.2 t)

/-- At a sparse parent the rank belongs to the physical source displayed
in the theorem. The two comparisons use arbitrary incoming path lengths. -/
structure Bound (B m : ℕ) : Prop where
  rank_eq : rank B=4*B-1
  inside : ∀ {p t j : ℕ}, 0<p → p<rank B → t ≤ (rank B).size → T^[j] p=T^[t] (rank B) →
    10*m ≤ shortcutOddCount j p ∧ (rank B).size<126*shortcutOddCount j p
  low_cost : ∀ {p t j : ℕ}, 0<p → p<rank B → T^[j] p=T^[t] (rank B) →
    shortcutOddCount j p<10*m → (rank B).size+324*m+7<t

private theorem lift_bound {B m : ℕ} (phase : Wide B) (s : S B)
    (early : ∀ {p t j : ℕ}, 0<p → p<4*B-1 → t ≤ (4*B-1).size → T^[j] p=T^[t] (4*B-1) →
      10*m ≤ shortcutOddCount j p ∧ (4*B-1).size<126*shortcutOddCount j p)
    (late : ∀ {p t j : ℕ}, 0<p → p<4*B-1 → T^[j] p=T^[t] (4*B-1) →
      shortcutOddCount j p<10*m → (4*B-1).size+324*m+7<t) : Bound B m := by
  have eqn : rank B=4*B-1 := wide_tau_eq phase s
  refine ⟨eqn,?_,?_⟩ <;> rw [eqn]
  · exact @early
  · exact @late

private theorem select_from_blocks {blocks : ℕ→Finset ℕ}
    (many : ∃ m₀, ∀ m ≥ m₀, 0<(blocks m).card)
    (large : ∀ {m B : ℕ}, 13 ≤ m → B∈blocks m → m<B) (H L : ℕ) :
    ∃ m ≥ max 13 H, ∃ B>L, B∈blocks m := by
  obtain ⟨m₀,pos⟩:=many
  let m:=max (max 13 H) (max m₀ L)
  have left : max 13 H ≤ m := le_max_left ..
  have right : max m₀ L ≤ m := le_max_right ..
  obtain ⟨B,mem⟩:=Finset.card_pos.mp (pos m ((le_max_left m₀ L).trans right))
  exact ⟨m,left,B,((le_max_right m₀ L).trans right).trans_lt (large ((le_max_left 13 H).trans left) mem),mem⟩

open WidePaidInfinitude (paidMisses population)
open TriplingFullHorizonResidual (Residual4)
open OriginalWideRowZeroIncoming (Source)

private theorem population_index {B m : ℕ} (mem : B∈paidMisses m) :
    ∃ t<count m, parent m (term m t)=B := by
  classical
  have pop : B∈population m := (Finset.mem_filter.mp mem).1
  obtain ⟨t,inside,eqn⟩:=Finset.mem_image.mp pop
  exact ⟨t,Finset.mem_range.mp inside,eqn⟩

/-- Every historical fourth-residual member of the wide family has the
stated obstruction at the cutoff of the least-live-source rank. -/
theorem every_miss {B m : ℕ} (hm : 13 ≤ m) (mem : B∈paidMisses m) :
    S B ∧ Residual4 B ∧ Source B m ∧ Bound B m := by
  obtain ⟨s,res,src,clock⟩:=OriginalWideIncomingHorizon.every_miss hm mem
  obtain ⟨t,_,eqn⟩:=population_index mem
  have phase : Wide B := eqn ▸ index_class (by omega : 1 ≤ m) t
  exact ⟨s,res,src,lift_bound phase s (@clock.inside) (@clock.low_cost)⟩

/-- Both the scale and the parent are arbitrarily large. Retaining
membership keeps the individual cutoff tied to the displayed block. -/
theorem cofinal (H L : ℕ) : ∃ m ≥ max 13 H, ∃ B>L,
    B∈paidMisses m ∧ S B ∧ Residual4 B ∧ Source B m ∧ Bound B m := by
  classical
  obtain ⟨m₀,counted⟩:=WidePaidSeparation.full_clock_separation.2.2.1
  have many : ∃ b, ∀ m ≥ b, 0<(paidMisses m).card := ⟨m₀,fun m low=>by have := (counted m low).2.2;omega⟩
  have big {m B : ℕ} (hm : 13 ≤ m) (mem : B∈paidMisses m) : m<B := by
    obtain ⟨t,_,eqn⟩:=population_index mem
    exact (parent_gt_parameter (m:=m) (by omega) t).trans_eq eqn
  obtain ⟨m,high,B,above,mem⟩:=select_from_blocks many (@big) H L
  exact ⟨m,high,B,above,mem,every_miss ((le_max_left 13 H).trans high) mem⟩

#print axioms parent_class
#print axioms every_miss
#print axioms cofinal
end CollatzConjecture.OriginalWideSourceRankHorizon
