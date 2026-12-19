import Collatz.Community.Ledger.SourcePriceFamilySupport
import Collatz.Community.Ledger.SourcePriceOriginalWallet
import Collatz.Community.Ledger.SymmetricShare

/-! Count a single subprogression of old-only parents whose two physical
    arms enter the literal original wallet at clock 117. -/

namespace CollatzConjecture.SourcePricePaidShare

open Finset FullHorizonOccupancy FullHorizonShare
open SourcePriceDeletionFamily SourcePriceFamilySupport SourcePriceOriginalWallet

private abbrev phase : ℕ := 316042028816059319544276624141
private abbrev parameter (t : ℕ) : ℕ := phase + 2^101*t
private abbrev seed : ℕ := 644230103976818053946093084166171947055
private abbrev sourceStride : ℕ := 2^124*243

def familyParent (t : ℕ) : ℕ := parentAt (parameter t)

private theorem source_identity (t : ℕ) : sourceAt (parameter t) = seed+sourceStride*t := by
  change 815151+2038431744*(316042028816059319544276624141+2535301200456458802993406410752*t) =
    644230103976818053946093084166171947055+5168038447611752913850001850369979711488*t
  omega

theorem paid_family (t : ℕ) : PaidCylinder (familyParent t) := by
  have e : familyParent t = residue+modulus*(817+6561*t) := by
    change 171946+429981696*(316042028816059319544276624141+2535301200456458802993406410752*t) =
      144878488075524733952713910171705258+166153499473114484112975882535043072*(817+6561*t)
    omega
  rw [e]
  exact Nat.add_mul_mod_self_left ..

/-- Old-only parents of this single progression, counted at physical cutoff X. -/
noncomputable def paidFamilyUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun B => TriplingMersenneSupport.S B ∧
    ¬SourcePriceReduction.Support B ∧ ∃ t, B = familyParent t

theorem omitted_of_mem {X B : ℕ} (mem : B ∈ paidFamilyUpTo X) :
    TriplingMersenneSupport.S B ∧ PaidCylinder B ∧ ¬Remaining B := by
  classical
  obtain ⟨_, live, deleted, t, rfl⟩ := mem_filter.mp mem
  have paid := paid_family t
  exact ⟨live, paid, fun h => h.2.elim deleted (fun miss => miss paid)⟩

private noncomputable def window (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (seed+2^124*(243*2^(m+17+1)))
             (seed+2^124*(243*(2*2^(m+17+1))))).filter
    (fun n => Nat.ModEq (2^124*243) n seed ∧ Live n)

private theorem slopes (i : ℕ) (hi : i ≤ 124) : 2^i ≤ shortcutSlope i seed := by
  have checked : ∀ k : Fin 125, 2^k.val ≤ shortcutSlope k.val seed := by decide +kernel
  exact checked ⟨i, by omega⟩

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4*(window m).card := by
  classical
  exact class_window_lower seed 124 243 10 17 m ⟨121, by decide⟩ slopes
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (h : n ∈ window m) : n = seed+sourceStride*(n/sourceStride) := by
  classical
  have res := (mem_filter.mp h).2.1
  have modn : n % sourceStride = seed :=
    (show n % sourceStride = seed % sourceStride from res).trans (by decide)
  exact (Nat.mod_add_div n sourceStride).symm.trans (congrArg (· + sourceStride*(n/sourceStride)) modn)

private theorem injective : Function.Injective familyParent := by
  intro a b eq
  change 171946+429981696*(phase+2535301200456458802993406410752*a) =
    171946+429981696*(phase+2535301200456458802993406410752*b) at eq
  omega

private theorem count (isolated : Isolated) {m X : ℕ} (bound : 2^(m+149) ≤ X) :
    tot dyadicBarrier m ≤ 4*(paidFamilyUpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => familyParent (n/sourceStride))
  · intro n hn
    let t := n/sourceStride
    have raw : n = seed+sourceStride*t := source_shape hn
    have eqn : n = sourceAt (parameter t) := raw.trans (source_identity t).symm
    have pos : 0 < n := by rw [raw]; exact Nat.lt_of_lt_of_le (by decide : 0 < seed) (Nat.le_add_right ..)
    have hw := mem_filter.mp hn
    have high : n < seed+sourceStride*(2*2^(m+17+1)) := by
      simpa only [sourceStride, Nat.mul_assoc] using (mem_Ico.mp hw.1).2
    rw [raw] at high
    have ht := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left high)
    have cutoff : familyParent t ≤ X := by
      have exp : (2:ℕ)^(m+17+1) = 2^m*262144 := by
        rw [show m+17+1=m+18 by omega, pow_add]
        rfl
      rw [exp] at ht
      apply Nat.le_trans _ bound
      rw [pow_add]
      have positive : 0 < 2^m := Nat.pow_pos (by decide : 0 < (2:ℕ))
      change 171946+429981696*(316042028816059319544276624141+2535301200456458802993406410752*t) ≤
        2^m*713623846352979940529142984724747568191373312
      omega
    have size : n.size = n.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
    have live : TriplingOneFamilySparseRequests.drops n n.size n = false := by
      rw [size]
      exact (live_iff_drops pos).mp hw.2.2
    have sourceLive : TriplingOneFamilySparseRequests.drops (sourceAt (parameter t))
        (sourceAt (parameter t)).size (sourceAt (parameter t)) = false := by
      rwa [← eqn]
    exact mem_filter.mpr ⟨mem_range.mpr (by change familyParent t < X+1; omega),
      old_of_survival _ sourceLive, absent_of_isolation isolated _, t, rfl⟩
  · intro a ha b hb eq
    have same := injective eq
    exact (source_shape ha).trans
      ((congrArg (fun t => seed+sourceStride*t) same).trans (source_shape hb).symm)

/-- The denominator counts all parents in S at the same cutoff X. -/
theorem original_wallet_positive_share (isolated : Isolated) (X : ℕ) (large : 2^149 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^154*(paidFamilyUpTo X).card := by
  classical
  have nx : X ≠ 0 := by omega
  have lx : 149 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2-149
  have em : m+149=X.log2 := by dsimp only [m]; omega
  have bound : 2^(m+149) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count isolated bound
  have allS := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046 ≤ 2^149).trans large)
  have grow := tot_add_le dyadicBarrier m 154
  rw [show m+154=X.log2+5 by omega] at grow
  calc
    _ ≤ 18822*(6*(2^154*(4*(paidFamilyUpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (grow.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms paid_family
#print axioms omitted_of_mem
#print axioms original_wallet_positive_share

end CollatzConjecture.SourcePricePaidShare
