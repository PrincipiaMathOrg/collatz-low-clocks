import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The same-cofactor tower jump by two grades suffices at the original ranks

The crest immediately above a nonfree crest has residue three modulo four.
Its next edge is free, so skipping that crest costs precisely the original
comparison. The global forward direction of the gap-two comparison alone
already implies Collatz, even with odd cofactors prime to three. A two-way
comparison across any fixed positive odd gap also suffices across all grades.
-/

namespace CollatzConjecture.SameCofactorTowerGap

open PhysicalBinaryRank (Tower UnitWindow EarlierSparse)
open private F freeJump from Collatz.Community.Ledger.DeepTowerBinaryBudget

def Gap (P : ℕ→Prop) (g d w : ℕ) : Prop :=
  P (3^g*w-1) ↔ P (3^(g+d)*w-1)

private theorem free {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {g w : ℕ} (crest : (3^g*w)%4=3) : Gap P g 1 w := by
  simpa only [Gap,F,pow_succ,show 3^g*3*w=3*(3^g*w) by ring] using
    freeJump (P:=P) inv (x:=3^g*w) crest

/-- The two proposed queries are equivalent pointwise, so the physical
price, the strict cutoffs and the original Below are literally the same. -/
theorem gap_two_at_price {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (near : (3^s*w)%4=1) : Tower P s w ↔ Gap P (s+2) 2 w := by
  have g3 : 3^(s+3)*w=27*(3^s*w) := by ring
  have freeNext := free (P:=P) inv (g:=s+3) (w:=w) (by rw [g3];omega)
  change (P _ ↔ P (3^(s+3)*w-1)) ↔ (P _ ↔ P (3^((s+3)+1)*w-1))
  exact iff_congr Iff.rfl freeNext

def GapWindow (P : ℕ→Prop) (d cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → d*(2^s*w)≤cap →
    ¬covered (2^s*w) → Gap P (s+2) 2 w

theorem window_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (d cap : ℕ) (covered : ℕ→Prop) : UnitWindow P d cap covered ↔ GapWindow P d cap covered := by
  constructor <;> intro h s w odd unit near price openAt
  · exact (gap_two_at_price inv near).mp (h s w odd unit near price openAt)
  · exact (gap_two_at_price inv near).mpr (h s w odd unit near price openAt)

def SparseGap : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B →
    TriplingMersenneSupport.S B → TriplingFullHorizonResidual.Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    GapWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ EarlierSparse B u)

def ThreeGap : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    GapWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B)

/-- Each gap-two test separately retains the force of the entire conjecture. -/
theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseGap) ∧ ((∀ n, 0<n → ReachesOne n) ↔ ThreeGap) := by
  constructor
  · rw [PhysicalBinaryRank.collatz_iff_sparse_units]
    constructor <;> intro h P inv B bp live r4 below
    · exact (window_iff inv ..).mp (h P inv B bp live r4 below)
    · exact (window_iff inv ..).mpr (h P inv B bp live r4 below)
  · rw [PhysicalBinaryRank.collatz_iff_three_units]
    constructor <;> intro h P inv B bot below
    · exact (window_iff inv ..).mp (h P inv B bot below)
    · exact (window_iff inv ..).mpr (h P inv B bot below)

private theorem split_three (n : ℕ) : 0<n → ∃ s w : ℕ, 0<w ∧ w%3≠0 ∧ n=3^s*w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos
    by_cases div : 3∣n
    · obtain ⟨q,form⟩ := div
      obtain ⟨s,w,wp,unit,eq⟩ := ih q (by omega) (by omega)
      exact ⟨s+1,w,wp,unit,by rw [form,eq,pow_succ];ring⟩
    · exact ⟨0,n,pos,fun z => div (Nat.dvd_of_mod_eq_zero z),by simp⟩

/-- Only the forward implication on positive nonfree crests is needed. -/
def ForwardTwo (P : ℕ→Prop) : Prop := ∀ g w : ℕ, 2≤g → Odd w → w%3≠0 →
  (3^g*w)%4=1 → P (3^g*w-1) → P (3^(g+2)*w-1)

private theorem to_level {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (test : ForwardTwo P) : DeepTowerJumpTwo.LevelTwo P := by
  intro c cut div near h
  obtain ⟨t,ct⟩ := div
  change c=9*t at ct
  obtain ⟨s,w,wp,unit,form⟩ := split_three t (by omega)
  let g:=s+2
  have cg : c=3^g*w := by rw [ct,form];dsimp [g];ring
  have ow : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra! bad
    have wz : w%2=0 := by omega
    have cz : c%2=0 := by rw [cg,Nat.mul_mod,wz];simp
    omega
  have phase : (3^g*w)%4=1 := by rwa [←cg]
  have high := test g w (by dsimp [g];omega) ow unit phase (by simpa only [←cg] using h)
  have step : 3^(g+1)*w=3*c := by rw [cg,pow_succ];ring
  have freeNext := free inv (g:=g+1) (w:=w) (by rw [step];omega)
  rw [← step]
  exact freeNext.mpr high

theorem collatz_iff_forward_two : (∀ n, 0<n → ReachesOne n) ↔ ForwardTwo ReachesOne := by
  constructor
  · intro all g w two odd _ _ _
    have wp : 0<w := by obtain ⟨q,e⟩ := odd;omega
    have gt : 2≤3^(g+2) := (by decide : 2≤3^1).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact all _ (by have := Nat.le_mul_of_pos_right (3^(g+2)) wp;omega)
  · intro test
    exact DeepTowerJumpTwo.collatz_iff_level_two.mpr
      (to_level OneFamilyChainEndToEnd.reachesOne_shortcut_invariant test)

/-- For an odd gap, the top two crests of the comparisons starting at
successive grades have a free joining edge. -/
theorem odd_to_adjacent {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {g w d : ℕ} (near : (3^g*w)%4=1) (odd : Odd d)
    (first : Gap P g d w) (second : Gap P (g+1) d w) : Gap P g 1 w := by
  obtain ⟨t,dt⟩ := odd
  have nine : ∀ t : ℕ, (9:ℕ)^t%4=1 := by
    intro a
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ,Nat.mul_mod,ih]
  have term : 3^d=3*9^t := by
    rw [dt,pow_succ,pow_mul,show (3:ℕ)^2=9 by decide,Nat.mul_comm]
  have phase : (3^(g+d)*w)%4=3 := by
    rw [show 3^(g+d)*w=3^d*(3^g*w) by rw [pow_add];ring,Nat.mul_mod,near,term,
      Nat.mul_mod 3 (9^t),nine]
  have next := free inv phase
  have joined : P (3^(g+d)*w-1) ↔ P (3^((g+1)+d)*w-1) := by
    simpa only [Gap,show g+d+1=g+1+d by omega] using next
  exact first.trans (joined.trans second.symm)

def AllGap (P : ℕ→Prop) (d : ℕ) : Prop :=
  ∀ g w : ℕ, 2≤g → Odd w → w%3≠0 → Gap P g d w

/-- Every fixed positive odd gap is also sufficient when both directions
are given on all grades and odd ternary units. -/
theorem collatz_iff_odd_gap {d : ℕ} (odd : Odd d) :
    (∀ n, 0<n → ReachesOne n) ↔ AllGap ReachesOne d := by
  constructor
  · intro all g w hg ow _
    have wp : 0<w := by obtain ⟨q,e⟩ := ow;omega
    have pos (i : ℕ) (hi : 2 ≤ i) : 0<3^i*w-1 := by
      have big := Nat.pow_le_pow_right (by decide : 0<3) hi
      have times := Nat.le_mul_of_pos_right (3^i) wp
      change 9≤3^i at big
      omega
    exact iff_of_true (all _ (pos _ hg)) (all _ (pos _ (by omega)))
  · intro test
    apply collatz_iff_forward_two.mpr
    intro g w two ow unit near low
    have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    have adj := odd_to_adjacent inv near odd (test _ _ two ow unit) (test _ _ (by omega) ow unit)
    have exp : 3^(g+1)*w=3*(3^g*w) := by rw [pow_succ];ring
    have next := free inv (g:=g+1) (w:=w) (by rw [exp];omega)
    exact next.mp (adj.mp low)

#print axioms original_ranks
#print axioms collatz_iff_forward_two
#print axioms collatz_iff_odd_gap

end CollatzConjecture.SameCofactorTowerGap
