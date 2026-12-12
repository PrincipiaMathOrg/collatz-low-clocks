import Collatz.Community.Ledger.OriginalCommonPaidMeetingWindow
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # Transporting a smaller original pair into a prescribed first meeting

A pair of ordinary trajectories that follows an all-odd start after a
fixed number of steps can replace that start in the parent certificate.
The size comparison gives strict decrease in the original paper rank.
-/
namespace CollatzConjecture.OriginalPaidGateTransport

open Function Filter
open OriginalExactClockRealization (WordAt)
open OriginalRelativeMeetingWindow (Exact)
open OriginalSinglePairReduction (upper Coupled FromOne)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open OneFamilyChainEndToEnd (V)
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
local notation "T" => shortcutStep
set_option Elab.async false

structure Reduction (F H r B C : ℕ) : Prop where
  positive : 0 < C
  smaller : C < B
  price : F*C ≤ B
  rank : V C < V B
  contact : ∃ i j, j+r+H ≤ i ∧ T^[i] B=T^[j] C ∧
    T^[i] (upper B)=T^[j] (upper C) ∧ T^[j] C=T^[j] (upper C)

theorem Reduction.coupled {F H r B C : ℕ} (g : Reduction F H r B C) : Coupled B C := by
  obtain ⟨i,j,_,x,y,_⟩:=g.contact
  exact Or.inl ⟨⟨i,j,x⟩,⟨i,j,y⟩⟩

/-- The price coefficient D and the binary depth q belong to the child
alone. Both may depend on the word used to describe it. -/
def Enters (P : ℕ→Prop) (q D M : ℕ) : Prop :=
  ∀ y : ℕ, M ≤ y → 2^q ∣ y+1 →
    ∃ C>0, C ≤ D*(y+1) ∧ P C ∧ T^[q] C=T^[q] y ∧ T^[q] (upper C)=T^[q] y

theorem lift {P : ℕ→Prop} {q D M : ℕ} (cz : CZRational23) (site : Enters P q D M)
    (F H : ℕ) : ∀ᶠ r in atTop, WordAt r →
    ∃ B C, S B ∧ Residual4 B ∧ Exact B r ∧ P C ∧ Reduction F H r B C := by
  let K:=max F (tariff+1)
  let depth:=q+M+1
  filter_upwards [OriginalCommonPaidMeetingWindow.eventually_paid cz ((2*D)*K) H depth] with r available
  intro word
  obtain ⟨B,sparse,res,clock,y,yp,i,j,price,div,wide,lead,left,right⟩:=available word
  have lim:=Nat.le_of_dvd (Nat.succ_pos y) div
  have small : q ≤ depth := by dsimp only [depth];omega
  have large : M ≤ y := by
    have growth : depth < 2^depth := Nat.lt_two_pow_self
    dsimp only [depth] at growth lim
    omega
  obtain ⟨C,cp,fee,pc,lc,uc⟩:=site y large ((pow_dvd_pow 2 small).trans div)
  have feeC : K*C ≤ B := calc
    _ ≤ K*(D*(y+1)) := Nat.mul_le_mul_left _ fee
    _ ≤ K*(D*(2*y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = ((2*D)*K)*y := by ring
    _ ≤ _ := price
  have fit : q ≤ j := small.trans wide
  have carry {z : ℕ} (eqn : T^[q] z=T^[q] y) : T^[j] z=T^[j] y := by
    obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le fit
    rw [h,Nat.add_comm q k,iterate_add_apply,iterate_add_apply,eqn]
  have charge : tariff*C < K*C := Nat.mul_lt_mul_of_pos_right
    ((Nat.lt_succ_self tariff).trans_le (le_max_right ..)) cp
  have cheap : C < B := (Nat.le_mul_of_pos_left C (by decide : 0 < tariff)).trans_lt (charge.trans_le feeC)
  refine ⟨B,C,sparse,res,clock,pc,cp,cheap,((Nat.mul_le_mul_right C (le_max_left ..)).trans feeC),
    (rank_bounds C).2.trans_lt (charge.trans_le (feeC.trans (rank_bounds B).1)),i,j,lead,?_,?_,?_⟩
  · exact left.trans (carry lc).symm
  · exact right.trans (carry uc).symm
  · exact (carry lc).trans (carry uc).symm

#print axioms lift
end CollatzConjecture.OriginalPaidGateTransport
