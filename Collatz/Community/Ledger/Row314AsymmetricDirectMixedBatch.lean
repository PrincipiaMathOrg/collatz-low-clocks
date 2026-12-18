import Collatz.Community.Ledger.Row314AsymmetricDirectMixed
import Collatz.Community.Ledger.Row314AsymmetricMixedUnmarked

namespace CollatzConjecture.Row314AsymmetricDirectMixedBatch

open Row314AsymmetricDirectMixed (ratio2048high)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314BatchPointed (weight)
open Row314CommonRank (parent Guard Below)
open ThreeHeightSixGateCertificates (Form Gate value)
open Original54CrossedRank (Swapped)
open OriginalPaidRayResidual (Merged)
open ThreeLowPairRank (Q)
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

private def sourceForm : Form := ⟨3479986,3359232⟩
private def sourceGate : Gate := ⟨⟨27839890,26873856⟩,12,false⟩
private def cheapTicket : Row314FootOne.Ticket := ⟨⟨⟨9203122,3981312⟩,14,false⟩,0,1⟩
private abbrev carryArg (w : ℕ) := 1954898697450+8796093022208*w
abbrev buyer (w : ℕ) := ratio2048high.buyer.value (6+27*w)
abbrev q (w : ℕ) := 91207753628275533+410390516044136448*w
abbrev index (w : ℕ) := 2*q w

theorem physical (w : ℕ) : buyer w=82+576*q w := by
  simp only [buyer,q,ratio2048high,TriplingLowerAffineForm.value]
  omega

theorem source_shield (w : ℕ) : Shield (buyer w) := by
  have address : buyer w = value sourceGate.form (carryArg w) := by
    simp only [buyer,ratio2048high,TriplingLowerAffineForm.value,sourceGate,value,carryArg]; omega
  have cheap : CheapSix (value sourceForm (carryArg w)) := by
    refine Or.inl ⟨by simp only [sourceForm,value,carryArg]; omega,
      Row314IndependentOwnOne.replace729_227,Row314TwoFamilyIndependentOne.Used.breplace729_227,
      cheapTicket,List.Mem.head _,1649445775972+7421703487488*w,?_⟩
    simp only [sourceForm,value,carryArg,cheapTicket]; omega
  have mem : sourceGate∈Row314FootRank.b729_26 := List.Mem.tail _ (List.Mem.head _)
  have legacy : Row314RebookCompSix.LegacyH1 (buyer w) := by
    refine ⟨by rw [physical]; omega,_,Row314FootRank.CompanionBook.of729_26,
      by decide +kernel,sourceGate,mem,?_⟩
    rw [address]
    simp [value,Nat.add_mod]
  exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨_,cheap,sourceForm,Row314FootRank.b729_26,
    Row314CarrySix.Book.b729_26,sourceGate,mem,carryArg w,rfl,address⟩)

theorem batch_source (w : ℕ) : Swapped weight (buyer w) := by
  apply Row314AsymmetricDirectMixed.batch (.ratio2048highCase) (6+27*w)
  change ¬Row314BatchPointed.Discounted (buyer w)
  rw [physical]
  exact Row314AsymmetricMixedUnmarked.of_cofactor (by unfold q; omega)

theorem guard (w : ℕ) : Guard (index w) := by
  rintro (own | comp | ⟨g,z,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*index w at own
    simp only [index,q] at own
    omega
  · change (128 : ℕ) ∣ 56+216*index w at comp
    simp only [index,q] at comp
    omega
  · obtain ⟨k,hk⟩ : (4 : ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11)=256*k at hk
    rw [hk,Nat.mul_assoc] at eq
    change 3*(82+288*index w)=278+256*(k*z) at eq
    simp only [index,q] at eq
    omega

theorem pay (w : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below weight P (parent (index w))) :
    Q P (parent (index w)) := by
  rw [show parent (index w)=buyer w by rw [physical]; unfold parent index; omega] at below ⊢
  exact Original54CrossedRank.buy inv (batch_source w) below

theorem nonmerged_witness : Swapped weight (buyer 0) ∧ ¬Merged (buyer 0) := by
  refine ⟨batch_source 0,?_⟩
  apply not_merged_of_phases (s:=239)
  exact Or.inl (by decide +kernel)

#print axioms source_shield
#print axioms batch_source
#print axioms pay
#print axioms nonmerged_witness
end CollatzConjecture.Row314AsymmetricDirectMixedBatch
