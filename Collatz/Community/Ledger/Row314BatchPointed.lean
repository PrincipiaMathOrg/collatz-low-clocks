import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314CentreZeroConcrete
import Collatz.Community.Ledger.Row314DirectChainPayments

namespace CollatzConjecture.Row314BatchPointed

open Row314CommonRank (parent Below)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TwoFamilyIndependentPointed (fee Keep)
open ThreeHeightSixGateCertificates (value)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private purchases from Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def BatchCovered (h : ℕ) : Prop :=
  ∃ C ∈ Row314DirectChainPriceTable.batch, ∃ z : ℕ, parent h = value C.caller z

def Extra (h : ℕ) : Prop := Checked h ∨ Row314CentreZeroConcrete.Covered h ∨ BatchCovered h

abbrev Residual := Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Extra
noncomputable abbrev Discounted :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
abbrev Callback := Row314CostlyTerminalLift.Callback Residual Discounted
abbrev Remaining := Row314CostedPointed.Remaining Row314FootRank.high fee Shield Keep Extra
noncomputable abbrev weight := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep Extra

private noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale

private theorem empty_promotion : Row314MiddleRaise.weight (fun _ => False) scale = stock := by
  funext b
  exact Row314MiddleRaise.weight_eq (fun hit => hit.2.2.2.2) scale

/-- The added comparisons use the original stock weight. -/
theorem batch_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hit : BatchCovered h) (below : Below stock P (parent h)) : Q P (parent h) := by
  obtain ⟨C,member,z,eq⟩ := hit
  have premise : Below (Row314MiddleRaise.weight (fun _ => False) scale) P (value C.caller z) := by
    rw [empty_promotion,←eq]
    exact below
  rw [eq]
  exact Row314DirectChainPayments.pay member (fun _ => False) scale z inv premise

private theorem extended_purchases {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases stock Shield Keep Extra P := by
  have prior : Row314TariffBottom.Purchases stock Shield Keep Checked P := purchases inv
  refine ⟨prior.six,prior.one,prior.five,prior.legacy,?_⟩
  intro h hit live below
  rcases hit with checked | centre | batch
  · exact prior.extra h checked live below
  · exact Row314CentreZeroConcrete.pay_of_compatible
      (Row314CentreZeroConcrete.stock_compatible scale) inv centre below
  · exact batch_pay inv batch below

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Remaining P :=
  Row314CostedPointed.criterion inv tariff positive (extended_purchases inv)

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314CostedPointed.collatz_iff tariff positive (extended_purchases invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314CostedPointed.open_steps_iff tariff positive (extended_purchases invariant)

theorem only_height_one {h : ℕ} (hit : Callback h) : Row314OwnTwoLift.OwnOne (parent h) :=
  Row314CostedPointed.only_height_one hit

theorem centre_not_residual {h : ℕ} (hit : Row314CentreZeroConcrete.Covered h) : ¬ Residual h :=
  fun residual => residual.2.2.2.2 (Or.inr (Or.inl hit))

theorem batch_not_residual {h : ℕ} (hit : BatchCovered h) : ¬ Residual h :=
  fun residual => residual.2.2.2.2 (Or.inr (Or.inr hit))

/-- Only the explicit stock exclusions are enlarged. The stock `Paid` test is identical. -/
theorem residual_subset {h : ℕ} (hit : Residual h) :
    Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Checked h := by
  obtain ⟨tight,special,six,unpaid,unchecked⟩ := hit
  exact ⟨tight,special,six,unpaid,fun checked => unchecked (Or.inl checked)⟩

theorem residual_iff {h : ℕ} : Residual h ↔
    Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Checked h ∧
      ¬ Row314CentreZeroConcrete.Covered h ∧ ¬ BatchCovered h := by
  constructor
  · intro hit
    exact ⟨residual_subset hit,fun centre => centre_not_residual centre hit,
      fun batch => batch_not_residual batch hit⟩
  · rintro ⟨⟨tight,special,six,unpaid,unchecked⟩,noCentre,noBatch⟩
    exact ⟨tight,special,six,unpaid,fun cut => cut.elim unchecked (fun new => new.elim noCentre noBatch)⟩

/-- The same selected terminal and unaffordability test are used with a smaller source set. -/
theorem discounted_subset {c : ℕ} (hit : Discounted c) :
    Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Checked c := by
  obtain ⟨own,h,guard,residual,row,terminal,bound⟩ := hit
  exact ⟨own,h,guard,residual_subset residual,row,terminal,bound⟩

/-- This is a comparison of callback sets before the new-weight `Paid` filter. -/
theorem callback_subset {h : ℕ} (hit : Callback h) : Row314CostlyTerminalLift.Callback
    (Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Checked)
    (Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Checked) h := by
  rcases hit with ⟨residual,one⟩ | discounted
  · exact Or.inl ⟨residual_subset residual,one⟩
  · exact Or.inr (discounted_subset discounted)

#print axioms collatz_iff
#print axioms open_steps_iff
#print axioms callback_subset

end CollatzConjecture.Row314BatchPointed
