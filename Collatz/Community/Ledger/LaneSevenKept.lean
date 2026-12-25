import Collatz.Community.Ledger.LaneSevenPhase
import Collatz.Community.Ledger.RationalCompanionFivePayment

namespace CollatzConjecture.LaneSevenKept
open LaneSevenDirect LaneSevenPhase
open Row314FootRank (b81_52 Foot)
open ThreeHeightSixGateCertificates (Gate)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 25000
set_option maxHeartbeats 7000000

theorem price {t : ℕ} (tag : Tag t) (L : ℕ) : weight L (helper t)=helper t := by
  have foot : Foot (Row314Floor127PromotionAudit.buyer t) := by
    rw [Row314Floor127PromotionAudit.buyer_chart]
    exact tag.2
  have e:=Row314Floor127PromotionAudit.old_weight foot L
  rw [Row314Floor127PromotionAudit.caller_chart] at e
  exact e

private def gateC : Gate := ⟨⟨15519538,9437184⟩,20,false⟩
private theorem gate_mem : gateC∈b81_52 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩

theorem kept {t : ℕ} (tag : Tag t) : Kept (buyer t) := by
  obtain ⟨foot,j,form,residue⟩:=carrier tag
  have six : Row314MiddleFootprints.SixDonor (buyer t) := by
    let b := 613810+373248*j
    exact ⟨b,Or.inr (RationalCompanionFivePayment.noSelected residue),
      ⟨613810,373248⟩,b81_52,.b81_52,gateC,gate_mem,j,rfl,form⟩
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl foot)),?_⟩
  intro h
  exact h.2.2.2.2 (.inl six)

private theorem named_off {v : ℕ} (phase : v%4096=2639) :
    (7+8*v)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (7+8*v) ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked (7+8*v) := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega
  intro hit
  rcases hit with cheap|splice|inside|⟨w,h,o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w=v := by omega
  subst w
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

theorem explicit {t : ℕ} (tag : Tag t) :
    ∃ h, buyer t=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨v,form,phase⟩ := phase_at tag
  have atRow : buyer t=82+288*(7+8*v) := by rw [form];omega
  have off := named_off phase
  refine ⟨7+8*v,atRow,Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Kept (82+288*(7+8*v))
  rw [←atRow]
  exact kept tag


theorem affordable {t : ℕ} (tag : Tag t) (L : ℕ) :
    weight L (helper t)<weight L (buyer t) := by
  have strict : helper t<buyer t := by unfold buyer caller;omega
  have row : buyer t%288=82 := by obtain ⟨v,form,_⟩ := phase_at tag;rw [form];omega
  have pos : 0<Row314MiddleRaise.price Row314MiddleFootprints.Allowed (buyer t) :=
    Row314MiddleRaise.positive _ _
  have eq : weight L (buyer t)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (buyer t)*buyer t :=
    ThreeRow314Price.at_open314 (live tag) row
  rw [price tag,eq]
  exact strict.trans_le (Nat.le_mul_of_pos_left _ pos)

def PaidAt (L t : ℕ) := ∃ h, buyer t=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
  Row314CommonRank.Paid (weight L) h

theorem paid {t : ℕ} (tag : Tag t) (L : ℕ) : PaidAt L t := by
  obtain ⟨h,form,active⟩ := explicit tag
  refine ⟨h,form,active,compatible tag form (weight L) (price tag L) ?_⟩
  have pos := Row314MiddleRaise.positive Row314MiddleFootprints.Allowed (buyer t)
  have eq : weight L (buyer t)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (buyer t)*buyer t :=
    ThreeRow314Price.at_open314 (live tag) (by rw [form];omega)
  rw [eq];exact Nat.le_mul_of_pos_left _ pos

theorem all_lines {c : Chart} (mem : c∈rows) (z L : ℕ) : PaidAt L (c.r+c.m*z) :=
  paid (physical (valid mem) z).1 L

theorem all_powers {c : Chart} (mem : c∈rows) (n L : ℕ) :
    ∃ t, PaidAt L t ∧ 3^13*helper t+25901058463690=2^42*power c n ∧
      shortcutStep^[44] (buyer t)=hub (power c n) ∧
      shortcutStep^[59] (9*buyer t-1)=shortcutStep^[15] (9*hub (power c n)-1) := by
  obtain ⟨t,tag,eq,bits⟩:=pure_power (valid mem) n
  exact ⟨t,paid tag L,eq,contacts eq bits⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {t L : ℕ} (tag : Tag t) (below : TriplingAgreementBelowWith (weight L) P (buyer t)) :
    Q P (buyer t) := by
  obtain ⟨h,form,_,receipt⟩ := paid tag L
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

#print axioms kept
#print axioms explicit
#print axioms affordable
#print axioms all_lines
#print axioms all_powers
#print axioms pay
end CollatzConjecture.LaneSevenKept
