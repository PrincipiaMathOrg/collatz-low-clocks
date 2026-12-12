import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

import Collatz.Community.Ledger.KeptPairChart

namespace CollatzConjecture.KeptPairPrice
open KeptPairChart KeptPairLanguage KeptPairClock
open Function
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314FootRank (b243_24 b729_54 CompanionBook Foot)
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  obtain ⟨t,h,ft⟩:=KeptPairChart.floor z
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [Row314Floor127PromotionAudit.caller_chart];exact h
  have foot : Foot (Row314Floor127PromotionAudit.buyer t) := by
    rw [Row314Floor127PromotionAudit.buyer_chart];exact ft
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private def gateC : Gate := ⟨⟨560369458,509607936⟩,21,true⟩
private def ticket : Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩

private theorem gate_mem : gateC∈b243_24 := List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩

private theorem actual_six (z : ℕ) : Row314MiddleFootprints.SixDonor (caller z) := by
  obtain ⟨_,w,cShape,bShape⟩:=KeptPairChart.gate z
  let j := 22+32*w
  let b := 1231282+1119744*j
  have cheap : CheapSix b := by
    apply Or.inl
    refine ⟨by unfold b;omega,_,.breplace243_119,ticket,List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,
      18+27*w,bShape⟩
  refine ⟨b,Or.inl cheap,?_⟩
  exact ⟨⟨1231282,1119744⟩,b243_24,.b243_24,gateC,gate_mem,j,rfl,cShape⟩

theorem kept (z : ℕ) : Kept (caller z) := by
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl (KeptPairChart.gate z).1)),?_⟩
  intro h
  exact h.2.2.2.2 (.inl (actual_six z))

private theorem named_off {v : ℕ} (phase : v%4096=1551) :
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

theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨v,form,phase⟩ := phase_at z
  have atRow : caller z=82+288*(7+8*v) := by rw [form];omega
  have off := named_off phase
  refine ⟨7+8*v,atRow,Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Kept (82+288*(7+8*v))
  rw [←atRow]
  exact kept z

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  have strict : helper z<caller z := Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : a0<c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤cStep))
  have row : caller z%288=82 := by obtain ⟨v,form,_⟩ := phase_at z;rw [form];omega
  have price : 0<Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z) :=
    Row314MiddleRaise.positive _ _
  have atCaller : weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z :=
    ThreeRow314Price.at_open314 (live z) row
  rw [helper_weight,atCaller]
  exact strict.trans_le (Nat.le_mul_of_pos_left _ price)

theorem paid {z k e w f} (h : Word e w f) (hit : Hit (seed z) k (e::(w++[f]))) (L : ℕ) :
    ∃ j, caller z=82+288*j ∧ Row314MiddleFootprints.Explicit j ∧ Row314CommonRank.Paid (weight L) j := by
  obtain ⟨j,form,active⟩ := explicit z
  have row : caller z%288=82 := by rw [form];omega
  have price : 0<Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z) :=
    Row314MiddleRaise.positive _ _
  have atCaller : weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z :=
    ThreeRow314Price.at_open314 (live z) row
  refine ⟨j,form,active,compatible h hit form (weight L) (helper_weight z L) ?_⟩
  rw [atCaller]
  exact Nat.le_mul_of_pos_left _ price

theorem paid_words (k : ℕ) {e w f} (h : Word e w f) :
    ∃ r, r < 2^(k+bits (e::(w++[f]))) ∧ ∀ i L : ℕ, ∃ j,
      caller (r+2^(k+bits (e::(w++[f])))*i)=82+288*j ∧
      Row314MiddleFootprints.Explicit j ∧ Row314CommonRank.Paid (weight L) j := by
  obtain ⟨r,sm,hit⟩:=occurs k h
  exact ⟨r,sm,fun i L => paid h (hit i) L⟩

#print axioms helper_weight
#print axioms kept
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms paid_words
end CollatzConjecture.KeptPairPrice
