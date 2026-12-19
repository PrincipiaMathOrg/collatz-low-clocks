import Collatz.Community.Ledger.ThreeGradeLadder
import Collatz.Community.Ledger.Ray40IntervalOriginalCore
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Row314CarrySixShield
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Original54HeightOneRank

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace CollatzConjecture.Row314Phase82DirectShield
open Function
open ThreeGradeLadder (oddc step_even_add step_odd_add)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open Row314SmallerTransfers (Meets)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Closed (scale)
open private stock from Collatz.Community.Ledger.Ray40IntervalOriginalCore
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

private theorem affine_trace (k n t : ℕ) :
    shortcutStep^[k] (n+2^k*t) = shortcutStep^[k] n+3^(oddc k n)*t ∧
    oddc k (n+2^k*t)=oddc k n := by
  induction k generalizing n t with
  | zero => simp [oddc]
  | succ k ih =>
    have move : n+2^(k+1)*t=n+2*(2^k*t) := by rw [pow_succ]; ring
    have parity : (n+2^(k+1)*t)%2=n%2 := by rw [move]; omega
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*t := by
        rw [move,step_even_add _ _ even]
      obtain ⟨output,count⟩ := ih (shortcutStep n) t
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp [oddc,even]
      · simp only [oddc,parity,step,count]
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*(3*t) := by
        rw [move,step_odd_add _ _ odd]
        ring
      obtain ⟨output,count⟩ := ih (shortcutStep n) (3*t)
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp only [oddc,odd,ite_true,pow_add,pow_one]; ring
      · simp only [oddc,parity,step,count]

private abbrev Chart := ℕ × ℕ
private def eval (f : Chart) (t : ℕ) : ℕ := f.1+f.2*t
private def upper (f : Chart) : Chart := (9*f.1-1,9*f.2)
private def jump (k : ℕ) (f : Chart) : Chart :=
  (shortcutStep^[k] f.1,3^(oddc k f.1)*(f.2/2^k))

private theorem jump_sound (k : ℕ) (f : Chart) (divisible : 2^k ∣ f.2) (t : ℕ) :
    shortcutStep^[k] (eval f t)=eval (jump k f) t := by
  have slope : 2^k*(f.2/2^k)=f.2 := Nat.mul_div_cancel' divisible
  have shape : eval f t=f.1+2^k*(f.2/2^k*t) := by
    unfold eval
    rw [←Nat.mul_assoc,slope]
  rw [shape,(affine_trace k f.1 _).1]
  unfold eval jump
  ring

private theorem upper_eval {f : Chart} (positive : 0<f.1) (t : ℕ) :
    eval (upper f) t=9*eval f t-1 := by
  rcases f with ⟨a,s⟩
  have h : 1≤9*a := by change 0<a at positive; omega
  change (9*a-1)+(9*s)*t=9*(a+s*t)-1
  rw [Nat.mul_add,Nat.add_comm (9*a),Nat.add_sub_assoc h,Nat.add_comm _ (9*a-1)]
  ring

private theorem lt_eval {c b : Chart} (a : c.1<b.1) (s : c.2≤b.2) (t : ℕ) :
    eval c t<eval b t := Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right t s)

private abbrev r56Buyer : Chart := (29633437411166065002979827222081298,49902333528584478619319218382831616)
private abbrev r56Helper : Chart := (11627932306219510464821676178,19581290828384376075935809536)

theorem r56_contact (t : ℕ) :
    shortcutStep^[72] (eval r56Buyer t)=eval r56Helper t ∧
    shortcutStep^[84] (9*eval r56Buyer t-1)=shortcutStep^[12] (9*eval r56Helper t-1) ∧
    eval r56Helper t=5086988434+4831838208*(2406523522862856268+4052555153018976267*t) ∧
    eval r56Helper t<eval r56Buyer t := by
  have price := lt_eval (c:=r56Helper) (b:=r56Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 r56Buyer=r56Helper := by decide +kernel
  have two : jump 84 (upper r56Buyer)=jump 12 (upper r56Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [jump_sound 72 r56Buyer (by decide +kernel) t,one]
  · rw [← upper_eval (f:=r56Buyer) (by decide +kernel) t,← upper_eval (f:=r56Helper) (by decide +kernel) t,
      jump_sound 84 (upper r56Buyer) (by decide +kernel) t, jump_sound 12 (upper r56Helper) (by decide +kernel) t,two]
  · unfold eval r56Helper; ring

private abbrev r486Buyer : Chart := (34544511256244258420325294042898,97465495173016559803357848403968)
private abbrev r486Helper : Chart := (40664999426056134425004178,114734125947564703569936384)

theorem r486_contact (t : ℕ) :
    shortcutStep^[72] (eval r486Buyer t)=eval r486Helper t ∧
    shortcutStep^[84] (9*eval r486Buyer t-1)=shortcutStep^[12] (9*eval r486Helper t-1) ∧
    eval r486Helper t=301156498+254803968*(159593273783146635+450283905890997363*t) ∧
    eval r486Helper t<eval r486Buyer t := by
  have price := lt_eval (c:=r486Helper) (b:=r486Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 r486Buyer=r486Helper := by decide +kernel
  have two : jump 84 (upper r486Buyer)=jump 12 (upper r486Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [jump_sound 72 r486Buyer (by decide +kernel) t,one]
  · rw [← upper_eval (f:=r486Buyer) (by decide +kernel) t,← upper_eval (f:=r486Helper) (by decide +kernel) t,
      jump_sound 84 (upper r486Buyer) (by decide +kernel) t, jump_sound 12 (upper r486Helper) (by decide +kernel) t,two]
  · unfold eval r486Helper; ring

private abbrev l288Buyer : Chart := (1904875361387926490707620544103345938,3193749345829406631636429976501223424)
private abbrev l288Helper : Chart := (6727125612195181844544969377938,11278823517149400619739026292736)

theorem l288_contact (t : ℕ) :
    shortcutStep^[72] (9*eval l288Buyer t-1)=eval l288Helper t ∧
    shortcutStep^[95] (eval l288Buyer t)=shortcutStep^[23] (9*eval l288Helper t-1) ∧
    eval l288Helper t=357017716882+309237645312*(21753902586497721638+36472996377170786403*t) ∧
    eval l288Helper t<eval l288Buyer t := by
  have price := lt_eval (c:=l288Helper) (b:=l288Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 (upper l288Buyer)=l288Helper := by decide +kernel
  have two : jump 95 l288Buyer=jump 23 (upper l288Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [← upper_eval (f:=l288Buyer) (by decide +kernel) t,jump_sound 72 (upper l288Buyer) (by decide +kernel) t,one]
  · rw [← upper_eval (f:=l288Helper) (by decide +kernel) t,
      jump_sound 95 l288Buyer (by decide +kernel) t, jump_sound 23 (upper l288Helper) (by decide +kernel) t,two]
  · unfold eval l288Helper; ring

private abbrev l222Buyer : Chart := (2867938366948414743051611219558690578,3193749345829406631636429976501223424)
private abbrev l222Helper : Chart := (30384636234318277004603880507538,33836470551448201859217078878208)

theorem l222_contact (t : ℕ) :
    shortcutStep^[72] (9*eval l222Buyer t-1)=eval l222Helper t ∧
    shortcutStep^[95] (eval l222Buyer t)=shortcutStep^[23] (9*eval l222Helper t-1) ∧
    eval l222Helper t=357017716882+309237645312*(98256589050347415563+109418989131512359209*t) ∧
    eval l222Helper t<eval l222Buyer t := by
  have price := lt_eval (c:=l222Helper) (b:=l222Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 (upper l222Buyer)=l222Helper := by decide +kernel
  have two : jump 95 l222Buyer=jump 23 (upper l222Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [← upper_eval (f:=l222Buyer) (by decide +kernel) t,jump_sound 72 (upper l222Buyer) (by decide +kernel) t,one]
  · rw [← upper_eval (f:=l222Helper) (by decide +kernel) t,
      jump_sound 95 l222Buyer (by decide +kernel) t, jump_sound 23 (upper l222Helper) (by decide +kernel) t,two]
  · unfold eval l222Helper; ring

/-- A phase-82 Shield donor at the original price: `old c ≤ K * (2^30 * c)`,
using the literal Shield stock `stock c = 2^30 * c` and the mixed-price ceiling. -/
theorem original_shield_le {c : ℕ} (phase : c%576=82) (held : Shield c) :
    old c ≤ K*(2^30*c) := by
  have hstock : stock c=2^30*c := shield_stock phase held
  have bound : old c ≤ K*stock c := Row314BatchMixedPrice.ceiling Extra c
  rwa [hstock] at bound

/-- The exact old wallet of a retained (not discounted) phase-82 buyer. -/
theorem buyer_old_eq {B : ℕ} (phase : B%576=82) (shield : Shield B)
    (clear : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra B) :
    old B=K*(2^30*B) := by
  classical
  have live : ThreeRow224Price.Live B := by
    have addr : B=82+576*(B/576) := by omega
    rw [addr]; exact Original54HeightOneRank.live _
  have fee_eq : fee B=2^30 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade B=_
    rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade phase shield] <;> rfl
  have stock_eq : stock B=2^30*B :=
    (ThreeRow314Price.at_open314 (L:=scale) (price:=fee)
      (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high) live (by omega)).trans
      (congrArg (·*B) fee_eq)
  have retained : old B=K*stock B := Row314CostlyTerminalLift.at_retained clear
  rw [retained, stock_eq]

/-- A phase-82 Shield donor below a retained phase-82 buyer is strictly
cheaper at the old price. -/
theorem old_helper_lt {B c : ℕ} (phaseB : B%576=82) (shieldB : Shield B)
    (clearB : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra B)
    (phasec : c%576=82) (shieldc : Shield c) (small : c<B) : old c<old B := by
  apply (original_shield_le phasec shieldc).trans_lt
  rw [buyer_old_eq phaseB shieldB clearB]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by decide)) (Nat.succ_pos _)

/-- The r56 chart is `Paid` at the old price: its ray4 donor is a direct
Shield receipt and is strictly cheaper. -/
theorem r56_paid (t : ℕ) :
    Row314CommonRank.Paid old (102893879899882170149235511187782+173271991418696106317080619384832*t) := by
  have hcont := r56_contact t
  have hB : parent (102893879899882170149235511187782+173271991418696106317080619384832*t) = eval r56Buyer t := by
    show 82+288*(102893879899882170149235511187782+173271991418696106317080619384832*t) = eval r56Buyer t
    unfold eval r56Buyer
    ring
  have hphaseB : eval r56Buyer t % 576 = 82 := by simp only [eval, r56Buyer]; omega
  have hshieldB : Shield (eval r56Buyer t) := by
    have e : eval r56Buyer t = 27023769890578+21134460321792*(1402138354136758627785+2361183241434822606848*t) := by
      unfold eval r56Buyer; ring
    rw [e]; exact Row314CarrySixShield.direct (.ray40 _)
  have hclearB : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra (eval r56Buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide +kernel)
      (by simp only [eval, r56Buyer]; omega)
  have hphasec : eval r56Helper t % 576 = 82 := by simp only [eval, r56Helper]; omega
  have hshieldc : Shield (eval r56Helper t) := by
    rw [hcont.2.2.1]; exact Row314CarrySixShield.direct (.ray4 _)
  refine Or.inr (Or.inr (Or.inl ⟨eval r56Helper t, ?_, ?_, ?_, ?_, ?_⟩))
  · simp only [eval, r56Helper]; omega
  · simp only [eval, r56Helper]; omega
  · rw [hB]; exact old_helper_lt hphaseB hshieldB hclearB hphasec hshieldc hcont.2.2.2
  · rw [hB]; exact ⟨72,0,hcont.1⟩
  · rw [hB]; exact ⟨84,12,hcont.2.1⟩

/-- The r486 chart is `Paid` at the old price: its ray2 donor is a direct
Shield receipt and is strictly cheaper. -/
theorem r486_paid (t : ℕ) :
    Row314CommonRank.Paid old (119946219639737008403907270982+338421858239640832650548084736*t) := by
  have hcont := r486_contact t
  have hB : parent (119946219639737008403907270982+338421858239640832650548084736*t) = eval r486Buyer t := by
    show 82+288*(119946219639737008403907270982+338421858239640832650548084736*t) = eval r486Buyer t
    unfold eval r486Buyer
    ring
  have hphaseB : eval r486Buyer t % 576 = 82 := by simp only [eval, r486Buyer]; omega
  have hshieldB : Shield (eval r486Buyer t) := by
    have e : eval r486Buyer t = 27023769890578+21134460321792*(1634511159985712585+4611686018427387904*t) := by
      unfold eval r486Buyer; ring
    rw [e]; exact Row314CarrySixShield.direct (.ray40 _)
  have hclearB : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra (eval r486Buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide +kernel)
      (by simp only [eval, r486Buyer]; omega)
  have hphasec : eval r486Helper t % 576 = 82 := by simp only [eval, r486Helper]; omega
  have hshieldc : Shield (eval r486Helper t) := by
    rw [hcont.2.2.1]; exact Row314CarrySixShield.direct (.ray2 _)
  refine Or.inr (Or.inr (Or.inl ⟨eval r486Helper t, ?_, ?_, ?_, ?_, ?_⟩))
  · simp only [eval, r486Helper]; omega
  · simp only [eval, r486Helper]; omega
  · rw [hB]; exact old_helper_lt hphaseB hshieldB hclearB hphasec hshieldc hcont.2.2.2
  · rw [hB]; exact ⟨72,0,hcont.1⟩
  · rw [hB]; exact ⟨84,12,hcont.2.1⟩

/-- The l288 chart is `Crossed` at the old price: its ray15 donor is a direct
Shield receipt and is strictly cheaper, with both crossed arms meeting. -/
theorem l288_crossed (t : ℕ) :
    Row314PaidCrossed.Crossed old (6614150560374744759401460222581062+11089407450796550804293159640629248*t) := by
  have hcont := l288_contact t
  have hB : parent (6614150560374744759401460222581062+11089407450796550804293159640629248*t) = eval l288Buyer t := by
    show 82+288*(6614150560374744759401460222581062+11089407450796550804293159640629248*t) = eval l288Buyer t
    unfold eval l288Buyer
    ring
  have hphaseB : eval l288Buyer t % 576 = 82 := by simp only [eval, l288Buyer]; omega
  have hshieldB : Shield (eval l288Buyer t) := by
    have e : eval l288Buyer t = 27023769890578+21134460321792*(90131251632850366901705+151115727451828646838272*t) := by
      unfold eval l288Buyer; ring
    rw [e]; exact Row314CarrySixShield.direct (.ray40 _)
  have hclearB : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra (eval l288Buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide +kernel)
      (by simp only [eval, l288Buyer]; omega)
  have hphasec : eval l288Helper t % 576 = 82 := by simp only [eval, l288Helper]; omega
  have hshieldc : Shield (eval l288Helper t) := by
    rw [hcont.2.2.1]; exact Row314CarrySixShield.direct (.ray15 _)
  refine ⟨eval l288Helper t, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eval, l288Helper]; omega
  · simp only [eval, l288Helper]; omega
  · rw [hB]; exact old_helper_lt hphaseB hshieldB hclearB hphasec hshieldc hcont.2.2.2
  · rw [hB]; exact ⟨95,23,hcont.2.1⟩
  · rw [hB]; exact ⟨72,0,hcont.1⟩

/-- The l222 chart is `Crossed` at the old price: its ray15 donor is a direct
Shield receipt and is strictly cheaper, with both crossed arms meeting. -/
theorem l222_crossed (t : ℕ) :
    Row314PaidCrossed.Crossed old (9958119329681995635595872290134342+11089407450796550804293159640629248*t) := by
  have hcont := l222_contact t
  have hB : parent (9958119329681995635595872290134342+11089407450796550804293159640629248*t) = eval l222Buyer t := by
    show 82+288*(9958119329681995635595872290134342+11089407450796550804293159640629248*t) = eval l222Buyer t
    unfold eval l222Buyer
    ring
  have hphaseB : eval l222Buyer t % 576 = 82 := by simp only [eval, l222Buyer]; omega
  have hshieldB : Shield (eval l222Buyer t) := by
    have e : eval l222Buyer t = 27023769890578+21134460321792*(135699626263522257415625+151115727451828646838272*t) := by
      unfold eval l222Buyer; ring
    rw [e]; exact Row314CarrySixShield.direct (.ray40 _)
  have hclearB : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra (eval l222Buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide +kernel)
      (by simp only [eval, l222Buyer]; omega)
  have hphasec : eval l222Helper t % 576 = 82 := by simp only [eval, l222Helper]; omega
  have hshieldc : Shield (eval l222Helper t) := by
    rw [hcont.2.2.1]; exact Row314CarrySixShield.direct (.ray15 _)
  refine ⟨eval l222Helper t, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eval, l222Helper]; omega
  · simp only [eval, l222Helper]; omega
  · rw [hB]; exact old_helper_lt hphaseB hshieldB hclearB hphasec hshieldc hcont.2.2.2
  · rw [hB]; exact ⟨95,23,hcont.2.1⟩
  · rw [hB]; exact ⟨72,0,hcont.1⟩

/-- The r56 chart satisfies `PaidCrossed` at the old price. -/
theorem r56_paidCrossed (t : ℕ) :
    Row314PaidCrossed.PaidCrossed old (102893879899882170149235511187782+173271991418696106317080619384832*t) :=
  Or.inl (r56_paid t)

/-- The r486 chart satisfies `PaidCrossed` at the old price. -/
theorem r486_paidCrossed (t : ℕ) :
    Row314PaidCrossed.PaidCrossed old (119946219639737008403907270982+338421858239640832650548084736*t) :=
  Or.inl (r486_paid t)

/-- The l288 chart satisfies `PaidCrossed` at the old price. -/
theorem l288_paidCrossed (t : ℕ) :
    Row314PaidCrossed.PaidCrossed old (6614150560374744759401460222581062+11089407450796550804293159640629248*t) :=
  Or.inr (l288_crossed t)

/-- The l222 chart satisfies `PaidCrossed` at the old price. -/
theorem l222_paidCrossed (t : ℕ) :
    Row314PaidCrossed.PaidCrossed old (9958119329681995635595872290134342+11089407450796550804293159640629248*t) :=
  Or.inr (l222_crossed t)

/-- The r56 heights are not residual-buyer sources at the old price. -/
theorem r56_no_source (t : ℕ) :
    ¬Source (102893879899882170149235511187782+173271991418696106317080619384832*t) :=
  fun src => src.crossed (r56_paidCrossed t)

/-- The r486 heights are not residual-buyer sources at the old price. -/
theorem r486_no_source (t : ℕ) :
    ¬Source (119946219639737008403907270982+338421858239640832650548084736*t) :=
  fun src => src.crossed (r486_paidCrossed t)

/-- The l288 heights are not residual-buyer sources at the old price. -/
theorem l288_no_source (t : ℕ) :
    ¬Source (6614150560374744759401460222581062+11089407450796550804293159640629248*t) :=
  fun src => src.crossed (l288_paidCrossed t)

/-- The l222 heights are not residual-buyer sources at the old price. -/
theorem l222_no_source (t : ℕ) :
    ¬Source (9958119329681995635595872290134342+11089407450796550804293159640629248*t) :=
  fun src => src.crossed (l222_paidCrossed t)

#print axioms r56_paid
#print axioms r486_paid
#print axioms l288_crossed
#print axioms l222_crossed
#print axioms r56_paidCrossed
#print axioms r486_paidCrossed
#print axioms l288_paidCrossed
#print axioms l222_paidCrossed
#print axioms r56_no_source
#print axioms r486_no_source
#print axioms l288_no_source
#print axioms l222_no_source

end CollatzConjecture.Row314Phase82DirectShield
