import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314Ray29Starts
open Row314PositiveFloor (cheap Ticket Pool)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (rank)
open Row314Ray29Transfer (B)
open Row314UnitContacts (price29)
open Row314CommonRank (parent)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop Chain)
open Ray40IntervalGeometry (terminal)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {t b : ℕ}

def pathA : Chain :=
  ⟨⟨67416758828434,1521681143169024⟩,32,[
    ⟨⟨9532601625373325747506,215162822875748210049024⟩,false,67,30⟩,
    ⟨⟨397191734390555239474,8965117619822842085376⟩,true,27,39⟩,
    ⟨⟨12412241699704851250,280159925619463815168⟩,true,34,60⟩,
    ⟨⟨176529659729360930866,3984496719921263149056⟩,false,67,31⟩,
    ⟨⟨1745471489023222066,39397489540237099008⟩,false,18,18⟩,
    ⟨⟨5516551866542528818,124515522497539473408⟩,true,26,50⟩,
    ⟨⟨11033103733085057842,249031044995078946816⟩,true,51,63⟩],33⟩

theorem testA : pathA.Valid := by decide +kernel

theorem ticketA_0 (n : ℕ) : Ticket (9532601625373325747506+215162822875748210049024*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,
    Row314JointInterior.b41472_28338[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (9532601625373325747506+215162822875748210049024*n)%927712935936=2489342584114%927712935936
  omega

theorem ticketA_1 (n : ℕ) : Ticket (397191734390555239474+8965117619822842085376*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,
    Row314JointInterior.b41472_28338[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (397191734390555239474+8965117619822842085376*n)%38654705664=103722607666%38654705664
  omega

theorem ticketA_2 (n : ℕ) : Ticket (12412241699704851250+280159925619463815168*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,
    Row314JointInterior.b41472_28338[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (12412241699704851250+280159925619463815168*n)%1207959552=3241331506%1207959552
  omega

theorem ticketA_3 (n : ℕ) : Ticket (176529659729360930866+3984496719921263149056*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (176529659729360930866+3984496719921263149056*n)%309237645312=699159234610%309237645312
  omega

theorem ticketA_4 (n : ℕ) : Ticket (1745471489023222066+39397489540237099008*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (1745471489023222066+39397489540237099008*n)%3057647616=6913073458%3057647616
  omega

theorem ticketA_5 (n : ℕ) : Ticket (5516551866542528818+124515522497539473408*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (5516551866542528818+124515522497539473408*n)%9663676416=21848725810%9663676416
  omega

theorem ticketA_6 (n : ℕ) : Ticket (11033103733085057842+249031044995078946816*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[21]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (11033103733085057842+249031044995078946816*n)%19327352832=43697451826%19327352832
  omega

theorem atA (inv : Inv P) (n : ℕ) (low : Below old P (B (21+512*n))) :
    Q P (B (21+512*n)) := by
  have price : L*B (21+512*n) ≤ old (B (21+512*n)) := (price29 _).ge
  have pay : Q P (value pathA.caller n) := by
    apply Chain.sound inv testA n
    intro h mem
    simp only [pathA,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=(9532601625373325747506+215162822875748210049024*n)) low (ticketA_0 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(397191734390555239474+8965117619822842085376*n)) low (ticketA_1 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(12412241699704851250+280159925619463815168*n)) low (ticketA_2 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(176529659729360930866+3984496719921263149056*n)) low (ticketA_3 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(1745471489023222066+39397489540237099008*n)) low (ticketA_4 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(5516551866542528818+124515522497539473408*n)) low (ticketA_5 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(11033103733085057842+249031044995078946816*n)) low (ticketA_6 n) (by norm_num [B] <;> omega) price
  rw [show value pathA.caller n=B (21+512*n) by simp only [pathA,value,B];omega] at pay
  exact pay

theorem classA (inv : Inv P) (r : t%512=21) :
    Below old P (B t) → Q P (B t) := by
  have a := atA inv (t/512)
  rw [show 21+512*(t/512)=t by omega] at a
  exact a

def pathB : Chain :=
  ⟨⟨4549243250818450,6086724572676096⟩,33,[
    ⟨⟨11912117655122456299570,15937986879685052596224⟩,false,67,67⟩,
    ⟨⟨744507353445153518386,996124179980315787264⟩,true,63,65⟩],35⟩

theorem testB : pathB.Valid := by decide +kernel

theorem ticketB_0 (n : ℕ) : Ticket (11912117655122456299570+15937986879685052596224*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (11912117655122456299570+15937986879685052596224*n)%309237645312=699159234610%309237645312
  omega

theorem ticketB_1 (n : ℕ) : Ticket (744507353445153518386+996124179980315787264*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[21]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (744507353445153518386+996124179980315787264*n)%19327352832=43697451826%19327352832
  omega

theorem atB (inv : Inv P) (n : ℕ) (low : Below old P (B (1529+2048*n))) :
    Q P (B (1529+2048*n)) := by
  have price : L*B (1529+2048*n) ≤ old (B (1529+2048*n)) := (price29 _).ge
  have pay : Q P (value pathB.caller n) := by
    apply Chain.sound inv testB n
    intro h mem
    simp only [pathB,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact cheap (c:=(11912117655122456299570+15937986879685052596224*n)) low (ticketB_0 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(744507353445153518386+996124179980315787264*n)) low (ticketB_1 n) (by norm_num [B] <;> omega) price
  rw [show value pathB.caller n=B (1529+2048*n) by simp only [pathB,value,B];omega] at pay
  exact pay

theorem classB (inv : Inv P) (r : t%2048=1529) :
    Below old P (B t) → Q P (B t) := by
  have a := atB inv (t/2048)
  rw [show 1529+2048*(t/2048)=t by omega] at a
  exact a

def pathC : Chain :=
  ⟨⟨1113572544757138,6086724572676096⟩,35,[
    ⟨⟨1943914103116810831666,10625324586456701730816⟩,false,70,57⟩,
    ⟨⟨6560710098019236557362,35860470479291368341504⟩,false,54,64⟩,
    ⟨⟨11071198290407511405106,60514543933804184076288⟩,true,60,53⟩,
    ⟨⟨182241947167201833778,996124179980315787264⟩,true,55,64⟩],34⟩

theorem testC : pathC.Valid := by decide +kernel

theorem ticketC_0 (n : ℕ) : Ticket (1943914103116810831666+10625324586456701730816*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_30052,.b41472_30052Path,
    Row314JointInterior.b41472_30052[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (1943914103116810831666+10625324586456701730816*n)%38654705664=66665465650%38654705664
  omega

theorem ticketC_1 (n : ℕ) : Ticket (6560710098019236557362+35860470479291368341504*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_2738,.b4608_2738Path,
    Row314JointInterior.b4608_2738[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (6560710098019236557362+35860470479291368341504*n)%8153726976=21152772658%8153726976
  omega

theorem ticketC_2 (n : ℕ) : Ticket (11071198290407511405106+60514543933804184076288*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[18]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (11071198290407511405106+60514543933804184076288*n)%1174136684544=2654620201522%1174136684544
  omega

theorem ticketC_3 (n : ℕ) : Ticket (182241947167201833778+996124179980315787264*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[21]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (182241947167201833778+996124179980315787264*n)%19327352832=43697451826%19327352832
  omega

theorem atC (inv : Inv P) (n : ℕ) (low : Below old P (B (373+2048*n))) :
    Q P (B (373+2048*n)) := by
  have price : L*B (373+2048*n) ≤ old (B (373+2048*n)) := (price29 _).ge
  have pay : Q P (value pathC.caller n) := by
    apply Chain.sound inv testC n
    intro h mem
    simp only [pathC,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact cheap (c:=(1943914103116810831666+10625324586456701730816*n)) low (ticketC_0 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(6560710098019236557362+35860470479291368341504*n)) low (ticketC_1 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(11071198290407511405106+60514543933804184076288*n)) low (ticketC_2 n) (by norm_num [B] <;> omega) price
    · exact cheap (c:=(182241947167201833778+996124179980315787264*n)) low (ticketC_3 n) (by norm_num [B] <;> omega) price
  rw [show value pathC.caller n=B (373+2048*n) by simp only [pathC,value,B];omega] at pay
  exact pay

theorem classC (inv : Inv P) (r : t%2048=373) :
    Below old P (B t) → Q P (B t) := by
  have a := atC inv (t/2048)
  rw [show 373+2048*(t/2048)=t by omega] at a
  exact a

def Covered (t : ℕ) : Prop := t%512=21 ∨ t%2048=1529 ∨ t%2048=373

theorem pay_old (inv : Inv P) (hit : Covered t) : Below old P (B t) → Q P (B t) := by
  rcases hit with r|r|r
  · exact classA inv r
  · exact classB inv r
  · exact classC inv r

theorem pay (inv : Inv P) (hit : Covered t) : Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (pay_old inv hit)

theorem sparse (hit : Covered t) : Row314CommonSparse.Paid (B t) :=
  fun _ inv => Row314CommonSparse.replay (b:=B t) (by unfold B;omega) inv (pay inv hit)

theorem outside (a : Row314CriticalTransfer.Active old (B t)) : ¬Covered t := by
  obtain ⟨_,P,inv,low,bad⟩ := a
  exact fun hit => bad (pay_old inv hit low)

def Remaining (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Covered t) → Below rank P (parent h) → Q P (parent h)

theorem reduction (inv : Inv P) :
    Row314FilteredPairs.Original P ↔ Remaining P := by
  refine ⟨fun prior h g _ => prior h g,?_⟩
  intro rest h g
  by_cases ex : ∃ t, parent h=B t ∧ Covered t
  · obtain ⟨v,e,a⟩ := ex
    rw [e]
    exact pay inv a
  exact rest h g (fun t e a => ex ⟨t,e,a⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314FilteredPairs.open_steps_iff.trans (reduction reachesOne_shortcut_invariant)

#print axioms classA
#print axioms classB
#print axioms classC
#print axioms pay_old
#print axioms pay
#print axioms sparse
#print axioms outside
#print axioms reduction
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray29Starts
