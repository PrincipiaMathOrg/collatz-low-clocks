import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314NegativeFour
open Row314PositiveFloor (cheap Ticket Pool)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (rank)
open Row314Ray40Price (buyer)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop Chain)
open Ray40IntervalGeometry (terminal)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 46000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {t b : ℕ}

def pathN : Chain :=
  ⟨⟨247744033201614610,5540271966595842048⟩,34,[
    ⟨⟨364901413024719971497522,8160249282398746929266688⟩,true,64,58⟩,
    ⟨⟨66503282523755214805438258,1487205431717171627858853888⟩,true,56,76⟩,
    ⟨⟨205257044826405046282546,4590140221349295147712512⟩,true,74,25⟩,
    ⟨⟨11083880420625872499263794,247867571952861937976475648⟩,false,26,23⟩,
    ⟨⟨5541940210312936249631794,123933785976430968988237824⟩,false,22,25⟩,
    ⟨⟨31563081354047894734231090,705841640443892003065823232⟩,true,18,23⟩,
    ⟨⟨410514089652810092565298,9180280442698590295425024⟩,true,31,74⟩,
    ⟨⟨486535217366292168323890,10880332376531662572355584⟩,false,79,44⟩,
    ⟨⟨243267608683146084161842,5440166188265831286177792⟩,false,43,69⟩,
    ⟨⟨1425396144627804932146,31875973759370105192448⟩,true,60,66⟩,
    ⟨⟨16312364326032274,364791569817010176⟩,true,48,49⟩],45⟩

theorem testN : pathN.Valid := by decide +kernel

theorem ticketN_0 (n : ℕ) : Ticket (364901413024719971497522+8160249282398746929266688*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_23218,.b41472_23218Path,
    Row314JointInterior.b41472_23218[9]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (364901413024719971497522+8160249282398746929266688*n)%77309411328=120591431218%77309411328
  omega

theorem ticketN_1 (n : ℕ) : Ticket (66503282523755214805438258+1487205431717171627858853888*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_23218,.b41472_23218Path,
    Row314JointInterior.b41472_23218[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (66503282523755214805438258+1487205431717171627858853888*n)%14089640214528=21977788354354%14089640214528
  omega

theorem ticketN_2 (n : ℕ) : Ticket (205257044826405046282546+4590140221349295147712512*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (205257044826405046282546+4590140221349295147712512*n)%19327352832=19576613170%19327352832
  omega

theorem ticketN_3 (n : ℕ) : Ticket (11083880420625872499263794+247867571952861937976475648*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (11083880420625872499263794+247867571952861937976475648*n)%1043677052928=1057137117490%1043677052928
  omega

theorem ticketN_4 (n : ℕ) : Ticket (5541940210312936249631794+123933785976430968988237824*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (5541940210312936249631794+123933785976430968988237824*n)%521838526464=528568558642%521838526464
  omega

theorem ticketN_5 (n : ℕ) : Ticket (31563081354047894734231090+705841640443892003065823232*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (31563081354047894734231090+705841640443892003065823232*n)%2972033482752=3010363119154%2972033482752
  omega

theorem ticketN_6 (n : ℕ) : Ticket (410514089652810092565298+9180280442698590295425024*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
    Row314JointInterior.b13824_178[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (410514089652810092565298+9180280442698590295425024*n)%38654705664=39153226546%38654705664
  omega

theorem ticketN_7 (n : ℕ) : Ticket (486535217366292168323890+10880332376531662572355584*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[21]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (486535217366292168323890+10880332376531662572355584*n)%19327352832=43697451826%19327352832
  omega

theorem ticketN_8 (n : ℕ) : Ticket (243267608683146084161842+5440166188265831286177792*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
    Row314JointInterior.b4608_1202[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (243267608683146084161842+5440166188265831286177792*n)%9663676416=21848725810%9663676416
  omega

theorem ticketN_9 (n : ℕ) : Ticket (1425396144627804932146+31875973759370105192448*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,
    Row314JointInterior.b41472_22194[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (1425396144627804932146+31875973759370105192448*n)%301989888=463603762%301989888
  omega

theorem atN (inv : Inv P) (n : ℕ) (low : Below old P (buyer (11721+262144*n))) :
    Q P (buyer (11721+262144*n)) := by
  have price : L*buyer (11721+262144*n) ≤ old (buyer (11721+262144*n)) := (original_buyer _).ge
  have pay : Q P (value pathN.caller n) := by
    apply Chain.sound inv testN n
    intro h mem
    simp only [pathN,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=(364901413024719971497522+8160249282398746929266688*n)) low (ticketN_0 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(66503282523755214805438258+1487205431717171627858853888*n)) low (ticketN_1 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(205257044826405046282546+4590140221349295147712512*n)) low (ticketN_2 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(11083880420625872499263794+247867571952861937976475648*n)) low (ticketN_3 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(5541940210312936249631794+123933785976430968988237824*n)) low (ticketN_4 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(31563081354047894734231090+705841640443892003065823232*n)) low (ticketN_5 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(410514089652810092565298+9180280442698590295425024*n)) low (ticketN_6 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(486535217366292168323890+10880332376531662572355584*n)) low (ticketN_7 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(243267608683146084161842+5440166188265831286177792*n)) low (ticketN_8 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(1425396144627804932146+31875973759370105192448*n)) low (ticketN_9 n) (by norm_num [buyer] <;> omega) price
    · change Q P (16312364326032274+364791569817010176*n)
      have e : (16312364326032274+364791569817010176*n)=1779342873490+1391569403904*(11721+262144*n) := by omega
      apply low _ (by omega) (by omega)
      rw [e,original_buyer]
      exact (Row314CriticalOriginal.cap_shield (by omega) (Row314CarrySixShield.direct (.ray24 (11721+262144*n)))).trans_lt
        (Nat.mul_lt_mul_of_pos_left (by unfold buyer;omega) Row314CriticalOriginal.lp)
  rw [show value pathN.caller n=buyer (11721+262144*n) by simp only [pathN,value,buyer];omega] at pay
  exact pay

theorem classN (inv : Inv P) (r : t%262144=11721) :
    Below old P (buyer t) → Q P (buyer t) := by
  have a := atN inv (t/262144)
  rw [show 11721+262144*(t/262144)=t by omega] at a
  exact a

theorem addr {v : ℕ} (h : 2^15 ∣ 27*terminal v+2049) : (1+8*v)%262144=11721 := by
  obtain ⟨z,eq⟩ := h
  have a : v+32768*(589414790413*v+167884422980)=1465+32768*(22795*z) := by
    unfold terminal at eq
    norm_num at eq
    omega
  have b := congrArg (fun j : ℕ => j%32768) a
  simp only [Nat.add_mul_mod_self_left] at b
  have m : v%32768=1465 := b
  rw [show 1+8*v=11721+262144*(v/32768) by omega,Nat.add_mul_mod_self_left] <;> decide

theorem pay_old {v : ℕ} (inv : Inv P) (h : 2^15 ∣ 27*terminal v+2049) :
    Below old P (Ray40IntervalGeometry.buyer v) → Q P (Ray40IntervalGeometry.buyer v) := by
  have e : Ray40IntervalGeometry.buyer v=buyer (1+8*v) := by
    unfold Ray40IntervalGeometry.buyer buyer
    omega
  rw [e]
  exact classN inv (addr h)

theorem pay {v : ℕ} (inv : Inv P) (h : 2^15 ∣ 27*terminal v+2049) :
    Below rank P (Ray40IntervalGeometry.buyer v) → Q P (Ray40IntervalGeometry.buyer v) :=
  (Row314CriticalHead.step inv _).mp (pay_old inv h)

#print axioms testN
#print axioms classN
#print axioms addr
#print axioms pay_old
#print axioms pay
end CollatzConjecture.Row314NegativeFour
