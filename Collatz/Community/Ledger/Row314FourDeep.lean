import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314FourDeep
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

def pathA : Chain :=
  ⟨⟨40119095000330002,43283374739030016⟩,27,[
    ⟨⟨115412675333511651634,124515522497539473408⟩,false,48,26⟩,
    ⟨⟨37393706808057775122226,40343029289202789384192⟩,false,28,45⟩,
    ⟨⟨657311252485390578226,709154811724267782144⟩,false,36,55⟩,
    ⟨⟨157576772722021413046066,170005193383307227693056⟩,false,74,31⟩,
    ⟨⟨299149654464462526329394,322744234313622315073536⟩,false,24,17⟩,
    ⟨⟨4254572863494578152239922,4590140221349295147712512⟩,false,24,72⟩,
    ⟨⟨199433102976308350886194,215162822875748210049024⟩,false,66,62⟩],35⟩

theorem testA : pathA.Valid := by decide +kernel

theorem ticketA_0 (n : ℕ) : Ticket (115412675333511651634+124515522497539473408*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
    Row314JointInterior.b124416_106674[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (115412675333511651634+124515522497539473408*n)%38654705664=110451958066%38654705664
  omega

theorem ticketA_1 (n : ℕ) : Ticket (37393706808057775122226+40343029289202789384192*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
    Row314JointInterior.b124416_106674[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (37393706808057775122226+40343029289202789384192*n)%12524124635136=35786434406194%12524124635136
  omega

theorem ticketA_2 (n : ℕ) : Ticket (657311252485390578226+709154811724267782144*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
    Row314JointInterior.b124416_106674[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (657311252485390578226+709154811724267782144*n)%220150628352=629058417202%220150628352
  omega

theorem ticketA_3 (n : ℕ) : Ticket (157576772722021413046066+170005193383307227693056*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
    Row314JointInterior.b41472_40420[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (157576772722021413046066+170005193383307227693056*n)%38654705664=76329142066%38654705664
  omega

theorem ticketA_4 (n : ℕ) : Ticket (299149654464462526329394+322744234313622315073536*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
    Row314JointInterior.b41472_40420[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (299149654464462526329394+322744234313622315073536*n)%73383542784=144906105394%73383542784
  omega

theorem ticketA_5 (n : ℕ) : Ticket (4254572863494578152239922+4590140221349295147712512*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
    Row314JointInterior.b41472_40420[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (4254572863494578152239922+4590140221349295147712512*n)%1043677052928=2060886831922%1043677052928
  omega

theorem ticketA_6 (n : ℕ) : Ticket (199433102976308350886194+215162822875748210049024*n) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
    Row314JointInterior.b41472_40420[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (199433102976308350886194+215162822875748210049024*n)%48922361856=96604070194%48922361856
  omega

theorem atA (inv : Inv P) (n : ℕ) (low : Below old P (buyer (1897+2048*n))) :
    Q P (buyer (1897+2048*n)) := by
  have price : L*buyer (1897+2048*n) ≤ old (buyer (1897+2048*n)) := (original_buyer _).ge
  have pay : Q P (value pathA.caller n) := by
    apply Chain.sound inv testA n
    intro h mem
    simp only [pathA,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=(115412675333511651634+124515522497539473408*n)) low (ticketA_0 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(37393706808057775122226+40343029289202789384192*n)) low (ticketA_1 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(657311252485390578226+709154811724267782144*n)) low (ticketA_2 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(157576772722021413046066+170005193383307227693056*n)) low (ticketA_3 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(299149654464462526329394+322744234313622315073536*n)) low (ticketA_4 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(4254572863494578152239922+4590140221349295147712512*n)) low (ticketA_5 n) (by norm_num [buyer] <;> omega) price
    · exact cheap (c:=(199433102976308350886194+215162822875748210049024*n)) low (ticketA_6 n) (by norm_num [buyer] <;> omega) price
  rw [show value pathA.caller n=buyer (1897+2048*n) by simp only [pathA,value,buyer];omega] at pay
  exact pay

theorem classA (inv : Inv P) (r : t%2048=1897) :
    Below old P (buyer t) → Q P (buyer t) := by
  have a := atA inv (t/2048)
  rw [show 1897+2048*(t/2048)=t by omega] at a
  exact a

theorem addr {v : ℕ} (h : terminal v%4^4=1) : (1+8*v)%2048=1897 := by
  have m : (220+25*v)%256=1 := by
    have e : terminal v=220+25*v+256*(34915398+122582264*v) := by
      unfold terminal
      omega
    rw [show 4^4=(256:ℕ) by decide,e,Nat.add_mul_mod_self_left] at h
    exact h
  have a : v+256*(4*v+36)=237+256*(41*((220+25*v)/256)) := by omega
  have b := congrArg (fun z : ℕ => z%256) a
  simp only [Nat.add_mul_mod_self_left] at b
  have r : v%256=237 := b
  rw [show 1+8*v=1897+2048*(v/256) by omega,Nat.add_mul_mod_self_left] <;> decide

theorem pay_old {v : ℕ} (inv : Inv P) (h : terminal v%4^4=1) :
    Below old P (Ray40IntervalGeometry.buyer v) → Q P (Ray40IntervalGeometry.buyer v) := by
  have e : Ray40IntervalGeometry.buyer v=buyer (1+8*v) := by
    unfold Ray40IntervalGeometry.buyer buyer
    omega
  rw [e]
  exact classA inv (addr h)

theorem pay {v : ℕ} (inv : Inv P) (h : terminal v%4^4=1) :
    Below rank P (Ray40IntervalGeometry.buyer v) → Q P (Ray40IntervalGeometry.buyer v) :=
  (Row314CriticalHead.step inv _).mp (pay_old inv h)

#print axioms testA
#print axioms classA
#print axioms addr
#print axioms pay_old
#print axioms pay
end CollatzConjecture.Row314FourDeep
