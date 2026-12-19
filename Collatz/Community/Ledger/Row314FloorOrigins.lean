import Collatz.Community.Ledger.Row314FloorLegacyImage
namespace CollatzConjecture.Row314FloorOrigins
open ThreeHeightSixGateCertificates
open Row314TariffBottom (parent)
open Row314FootRank
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def classes : List (ℕ × ℕ) := [(12288,5269), (16384,2364), (73728,72737), (165888,139684), (177147,95159), (497664,230984), (1990656,1599121), (3538944,53510), (3538944,1488471), (4478976,3737057), (4782969,3629481), (5971968,3098257), (5971968,3262097), (5971968,4351633), (6718464,3928273), (10616832,1095255), (14348907,4082501), (14348907,6760608), (31850496,10925655), (31850496,21542487), (53747712,26494609), (129140163,88087904), (362797056,86207729), (644972544,578382961), (1719926784,203138460)]
def Cell (t : ℕ) : Prop := ∃ q ∈ classes, Nat.ModEq q.1 t q.2
private def fits (f : Form) (q : ℕ × ℕ) : Bool :=
  decide (0<f.slope ∧ f.slope/Nat.gcd f.slope 147456=q.1 ∧
    (65170+147456*q.2)%f.slope=f.constant%f.slope)
private def certified (f : Form) := decide (Avoids 65170 147456 f.slope (f.constant%f.slope)) || classes.any (fits f)
private theorem from_gate {f : Form} {t : ℕ} (ok : certified f=true)
    (con : (65170+147456*t)%f.slope=f.constant%f.slope) : Cell t := by
  simp only [certified, Bool.or_eq_true] at ok
  rcases ok with off|cell
  · exact (avoids_at (of_decide_eq_true off) t con).elim
  obtain ⟨q,mem,accepted⟩ := List.any_eq_true.mp cell
  obtain ⟨pos,modulus,start⟩ := of_decide_eq_true accepted
  have eqn : Nat.ModEq f.slope (65170+147456*t) (65170+147456*q.2) := con.trans start.symm
  have cancel := (Nat.ModEq.add_left_cancel' 65170 eqn).cancel_left_div_gcd pos
  exact ⟨q,mem,modulus ▸ cancel⟩

private theorem books {gs : List Gate} (used : CompanionBook gs) : gs.all (fun g => certified g.form)=true := by
  cases used <;> decide

theorem of_foot {t : ℕ} (foot : Foot (parent (226+512*t))) : Cell t := by
  obtain ⟨gs,used,g,mem,con⟩ := foot
  apply from_gate (List.all_eq_true.mp (books used) g mem)
  have eqn : parent (226+512*t)=65170+147456*t := by unfold parent; omega
  rwa [eqn] at con

theorem foot_of_cell {t : ℕ} (hit : Cell t) : Foot (parent (226+512*t)) := by
  obtain ⟨q,mem,con⟩ := hit
  simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨b243_104,.of243_104,b243_104[12]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%12288=5269%12288 at con
    change (82+288*(226+512*t))%1811939328=2588950162%1811939328; omega
  · refine ⟨b729_105,.of729_105,b729_105[5]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%16384=2364%16384 at con
    change (82+288*(226+512*t))%2415919104=2764570258%2415919104; omega
  · refine ⟨b729_719,.of729_719,b729_719[18]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%73728=72737%73728 at con
    change (82+288*(226+512*t))%10871635968=21597208210%10871635968; omega
  · refine ⟨b81_68,.of81_68,b81_68[20]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%165888=139684%165888 at con
    change (82+288*(226+512*t))%24461180928=45058490002%24461180928; omega
  · refine ⟨b729_54,.of729_54,b729_54[16]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%177147=95159%177147 at con
    change (82+288*(226+512*t))%13060694016=14031830674%13060694016; omega
  · refine ⟨b6561_3045,.of6561_3045,b6561_3045[22]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%497664=230984%497664 at con
    change (82+288*(226+512*t))%73383542784=107443584658%73383542784; omega
  · refine ⟨b243_195,.of243_195,b243_195[18]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%1990656=1599121%1990656 at con
    change (82+288*(226+512*t))%293534171136=529334222482%293534171136; omega
  · refine ⟨b6561_99,.of6561_99,b6561_99[18]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%3538944=53510%3538944 at con
    change (82+288*(226+512*t))%521838526464=529728962194%521838526464; omega
  · refine ⟨b243_102,.of243_102,b243_102[3]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%3538944=1488471%3538944 at con
    change (82+288*(226+512*t))%521838526464=741322571410%521838526464; omega
  · refine ⟨b6561_5474,.of6561_5474,b6561_5474[12]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%4478976=3737057%4478976 at con
    change (82+288*(226+512*t))%660451885056=1211503427218%660451885056; omega
  · refine ⟨b6561_858,.of6561_858,b6561_858[12]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%4782969=3629481%4782969 at con
    change (82+288*(226+512*t))%5509980288=6230707858%5509980288; omega
  · refine ⟨b729_378,.of729_378,b729_378[4]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%5971968=3098257%5971968 at con
    change (82+288*(226+512*t))%880602513408=1337459162770%880602513408; omega
  · refine ⟨b729_398,.of729_398,b729_398[7]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%5971968=3262097%5971968 at con
    change (82+288*(226+512*t))%880602513408=1361618353810%880602513408; omega
  · refine ⟨b729_531,.of729_531,b729_531[7]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%5971968=4351633%5971968 at con
    change (82+288*(226+512*t))%880602513408=1522276974226%880602513408; omega
  · refine ⟨b6561_3836,.of6561_3836,b6561_3836[18]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%6718464=3928273%6718464 at con
    change (82+288*(226+512*t))%990677827584=1569925316242%990677827584; omega
  · refine ⟨b729_75,.of729_75,b729_75[3]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%10616832=1095255%10616832 at con
    change (82+288*(226+512*t))%1565515579392=1727017565842%1565515579392; omega
  · refine ⟨b243_203,.of243_203,b243_203[4]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%14348907=4082501%14348907 at con
    change (82+288*(226+512*t))%8264970432=15176431954%8264970432; omega
  · refine ⟨b2187_674,.of2187_674,b2187_674[6]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%14348907=6760608%14348907 at con
    change (82+288*(226+512*t))%16529940864=21625767442%16529940864; omega
  · refine ⟨b2187_750,.of2187_750,b2187_750[3]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%31850496=10925655%31850496 at con
    change (82+288*(226+512*t))%4696546738176=6307600187026%4696546738176; omega
  · refine ⟨b2187_1479,.of2187_1479,b2187_1479[3]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%31850496=21542487%31850496 at con
    change (82+288*(226+512*t))%4696546738176=7873115766418%4696546738176; omega
  · refine ⟨b6561_3234,.of6561_3234,b6561_3234[3]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%53747712=26494609%53747712 at con
    change (82+288*(226+512*t))%7925422620672=11832211750546%7925422620672; omega
  · refine ⟨b19683_12894,.of19683_12894,b19683_12894[7]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%129140163=88087904%129140163 at con
    change (82+288*(226+512*t))%297538935552=492454744210%297538935552; omega
  · refine ⟨b59049_14031,.of59049_14031,b59049_14031[9]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%362797056=86207729%362797056 at con
    change (82+288*(226+512*t))%53496602689536=66208449642130%53496602689536; omega
  · refine ⟨b2187_1961,.of2187_1961,b2187_1961[5]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%644972544=578382961%644972544 at con
    change (82+288*(226+512*t))%95105071448064=180391109410450%95105071448064; omega
  · refine ⟨b59049_6974,.of59049_6974,b59049_6974[8]'(by decide),List.getElem_mem (by decide),?_⟩
    change t%1719926784=203138460%1719926784 at con
    change (82+288*(226+512*t))%253613523861504=537181032545938%253613523861504; omega

theorem foot_iff (t : ℕ) : Foot (parent (226+512*t)) ↔ Cell t := ⟨of_foot,foot_of_cell⟩

theorem floor_iff (b : ℕ) : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b ↔
    Row314LocalizedFootprints.LowDonors b ∨ ∃ t, b=parent (127+288*t) ∧ Cell t := by
  rw [Row314FloorLegacyImage.floor_iff]
  simp only [foot_iff]

#print axioms foot_iff
#print axioms floor_iff
end CollatzConjecture.Row314FloorOrigins
