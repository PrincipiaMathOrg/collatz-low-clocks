import Collatz.Community.Ledger.OriginalSingleCells
namespace CollatzConjecture.OriginalSingleBook
open OriginalSingleCells
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
def row0 : Cell := ⟨15139,59049,4782969,641698,(11677913907208037199246619,87042659012253300578844672),true,23,4,19,0⟩
private theorem checked0 : good row0=true := by decide +kernel
def row1 : Cell := ⟨49290,59049,4782969,3502456,(63739297351377490870665883,87042659012253300578844672),true,23,4,19,0⟩
private theorem checked1 : good row1=true := by decide +kernel
def row2 : Cell := ⟨39858,59049,4782969,2250763,(40960415241327358711867483,87042659012253300578844672),true,23,4,19,0⟩
private theorem checked2 : good row2=true := by decide +kernel
def row3 : Cell := ⟨53965,59049,4782969,1313107,(23896522191049721368293403,87042659012253300578844672),false,22,3,23,4⟩
private theorem checked3 : good row3=true := by decide +kernel
def row4 : Cell := ⟨36084,59049,4782969,3414004,(62129607371168162952630043,87042659012253300578844672),false,22,3,23,4⟩
private theorem checked4 : good row4=true := by decide +kernel
def row5 : Cell := ⟨93075,177147,14348907,5675605,(68858171664676604849664667,174085318024506601157689344),true,24,4,20,0⟩
private theorem checked5 : good row5=true := by decide +kernel
def row6 : Cell := ⟨118293,177147,14348907,10972519,(133121948566879773269710939,174085318024506601157689344),true,24,4,20,0⟩
private theorem checked6 : good row6=true := by decide +kernel
def row7 : Cell := ⟨4976,531441,43046721,24306577,(393193078481602126029312667,696341272098026404630757376),true,22,0,22,0⟩
private theorem checked7 : good row7=true := by decide +kernel
def row8 : Cell := ⟨335537,531441,43046721,6755902,(109286219334792092133980251,696341272098026404630757376),true,22,0,22,0⟩
private theorem checked8 : good row8=true := by decide +kernel
def row9 : Cell := ⟨1168237,1594323,129140163,59383060,(640403025377526089505904411,1392682544196052809261514752),true,23,0,23,0⟩
private theorem checked9 : good row9=true := by decide +kernel
def row10 : Cell := ⟨1391858,1594323,129140163,128987332,(1391034373240034835620795035,1392682544196052809261514752),true,23,0,23,0⟩
private theorem checked10 : good row10=true := by decide +kernel
def row11 : Cell := ⟨1090538,1594323,129140163,38091238,(410786241995198397094705243,1392682544196052809261514752),true,23,0,23,0⟩
private theorem checked11 : good row11=true := by decide +kernel
def row12 : Cell := ⟨361234,4782969,387420489,371870368,(2673567273399226040043087643,2785365088392105618523029504),true,24,0,24,0⟩
private theorem checked12 : good row12=true := by decide +kernel
def row13 : Cell := ⟨283535,4782969,387420489,350578546,(2520489417811007578435621531,2785365088392105618523029504),true,24,0,24,0⟩
private theorem checked13 : good row13=true := by decide +kernel
def row14 : Cell := ⟨4614524,4782969,387420489,214234405,(1540241286566171139909531739,2785365088392105618523029504),true,24,0,24,0⟩
private theorem checked14 : good row14=true := by decide +kernel
def rows := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14]
theorem valid_rows : rows.all good=true := by
  simp only [rows,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,Bool.true_and]

def addresses := rows.flatMap fun w=>(List.range (4782969/w.period)).map (fun k=>w.first+w.period*k)
def accepts (s : ℕ) : Bool := rows.any (fun w=>s%w.period==w.first)

theorem count : addresses.toFinset.card=489 := by
  have unique : addresses.Nodup := by decide +kernel
  rw [List.toFinset_card_of_nodup unique]
  decide +kernel

theorem field {s : ℕ} (mem : s%4782969∈addresses) : accepts s=true := by
  obtain ⟨w,found,x⟩:=List.mem_flatMap.mp mem
  obtain ⟨k,_,hk⟩:=List.mem_map.mp x
  obtain ⟨bound,dvd,_⟩:=of_decide_eq_true (List.all_eq_true.mp valid_rows w found)
  apply List.any_eq_true.mpr;refine ⟨w,found,?_⟩
  apply beq_iff_eq.mpr
  rw [←Nat.mod_mod_of_dvd s dvd,←hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

theorem recognized (q : ℕ) : accepts (15139+59049*q)=true := by
  apply List.any_eq_true.mpr
  refine ⟨row0,by simp [rows],?_⟩
  change ((15139+59049*q)%59049==15139)=true
  apply beq_iff_eq.mpr;omega

theorem every (r : Fin 22528) (N : ℕ) : ∃ s,N<s ∧ s%22528=r.val ∧ accepts s=true := by
  let q:=21913*(22528+r.val-15139)+22528*(N+1)
  let s:=15139+59049*q
  have h:=r.isLt
  exact ⟨s,by unfold s q;omega,by unfold s q;omega,recognized q⟩

#print axioms count
#print axioms field
#print axioms every
end CollatzConjecture.OriginalSingleBook
