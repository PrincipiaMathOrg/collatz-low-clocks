import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

private theorem wallet224 (k : ℕ) : stock (174868317049277747203748388658 + 2406555436370779254403897491456 * k) = (174868317049277747203748388658 + 2406555436370779254403897491456 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨567442,419904⟩,Row314JointCheap.book729_256,.of729_256,Row314JointCheap.book729_256[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5361606954831576248 + 73786976294838206464 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_269,.of729_269,Row314FootRank.b729_269[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (567442+419904*(5361606954831576248 + 73786976294838206464 * k)) % 4718592 = 6461074 % 4718592
    omega
  · change (174868317049277747203748388658 + 2406555436370779254403897491456 * k) = 44074524466+32614907904*(5361606954831576248 + 73786976294838206464 * k)
    omega



def w224 : Wallet := ⟨(174868317049277747203748388658, 2406555436370779254403897491456), wallet224⟩
theorem price224 (k : ℕ) : stock (174868317049277747203748388658 + 2406555436370779254403897491456 * k) = 174868317049277747203748388658 + 2406555436370779254403897491456 * k := w224.price k

private theorem wallet225 (k : ℕ) : stock (10040369156763455187697723215961906 + 19714502134749423652076728250007552 * k) = (10040369156763455187697723215961906 + 19714502134749423652076728250007552 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨567442,419904⟩,Row314JointCheap.book729_256,.of729_256,Row314JointCheap.book729_256[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(307846006688618340723360 + 604462909807314587353088 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_358,.of729_358,Row314FootRank.b729_358[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (567442+419904*(307846006688618340723360 + 604462909807314587353088 * k)) % 452984832 = 675565714 % 452984832
    omega
  · change (10040369156763455187697723215961906 + 19714502134749423652076728250007552 * k) = 44074524466+32614907904*(307846006688618340723360 + 604462909807314587353088 * k)
    omega



def w225 : Wallet := ⟨(10040369156763455187697723215961906, 19714502134749423652076728250007552), wallet225⟩
theorem price225 (k : ℕ) : stock (10040369156763455187697723215961906 + 19714502134749423652076728250007552 * k) = 10040369156763455187697723215961906 + 19714502134749423652076728250007552 * k := w225.price k

private theorem wallet226 (k : ℕ) : stock (8132571684658 + 8349416423424 * k) = (8132571684658 + 8349416423424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨567442,419904⟩,Row314JointCheap.book729_256,.of729_256,Row314JointCheap.book729_256[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(248 + 256 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_64,.of81_64,Row314FootRank.b81_64[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (567442+419904*(248 + 256 * k)) % 663552 = 1189522 % 663552
    omega
  · change (8132571684658 + 8349416423424 * k) = 44074524466+32614907904*(248 + 256 * k)
    omega



def w226 : Wallet := ⟨(8132571684658, 8349416423424), wallet226⟩
theorem price226 (k : ℕ) : stock (8132571684658 + 8349416423424 * k) = 8132571684658 + 8349416423424 * k := w226.price k

private theorem wallet227 (k : ℕ) : stock (224403758419762 + 474989023199232 * k) = (224403758419762 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1981556 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_147,.of243_147,Row314FootRank.b243_147[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(1981556 + 4194304 * k)) % 3623878656 = 5819162770 % 3623878656
    omega
  · change (224403758419762 + 474989023199232 * k) = 55480114+113246208*(1981556 + 4194304 * k)
    omega



def w227 : Wallet := ⟨(224403758419762, 474989023199232), wallet227⟩
theorem price227 (k : ℕ) : stock (224403758419762 + 474989023199232 * k) = 224403758419762 + 474989023199232 * k := w227.price k

private theorem wallet228 (k : ℕ) : stock (70785637341973488577445513563954 + 136906264824648775361643946180608 * k) = (70785637341973488577445513563954 + 136906264824648775361643946180608 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(625059669476734166475980 + 1208925819614629174706176 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_207,.of243_207,Row314FootRank.b243_207[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(625059669476734166475980 + 1208925819614629174706176 * k)) % 9663676416 = 17903859346 % 9663676416
    omega
  · change (70785637341973488577445513563954 + 136906264824648775361643946180608 * k) = 55480114+113246208*(625059669476734166475980 + 1208925819614629174706176 * k)
    omega



def w228 : Wallet := ⟨(70785637341973488577445513563954, 136906264824648775361643946180608), wallet228⟩
theorem price228 (k : ℕ) : stock (70785637341973488577445513563954 + 136906264824648775361643946180608 * k) = 70785637341973488577445513563954 + 136906264824648775361643946180608 * k := w228.price k

private theorem wallet229 (k : ℕ) : stock (16316682374962 + 949978046398464 * k) = (16316682374962 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(144081 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_41,.of243_41,Row314FootRank.b243_41[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(144081 + 8388608 * k)) % 603979776 = 706396114 % 603979776
    omega
  · change (16316682374962 + 949978046398464 * k) = 55480114+113246208*(144081 + 8388608 * k)
    omega



def w229 : Wallet := ⟨(16316682374962, 949978046398464), wallet229⟩
theorem price229 (k : ℕ) : stock (16316682374962 + 949978046398464 * k) = 16316682374962 + 949978046398464 * k := w229.price k

private theorem wallet230 (k : ℕ) : stock (32537502977842 + 118747255799808 * k) = (32537502977842 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(287316 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_81,.of243_81,Row314FootRank.b243_81[13]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(287316 + 1048576 * k)) % 452984832 = 604362898 % 452984832
    omega
  · change (32537502977842 + 118747255799808 * k) = 55480114+113246208*(287316 + 1048576 * k)
    omega



def w230 : Wallet := ⟨(32537502977842, 118747255799808), wallet230⟩
theorem price230 (k : ℕ) : stock (32537502977842 + 118747255799808 * k) = 32537502977842 + 118747255799808 * k := w230.price k

private theorem wallet231 (k : ℕ) : stock (57980075544370 + 59373627899904 * k) = (57980075544370 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(511982 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_568,.of729_568,Row314FootRank.b729_568[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(511982 + 524288 * k)) % 150994944 = 268685074 % 150994944
    omega
  · change (57980075544370 + 59373627899904 * k) = 55480114+113246208*(511982 + 524288 * k)
    omega



def w231 : Wallet := ⟨(57980075544370, 59373627899904), wallet231⟩
theorem price231 (k : ℕ) : stock (57980075544370 + 59373627899904 * k) = 57980075544370 + 59373627899904 * k := w231.price k

private theorem wallet232 (k : ℕ) : stock (23994662031154 + 118747255799808 * k) = (23994662031154 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(211880 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_74,.of729_74,Row314FootRank.b729_74[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(211880 + 1048576 * k)) % 1811939328 = 1996377490 % 1811939328
    omega
  · change (23994662031154 + 118747255799808 * k) = 55480114+113246208*(211880 + 1048576 * k)
    omega



def w232 : Wallet := ⟨(23994662031154, 118747255799808), wallet232⟩
theorem price232 (k : ℕ) : stock (23994662031154 + 118747255799808 * k) = 23994662031154 + 118747255799808 * k := w232.price k

private theorem wallet233 (k : ℕ) : stock (8886350136686530943320874947378 + 12834962327310822690154119954432 * k) = (8886350136686530943320874947378 + 12834962327310822690154119954432 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨447634,419904⟩,Row314JointCheap.book729_48,.of729_48,Row314JointCheap.book729_48[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),(408694246332518983738 + 590295810358705651712 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_18,.of2187_18,Row314FootRank.b2187_18[22]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (447634+419904*(408694246332518983738 + 590295810358705651712 * k)) % 3538944 = 3568402 % 3538944
    omega
  · change (8886350136686530943320874947378 + 12834962327310822690154119954432 * k) = 23179170610+21743271936*(408694246332518983738 + 590295810358705651712 * k)
    omega



def w233 : Wallet := ⟨(8886350136686530943320874947378, 12834962327310822690154119954432), wallet233⟩
theorem price233 (k : ℕ) : stock (8886350136686530943320874947378 + 12834962327310822690154119954432 * k) = 8886350136686530943320874947378 + 12834962327310822690154119954432 * k := w233.price k

private theorem wallet234 (k : ℕ) : stock (1450748814130 + 4947802324992 * k) = (1450748814130 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(307452 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_0,.of243_0,Row314FootRank.b243_0[11]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(307452 + 1048576 * k)) % 452984832 = 453367954 % 452984832
    omega
  · change (1450748814130 + 4947802324992 * k) = 8266546+4718592*(307452 + 1048576 * k)
    omega



def w234 : Wallet := ⟨(1450748814130, 4947802324992), wallet234⟩
theorem price234 (k : ℕ) : stock (1450748814130 + 4947802324992 * k) = 1450748814130 + 4947802324992 * k := w234.price k

private theorem wallet235 (k : ℕ) : stock (13708407302370164117995397938 + 22282920707136844948184236032 * k) = (13708407302370164117995397938 + 22282920707136844948184236032 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2905190214023624869026 + 4722366482869645213696 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_206,.of243_206,Row314FootRank.b243_206[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(2905190214023624869026 + 4722366482869645213696 * k)) % 9437184 = 17445394 % 9437184
    omega
  · change (13708407302370164117995397938 + 22282920707136844948184236032 * k) = 8266546+4718592*(2905190214023624869026 + 4722366482869645213696 * k)
    omega



def w235 : Wallet := ⟨(13708407302370164117995397938, 22282920707136844948184236032), wallet235⟩
theorem price235 (k : ℕ) : stock (13708407302370164117995397938 + 22282920707136844948184236032 * k) = 13708407302370164117995397938 + 22282920707136844948184236032 * k := w235.price k

private theorem wallet236 (k : ℕ) : stock (1565285991182855420798444338 + 2785365088392105618523029504 * k) = (1565285991182855420798444338 + 2785365088392105618523029504 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(331727343915908690726 + 590295810358705651712 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_224,.of243_224,Row314FootRank.b243_224[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(331727343915908690726 + 590295810358705651712 * k)) % 37748736 = 72577810 % 37748736
    omega
  · change (1565285991182855420798444338 + 2785365088392105618523029504 * k) = 8266546+4718592*(331727343915908690726 + 590295810358705651712 * k)
    omega



def w236 : Wallet := ⟨(1565285991182855420798444338, 2785365088392105618523029504), wallet236⟩
theorem price236 (k : ℕ) : stock (1565285991182855420798444338 + 2785365088392105618523029504 * k) = 1565285991182855420798444338 + 2785365088392105618523029504 * k := w236.price k

private theorem wallet237 (k : ℕ) : stock (9445176124210 + 9895604649984 * k) = (9445176124210 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2001692 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_228,.of243_228,Row314FootRank.b243_228[18]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(2001692 + 2097152 * k)) % 3623878656 = 7027122322 % 3623878656
    omega
  · change (9445176124210 + 9895604649984 * k) = 8266546+4718592*(2001692 + 2097152 * k)
    omega



def w237 : Wallet := ⟨(9445176124210, 9895604649984), wallet237⟩
theorem price237 (k : ℕ) : stock (9445176124210 + 9895604649984 * k) = 9445176124210 + 9895604649984 * k := w237.price k

private theorem wallet238 (k : ℕ) : stock (31754953522 + 309237645312 * k) = (31754953522 + 309237645312 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(6728 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_77,.of243_77,Row314FootRank.b243_77[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(6728 + 65536 * k)) % 339738624 = 447679378 % 339738624
    omega
  · change (31754953522 + 309237645312 * k) = 8266546+4718592*(6728 + 65536 * k)
    omega



def w238 : Wallet := ⟨(31754953522, 309237645312), wallet238⟩
theorem price238 (k : ℕ) : stock (31754953522 + 309237645312 * k) = 31754953522 + 309237645312 * k := w238.price k

private theorem wallet239 (k : ℕ) : stock (190040122162 + 309237645312 * k) = (190040122162 + 309237645312 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(40273 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_81,.of243_81,Row314FootRank.b243_81[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(40273 + 65536 * k)) % 113246208 = 151090642 % 113246208
    omega
  · change (190040122162 + 309237645312 * k) = 8266546+4718592*(40273 + 65536 * k)
    omega



def w239 : Wallet := ⟨(190040122162, 309237645312), wallet239⟩
theorem price239 (k : ℕ) : stock (190040122162 + 309237645312 * k) = 190040122162 + 309237645312 * k := w239.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
