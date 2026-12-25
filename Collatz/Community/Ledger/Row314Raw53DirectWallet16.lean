import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

private theorem wallet256 (k : ℕ) : stock (62775470527543175350106575666 + 100273143182115802266829062144 * k) = (62775470527543175350106575666 + 100273143182115802266829062144 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(46193945943237215905 + 73786976294838206464 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_27,.of243_27,Row314FootRank.b243_27[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(46193945943237215905 + 73786976294838206464 * k)) % 4718592 = 5246866 % 4718592
    omega
  · change (62775470527543175350106575666 + 100273143182115802266829062144 * k) = 1484116786+1358954496*(46193945943237215905 + 73786976294838206464 * k)
    omega



def w256 : Wallet := ⟨(62775470527543175350106575666, 100273143182115802266829062144), wallet256⟩
theorem price256 (k : ℕ) : stock (62775470527543175350106575666 + 100273143182115802266829062144 * k) = 62775470527543175350106575666 + 100273143182115802266829062144 * k := w256.price k

private theorem wallet257 (k : ℕ) : stock (42701223729963365187691336498 + 200546286364231604533658124288 * k) = (42701223729963365187691336498 + 200546286364231604533658124288 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(31422114467888235447 + 147573952589676412928 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_88,.of243_88,Row314FootRank.b243_88[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(31422114467888235447 + 147573952589676412928 * k)) % 9437184 = 12862738 % 9437184
    omega
  · change (42701223729963365187691336498 + 200546286364231604533658124288 * k) = 1484116786+1358954496*(31422114467888235447 + 147573952589676412928 * k)
    omega



def w257 : Wallet := ⟨(42701223729963365187691336498, 200546286364231604533658124288), wallet257⟩
theorem price257 (k : ℕ) : stock (42701223729963365187691336498 + 200546286364231604533658124288 * k) = 42701223729963365187691336498 + 200546286364231604533658124288 * k := w257.price k

private theorem wallet258 (k : ℕ) : stock (500220416818 + 2783138807808 * k) = (500220416818 + 2783138807808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(367 + 2048 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_3663,.of6561_3663,Row314FootRank.b6561_3663[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(367 + 2048 * k)) % 10616832 = 16544530 % 10616832
    omega
  · change (500220416818 + 2783138807808 * k) = 1484116786+1358954496*(367 + 2048 * k)
    omega



def w258 : Wallet := ⟨(500220416818, 2783138807808), wallet258⟩
theorem price258 (k : ℕ) : stock (500220416818 + 2783138807808 * k) = 500220416818 + 2783138807808 * k := w258.price k

private theorem wallet259 (k : ℕ) : stock (291601863004978 + 356241767399424 * k) = (291601863004978 + 356241767399424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(214577 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_573,.of729_573,Row314FootRank.b729_573[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(214577 + 262144 * k)) % 18874368 = 33715090 % 18874368
    omega
  · change (291601863004978 + 356241767399424 * k) = 1484116786+1358954496*(214577 + 262144 * k)
    omega



def w259 : Wallet := ⟨(291601863004978, 356241767399424), wallet259⟩
theorem price259 (k : ℕ) : stock (291601863004978 + 356241767399424 * k) = 291601863004978 + 356241767399424 * k := w259.price k

private theorem wallet260 (k : ℕ) : stock (34792078168882 + 44530220924928 * k) = (34792078168882 + 44530220924928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(25601 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_25,.of81_25,Row314FootRank.b81_25[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(25601 + 32768 * k)) % 4718592 = 6186898 % 4718592
    omega
  · change (34792078168882 + 44530220924928 * k) = 1484116786+1358954496*(25601 + 32768 * k)
    omega



def w260 : Wallet := ⟨(34792078168882, 44530220924928), wallet260⟩
theorem price260 (k : ℕ) : stock (34792078168882 + 44530220924928 * k) = 34792078168882 + 44530220924928 * k := w260.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
