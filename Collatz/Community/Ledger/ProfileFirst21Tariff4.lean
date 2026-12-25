import Collatz.Community.Ledger.ProfileFirst21Forms
import Collatz.Community.Ledger.NativeProfileFlow
namespace CollatzConjecture.ProfileFirst21StockBook
open NativeProfileFlow (admitFloor interior called from127)
open ProfileFirst21Forms (buyer)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private theorem a768 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788155249970 87042659012253300578844672 := called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 13644410083034470484 18446744073709551616 64382404262525788155249970 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a769 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788359117106 87042659012253300578844672 := interior .b41472_100Path 0 (by decide +kernel) 64382404262525788359117106 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a770 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788385219122 87042659012253300578844672 := interior .b41472_21682Path 10 (by decide +kernel) 64382404262525788385219122 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a771 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788482908722 87042659012253300578844672 := interior .b124416_37554Path 0 (by decide +kernel) 64382404262525788482908722 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a772 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788510112050 87042659012253300578844672 := interior .b41472_10468Path 0 (by decide +kernel) 64382404262525788510112050 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a773 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788579089202 87042659012253300578844672 := interior .b41472_28338Path 4 (by decide +kernel) 64382404262525788579089202 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a774 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788589360434 87042659012253300578844672 := called .of729_76 .of2187_20 0 12 (by decide +kernel) (by decide +kernel) 13644410083034470576 18446744073709551616 64382404262525788589360434 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a775 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788821260338 87042659012253300578844672 := interior .b41472_22194Path 0 (by decide +kernel) 64382404262525788821260338 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a776 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525788963096882 87042659012253300578844672 := interior .b41472_100Path 0 (by decide +kernel) 64382404262525788963096882 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a777 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525790541615666 87042659012253300578844672 := interior .b41472_12772Path 0 (by decide +kernel) 64382404262525790541615666 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
private theorem a778 : NativeProfileFlow.Ready buyer.a buyer.s 64382404262525790898827826 87042659012253300578844672 := interior .b124416_37554Path 0 (by decide +kernel) 64382404262525790898827826 87042659012253300578844672 (by decide +kernel) (by decide +kernel)
theorem stock16 {f : Form} (mem : f∈ProfileFirst21Forms.sheet16) : NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  simp only [ProfileFirst21Forms.sheet16,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a768
  · exact a769
  · exact a770
  · exact a771
  · exact a772
  · exact a773
  · exact a774
  · exact a775
  · exact a776
  · exact a777
  · exact a778
#print axioms stock16
end CollatzConjecture.ProfileFirst21StockBook
