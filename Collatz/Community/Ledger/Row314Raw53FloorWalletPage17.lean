import Collatz.Community.Ledger.Row314Exact62Wallet00
import Collatz.Community.Ledger.Row314Exact62Wallet01
import Collatz.Community.Ledger.Row314Exact62Wallet02
import Collatz.Community.Ledger.Row314Exact62Wallet03
import Collatz.Community.Ledger.Row314Exact62Wallet05
import Collatz.Community.Ledger.Row314Exact62Wallet07
import Collatz.Community.Ledger.Row314Exact62Wallet08
import Collatz.Community.Ledger.Row314Raw53FloorWalletCore

namespace CollatzConjecture.Row314Raw53FloorWallet.Page17
open Row314DirectAffineCoupons (Form stock)
open Row314Shared54Coupons (priced)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem wallet274 (k : ℕ) : stock (3161862825778 + 12524124635136 * k) = (3161862825778 + 12524124635136 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_31410,.b124416_31410Path,Row314JointInterior.b124416_31410[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (3161862825778 + 12524124635136 * k) % 12524124635136 = 28210112096050 % 12524124635136
  omega


private theorem wallet278 (k : ℕ) : stock (6629400370 + 130459631616 * k) = (6629400370 + 130459631616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_6322,.b124416_6322Path,Row314JointInterior.b124416_6322[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (6629400370 + 130459631616 * k) % 130459631616 = 267548663602 % 130459631616
  omega


def wallets : List Form := [(143387140402, 154618822656), (1843185970, 9663676416), (3161862825778, 12524124635136), (19517672242, 77309411328), (9824523058, 28991029248), (127701418546, 309237645312), (6629400370, 130459631616), (2949771826, 4831838208), (122253161266, 154618822656), (1306436953906, 1391569403904), (198693347122, 309237645312), (372019762, 1207959552), (16391605042, 38654705664), (674009650, 1207959552), (70029874, 1207959552), (825412402, 1207959552)]

theorem all_funded : ∀ d ∈ wallets, Funded d := by
  intro d inside
  unfold wallets at inside
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet90
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet196
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact wallet274
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet204
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet185
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet122
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact wallet278
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet3
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet48
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet81
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet51
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet8
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet36
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet7
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet17
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet88
  nomatch inside

#print axioms all_funded
end CollatzConjecture.Row314Raw53FloorWallet.Page17
