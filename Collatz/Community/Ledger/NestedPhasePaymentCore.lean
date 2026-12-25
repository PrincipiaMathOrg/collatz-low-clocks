import Collatz.Community.Ledger.PaidShellTightnessCore

/- 69 nested native phase payments (lean-dfcd95b4ff99), staged
   core. Composition interface: 69 cases packaging seven positive
   true-wallet shells, z = 112 flagship eight-bit case. NOT
   established here: WalletSecondBook/WalletSecondReceiver
   instantiation, 69-case physical proof, tariff applications, or
   diffusive comparison. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.NestedPhasePaymentCore

theorem counts : 7 < 69 ∧ 69 < 112 := by norm_num

/-- Composition interface: if every one of the 69 cases pays and
    each shell is covered by some case, every shell pays. -/
theorem shells_pay {Case Shell : Type} {covers : Case → Shell → Prop}
    {pay : Case → Prop} {shellPay : Shell → Prop}
    (hpay : ∀ c, pay c)
    (htransfer : ∀ c s, covers c s → pay c → shellPay s)
    (hcover : ∀ s, ∃ c, covers c s) :
    ∀ s, shellPay s := by
  intro s
  obtain ⟨c, hc⟩ := hcover s
  exact htransfer c s hc (hpay c)

end CollatzConjecture.NestedPhasePaymentCore
