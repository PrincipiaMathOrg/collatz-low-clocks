import Collatz.Community.Ledger.WalletTerminalMultiplicity
import Collatz.Community.Ledger.WalletPortfolioGrowth
import Collatz.Community.Ledger.WalletMarkPortfolio
namespace CollatzConjecture.WalletTerminalGrowth
open WalletMarkPortfolio (BasinMark)
open WalletConvergentOwners (Valid)
open Row314CommonRank (parent)
open Row314TariffBottom (Protected)
theorem power : ∃ N,∀ {s : ℕ} {f : ℕ → ℕ},Protected s f → (∀ b,0<f b) →
    ∀ C : Finset ℕ,C.Nonempty → (∀ c∈C,BasinMark s f c) →
    ∀ r : ℕ,0<r → C.card^r ≤ N^r*(r^r)^(2^r)*(41*s) :=by
  classical
  obtain ⟨N,bound⟩:=WalletTerminalMultiplicity.uniform
  refine ⟨N,?_⟩
  intro s f tariff pos C nonempty marks r rp
  obtain ⟨M,mp,room,owners⟩:=(WalletMarkPortfolio.attainable (C:=fun c=>c∈C) nonempty).mp ⟨f,tariff,pos,marks⟩
  let H := {c // c∈C}
  have docs (c : H) :=owners c.val c.property
  choose owner eligible valid div using docs
  let D := C.attach.image owner
  have neD : D.Nonempty :=by
    obtain ⟨c,hc⟩:=nonempty
    exact ⟨_,Finset.mem_image.mpr ⟨⟨c,hc⟩,C.mem_attach _,rfl⟩⟩
  have dvd (h) (hh : h∈D) : parent h∣M :=by
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hh;exact div v
  obtain ⟨positive,ds⟩:=WalletPortfolioGrowth.halves D neD mp dvd
  choose tickets small covers using bound
  have subset : C ⊆ D.biUnion tickets :=by
    intro c hc
    let v : H:=⟨c,hc⟩
    exact Finset.mem_biUnion.mpr ⟨owner v,Finset.mem_image.mpr ⟨v,C.mem_attach v,rfl⟩,
      covers _ _ (eligible v).2.2.2.2.2⟩
  have cap : C.card ≤ N*D.card :=by
    calc
      _ ≤ (D.biUnion tickets).card :=Finset.card_le_card subset
      _ ≤ ∑ h∈D,(tickets h).card :=Finset.card_biUnion_le
      _ ≤ ∑ _h∈D,N :=Finset.sum_le_sum (fun h _=>small h)
      _ = _ :=by simp [Nat.mul_comm]
  have census := ((Nat.pow_le_pow_left ds r).trans (WalletDivisorGrowth.divisor positive rp)).trans
    (Nat.mul_le_mul_left _ (show M/2≤41*s by omega))
  calc
    _ ≤ (N*D.card)^r :=Nat.pow_le_pow_left cap r
    _ = N^r*D.card^r :=Nat.mul_pow .. 
    _ ≤ _ :=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ census
#print axioms power
end CollatzConjecture.WalletTerminalGrowth
