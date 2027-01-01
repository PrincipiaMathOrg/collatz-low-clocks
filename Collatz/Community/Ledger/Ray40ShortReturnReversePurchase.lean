import Collatz.Community.Ledger.Ray40ShortReturnCandidate
import Collatz.Community.Ledger.Ray40ShortReturnAffineObstructions

namespace CollatzConjecture.Ray40ShortReturnReversePurchase
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open Ray40OddAbsoluteBudget (c)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Ray40ShortReturnReverseCore (parameter donor)
open private fee_fits bound3485 support_bridge from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate
open private q_unit from Collatz.Community.Ledger.Ray40ElevenReturn

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 30000

theorem support {v w z : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*parameter z) (guard : z%32≠23) :
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  have details := Ray40ShortReturnReverseCore.row_and_guard z
  obtain ⟨dp,smaller⟩ := Ray40ShortReturnReverseCore.size z
  have unit : donor z%9=1 := calc
    _ = (donor z%288)%9 := (Nat.mod_mod_of_dvd _ (by decide : 9∣288)).symm
    _ = 1 := by rw [details.1]
  have bound : old (donor z) ≤ (K*2^1119)*(1+3^4240*w) := by
    rw [q]
    exact (Ray40ShortReturnCandidate.open_row_fee details.1 (details.2.mpr guard)).trans
      (Nat.mul_le_mul_left _ (by simpa only [←Nat.add_assoc] using smaller))
  have base : 9*(K*2^1119)*(3^3485+1) ≤ 32*4^3485 := by
    simpa only [Nat.mul_assoc] using bound3485
  have price := fee_fits wp addr bound
    (Ray40PricedSelectorFork.monotone_pow_bound base (by decide : 3485≤4240))
  have buys : Supports old (c v) (c v) := by
    apply (support_bridge v (c v)).mp
    intro P inv below
    obtain ⟨firstLo,firstHi⟩ := Ray40IntervalGeometry.deep_endpoints (by decide : 0<4240) addr
    have loEq : shortcutStep^[33+2*4240] (buyer v)=2+2048*parameter z := by rw [firstLo,q]; ring
    have hiEq : shortcutStep^[33+2*4240] (9*buyer v-1)=5+6144*parameter z := by
      rw [firstHi,pow_succ' (3:ℕ) 4240,Nat.mul_assoc,q]
      ring
    obtain ⟨returnLo,returnHi⟩ := Ray40ElevenReturn.ordinary_return (parameter z)
    obtain ⟨endLo,endHi⟩ := Ray40ShortReturnReverseCore.contacts z
    have lower := ((labels_of_meet inv (j:=0) loEq).trans (labels_of_meet inv (j:=0) returnLo)).trans
      (labels_of_meet inv endLo)
    have upper := ((labels_of_meet inv (j:=0) hiEq).trans (labels_of_meet inv (j:=0) returnHi)).trans
      (labels_of_meet inv endHi)
    exact lower.trans ((below _ dp unit price).trans upper.symm)
  exact ⟨buys,(Ray40OddAbsoluteBudget.prepaid_fixed buys).2.2⟩

private theorem assemble {q r : ℕ} (small : r < 32) (qnine : 9∣q)
    (dyadic : Nat.ModEq 67108864 q (1+2048*parameter r)) :
    ∃ z : ℕ, z%32=r ∧ q=1+2048*parameter z := by
  have targetNine : 9∣1+2048*parameter r := by
    unfold parameter
    omega
  have ternary : Nat.ModEq 9 q (1+2048*parameter r) :=
    (Nat.modEq_zero_iff_dvd.mpr qnine).trans (Nat.modEq_zero_iff_dvd.mpr targetNine).symm
  have combined : Nat.ModEq 603979776 q (1+2048*parameter r) :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 67108864 9)).mp ⟨dyadic,ternary⟩
  change q%603979776=(1+2048*parameter r)%603979776 at combined
  have ceiling : 1+2048*parameter r < 603979776 := by unfold parameter; omega
  rw [Nat.mod_eq_of_lt ceiling] at combined
  let z := r+32*(q/603979776)
  refine ⟨z,by dsimp only [z]; omega, ?_⟩
  calc
    q = q%603979776+603979776*(q/603979776) := (Nat.mod_add_div _ _).symm
    _ = 1+2048*parameter z := by rw [combined]; dsimp only [parameter,z]; ring

theorem cofinal {r : ℕ} (small : r < 32) (kept : r≠23) (N : ℕ) :
    ∃ v w z : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4240*w ∧ w%2=1 ∧ z%32=r ∧
      3^4240*w=1+2048*parameter z ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  have targetOdd : (1+2048*parameter r)%2=1 := by omega
  obtain ⟨v,w,rank,wp,addr,wodd,hit⟩ :=
    cofinal_dyadic (k:=4240) (m:=26) (by decide) targetOdd N
  obtain ⟨z,residue,q⟩ := assemble small (q_unit addr) hit
  exact ⟨v,w,z,rank,wp,addr,wodd,residue,q,(support wp addr q (by rwa [residue])).2⟩

#print axioms support
#print axioms cofinal
end CollatzConjecture.Ray40ShortReturnReversePurchase
