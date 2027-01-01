import Collatz.Community.Ledger.WalletWholeZeroWord
namespace CollatzConjecture.WalletWholePairZero
open WalletWholeH1 (b low high)
open WalletSuffixKernel (M)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxRecDepth 6500
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10000
private theorem room (q : ℕ) : 81*low q+266≤110*b q ∧ 0<b q:=by dsimp [low,b];omega
private theorem universal (q g u : ℕ) (eq : 81*low q+266=2^(g+10)*u) (cash : 110*M<2^(g+10)) :
    0<u ∧ M*u<b q ∧ shortcutStep^[g+16] (b q)=u ∧ shortcutStep^[g+16] (9*b q-1)=u :=by
  have avail:=price (R:=M) (g:=g+10) (X:=low q) (B:=b q) (u:=u) eq (room q).1 (room q).2 cash
  obtain ⟨vp,l,r⟩:=generic q g u eq
  exact ⟨vp,avail,l,r⟩
theorem values {q : ℕ} (hit : Hit q) :
    ∃ u,0<u ∧ M*u<b q ∧ shortcutStep^[2144] (b q)=u ∧ shortcutStep^[2144] (9*b q-1)=u :=by
  obtain ⟨u,eq⟩:=hit
  have h:=universal q 2128 u eq (by decide +kernel)
  rw [show 2128+16=2144 by decide] at h
  exact ⟨u,h⟩
#print axioms cell
#print axioms values
end CollatzConjecture.WalletWholePairZero
