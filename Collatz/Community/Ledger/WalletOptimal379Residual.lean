import Collatz.Community.Ledger.WalletOptimal379Cert
namespace CollatzConjecture.WalletOptimal379Residual
open WalletOptimal379 (root pay)
open WalletUnitDonorArithmetic (Q)
open WalletUnifiedResidual (V Residual)
open WalletUnitDonorStrict (ray previous)
local notation "T" => shortcutStep

theorem remaining (J : ℕ→ℕ) {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) :
    (∀ x,0<x → x%9=1 → Q P x) ↔
      ∀ x,Residual J x → x%2^408≠379 → TriplingAgreementBelowWith (V J) P x → Q P x :=by
  change (∀ x,0<x → x%9=1 → WalletFiveEqualRank.Q P x) ↔ _
  rw [WalletUnifiedResidual.criterion J inv]
  constructor
  · intro all x r _;exact all x r
  · intro cb x r below
    by_cases addr : x%2^408=379
    · have e : root.eval (x/2^408)=x :=by
        have eu:=Nat.mod_add_div x (2^408);rw [addr] at eu;exact eu
      rw [←e] at below ⊢
      exact pay J inv _ below
    · exact cb x r addr below

theorem cofinal (n : ℕ) (deep : 408≤n) :
    Residual Nat.log2 (ray n 1) ∧ ray n 1%2^408=379 :=by
  have positive : 0<ray n 1 :=by unfold ray;positivity
  have below : n≤(ray n 1).log2 :=by apply (Nat.le_log2 positive.ne').mpr;unfold ray;omega
  have cap : (ray n 1).log2<n+5 :=by
    apply (Nat.log2_lt positive.ne').mpr
    have h : 379<2^n :=(show 379<2^408 by decide +kernel).trans_le (Nat.pow_le_pow_right (by decide) deep)
    unfold ray;rw [pow_add];omega
  refine ⟨previous _ _ _ (by omega) (by omega) (by omega),?_⟩
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le deep
  unfold ray;rw [pow_add]
  rw [show 379+9*(2^408*2^v)*1=379+2^408*(9*2^v) by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by decide +kernel)

#print axioms remaining
#print axioms cofinal
end CollatzConjecture.WalletOptimal379Residual
