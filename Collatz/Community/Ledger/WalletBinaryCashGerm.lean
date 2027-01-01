import Collatz.Community.Ledger.WalletClassCharacterization
import Collatz.Community.Ledger.WalletProfileSlopes
namespace CollatzConjecture.WalletBinaryCashGerm
open WalletCashSlope (Pass tube)
open WalletWholePairDepth (Both)
open WalletWholePairBook (start)
set_option maxHeartbeats 400000
theorem slope {s q d k : ℕ} (a : Bool) (same : s≡q [MOD 2^d]) (small : k ≤ d) :
    shortcutSlope k (start a s)=shortcutSlope k (start a q):=by
  have reduces (n : ℕ) : shortcutSlope k (start a n)=shortcutSlope k (start a (n%2^k)):=by
    have h:=(WalletProfileSlopes.profile a (n%2^k) k (n/2^k)).2
    rw [Nat.mod_add_div] at h;exact h
  have e : s%2^k=q%2^k:=same.of_dvd (pow_dvd_pow 2 small)
  exact (reduces s).trans ((congrArg (fun x=>shortcutSlope k (start a x)) e).trans (reduces q).symm)
theorem pass {s q d k : ℕ} (a : Bool) (same : s≡q [MOD 2^d]) (small : k ≤ d) :
    Pass a s k ↔ Pass a q k:=by unfold Pass;rw [slope a same small]
def Buys (s d m : ℕ):=∃ K H,∀ n,K ≤ n → Both (tube s d m n) H
theorem invariant {s q d m l : ℕ} (same : s≡q [MOD 2^d]) (mo : Odd m) (lo : Odd l) : Buys s d m ↔ Buys q d l:=by
  unfold Buys;rw [WalletClassCharacterization.pair_iff _ _ _ mo,WalletClassCharacterization.pair_iff _ _ _ lo]
  have one (a : Bool) : (∃ k ≤ d,Pass a s k) ↔ ∃ k ≤ d,Pass a q k:=by
    constructor
    · rintro ⟨k,lim,yes⟩;exact ⟨k,lim,(pass a same lim).mp yes⟩
    · rintro ⟨k,lim,yes⟩;exact ⟨k,lim,(pass a same lim).mpr yes⟩
  exact and_congr (one false) (one true)
#print axioms invariant
end CollatzConjecture.WalletBinaryCashGerm
