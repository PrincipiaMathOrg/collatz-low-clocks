import Collatz.Community.Ledger.OriginalH1SpineStrict
import Mathlib.Data.Nat.Factorization.Basic
namespace CollatzConjecture.OriginalH1PostExitGuard
open ThreeHeightSixGateCertificates (value)
open OriginalEveryH1Clock (buyer)
open OriginalH1PostExit (passes)
open private receipt from Collatz.Community.Ledger.OriginalH1SpineStrict
def height (q : ℕ):=(37+243*q).factorization 2
def oddpart (q : ℕ):=(37+243*q)/2^(height q)
def stop (H q : ℕ):=decide (6≤height q) && passes H (3^(height q-3)*oddpart q)
theorem actual {H q : ℕ} (hit : stop H q=true) :
    shortcutStep^[H+(height q+6)] (value buyer q)=shortcutStep^[H+(height q+6)] (9*value buyer q-1) :=by
  obtain ⟨yes,phase⟩:=Bool.and_eq_true_iff.mp hit
  have hi : 6≤height q:=of_decide_eq_true yes
  let s:=height q-6
  have eq : s+6=height q:=by dsimp [s];omega
  have shape : 37+243*q=2^(s+6)*oddpart q :=by rw [eq];exact (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
  have test : passes H (3^(s+3)*oddpart q)=true :=by rw [show s+3=height q-3 by dsimp [s];omega];exact phase
  have seen:=OriginalH1PostExit.merged shape test
  rwa [show s+12=height q+6 by dsimp [s];omega] at seen
theorem strict (z : ℕ) :
    let q:=OriginalH1SpineStrict.coord z
    OriginalFixedWalletCensus.Keep q ∧ stop 8 q=true :=by
  let q:=OriginalH1SpineStrict.coord z
  have power:=OriginalH1SpineStrict.shape z
  have ht : height q=OriginalH1SpineStrict.a z :=by unfold height q;rw [power];exact Nat.factorization_pow_self Nat.prime_two
  have odd : oddpart q=1 :=by unfold oddpart;rw [ht];dsimp [q];rw [power,Nat.div_self (Nat.two_pow_pos _)]
  have hi : 6≤OriginalH1SpineStrict.a z :=by unfold OriginalH1SpineStrict.a;omega
  refine ⟨(OriginalH1SpineStrict.strict z).1,?_⟩
  change stop 8 q=true
  unfold stop;rw [ht,odd,Nat.mul_one,show decide (6≤OriginalH1SpineStrict.a z)=true from decide_eq_true hi,Bool.true_and]
  exact receipt z
#print axioms actual
#print axioms strict
end CollatzConjecture.OriginalH1PostExitGuard
