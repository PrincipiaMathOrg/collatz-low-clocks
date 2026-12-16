import Collatz.Community.Ledger.OriginalGateEntropyShell
import Collatz.Community.Ledger.OriginalSparseEvenCensus
import Collatz.Community.Ledger.OriginalFixedWalletCensus
namespace CollatzConjecture.OriginalTwoGateEntropy
open OriginalEntropyExponent (tilt p entropy allowed sharp)
open OriginalEntropyFamily (rate dim)
open OriginalGateEntropyShell (all_sizes)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
noncomputable def coefficient (P : ℕ):=2*(13*(P:ℝ)^2)^tilt
private theorem factor {P : ℕ} (pos : 0<P) : 1≤coefficient P :=by
  have atLeast : (1:ℝ)≤P :=by exact_mod_cast pos
  have inner : (1:ℝ)≤13*(P:ℝ)^2 :=by nlinarith
  have lower:=Real.one_le_rpow inner allowed.1
  unfold coefficient;linarith

theorem even {N : ℕ} (pos : 0<N) :
    ((OriginalSparseEvenCensus.kept N).card:ℝ)≤512*coefficient 444*(2*(N:ℝ))^(entropy p) :=by
  rw [←sharp]
  apply all_sizes allowed.1 allowed.2 (factor (by decide : 0<444)) OriginalSparseEvenCriterion.Keep OriginalSparseEvenCriterion.failed _ _ pos
  · intro n start v within grade _ hit
    exact OriginalSparseEvenCriterion.test within grade hit
  · intro n start size
    apply OriginalGateEntropyMoment.count allowed.1
    · intro v;unfold OriginalSparseEvenCriterion.gate;omega
    · decide
    · decide
    · intro t;unfold OriginalSparseEvenCriterion.gate;omega
    · intro t;unfold OriginalSparseEvenCriterion.gate;omega

theorem h1 {N : ℕ} (pos : 0<N) :
    ((OriginalFixedWalletCensus.kept N).card:ℝ)≤512*coefficient (2^1066)*(2*(N:ℝ))^(entropy p) :=by
  rw [←sharp]
  apply all_sizes allowed.1 allowed.2 (factor (Nat.two_pow_pos 1066)) OriginalFixedWalletCensus.Keep OriginalFixedWalletCensus.failed _ _ pos
  · intro n start v inside grade aligned hit
    unfold OriginalFixedWalletCensus.Keep at hit
    change OriginalFixedWalletCensus.grade (start+v)=n at grade
    rw [grade] at hit
    have eq : (start+v)%2^(20*n)=v :=by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd aligned,zero_add,Nat.mod_eq_of_lt inside,Nat.mod_eq_of_lt inside]
    rw [eq,show start+v-v=start by omega] at hit
    exact hit
  · intro n start sz
    change ((OriginalAffineClockWindow.bad (ThreeHeightSixGateCertificates.value OriginalEveryH1Clock.buyer) (2^1066) n start 107 729 935 6561).card:ℝ)≤_
    apply OriginalGateEntropyMoment.count allowed.1
    · intro v;change _≤82+576*(start+v);omega
    · decide
    · decide
    · intro t;change _≤12*(82+576*t);omega
    · intro t;change _≤12*(82+576*t);omega

#print axioms even
#print axioms h1
end CollatzConjecture.OriginalTwoGateEntropy
