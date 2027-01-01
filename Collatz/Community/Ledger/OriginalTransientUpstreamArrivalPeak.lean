import Collatz.Community.Ledger.OriginalAffordableArrivalPeak
import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal

/-! # A late high excursion before arriving at the initial 328 upper arm

Each integral 328-step edge fixes the target's first 64 ternary digits.
Every ordinary arrival from below one third of that target exceeds 2048 times
the target during its last 92 steps. The actual original paper tariff satisfies
this starting bound. The result holds at every nonterminal label.
-/
namespace CollatzConjecture.OriginalTransientUpstreamArrivalPeak

open Function
open OriginalSinglePairReduction (upper)
open OriginalAffordableArrivalPeak (inspect of_certificate reverse_bound)
open OriginalTransientUpperCycleChart (Edge intercept)
open OriginalTransientUpperCycleTerminal (Run)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1600

abbrev residue : ℕ := 1501819185660518043781597425392
abbrev modulus : ℕ := 3^64

/-- This ternary address requires only the edge equation. -/
theorem address {P C : ℕ} (edge : Edge P C) : ∃ t, upper P=residue+modulus*t := by
  have pos : 0<P := by
    by_contra! zero
    have ep : 3^207*C+intercept=2^328*P := edge
    rw [show P=0 by omega,Nat.mul_zero] at ep
    have positive : 0 < intercept := by decide
    omega
  have hop : 2^328*P=3^207*C+intercept := edge.symm
  have target : 2^328*upper P+2^328=(9*3^207)*C+9*intercept := calc
    _ = 2^328*(upper P+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ = 9*(2^328*P) := by rw [show upper P+1=9*P by unfold upper;omega];ring
    _ = _ := by rw [hop];ring
  have base : 9*intercept ≡ 2^328*residue+2^328 [MOD modulus] := by decide +kernel
  have pulse : (9*3^207)*C ≡ 0 [MOD modulus] := Nat.modEq_zero_iff_dvd.mpr
    ((by decide +kernel : modulus ∣ 9*3^207).mul_right C)
  have eqn : 2^328*upper P+2^328 ≡ 2^328*residue+2^328 [MOD modulus] := by
    rw [target]
    simpa only [Nat.zero_add] using pulse.add base
  have atTarget : upper P ≡ residue [MOD modulus] := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 2).pow 64 328) (Nat.ModEq.add_right_cancel' (2^328) eqn)
  have rel : (upper P)%modulus=residue := Eq.trans atTarget (Nat.mod_eq_of_lt (by decide +kernel : residue < modulus))
  exact ⟨(upper P)/modulus,by simpa only [rel] using (Nat.mod_add_div (upper P) modulus).symm⟩

private theorem first_certificate : inspect 1024 residue modulus 79 residue modulus=true := by decide +kernel
private theorem second_certificate : inspect 2048 residue modulus 92 residue modulus=true := by decide +kernel

/-- The 1024-fold excursion is forced within 79 reverse steps. -/
theorem first {P C y j : ℕ} (edge : Edge P C) (cheap : 3*y<upper P) (visit : T^[j] y=upper P) :
    ∃ i ≤ j, j ≤ i+79 ∧ 1024*upper P<T^[i] y :=
  of_certificate first_certificate (address edge) cheap visit

/-- The stronger threshold exceeds 2048 times the initial upper value.
Its position is between twelve and ninety-two steps before arrival. -/
theorem peak {P C y j : ℕ} (edge : Edge P C) (cheap : 3*y<upper P) (visit : T^[j] y=upper P) :
    ∃ i, i+12 ≤ j ∧ j ≤ i+92 ∧ 2048*upper P<T^[i] y := by
  obtain ⟨i,ij,time,peak⟩:=of_certificate second_certificate (address edge) cheap visit
  have cap:=reverse_bound (j-i) (T^[i] y)
  rw [←iterate_add_apply,Nat.sub_add_cancel ij,visit] at cap
  have dist : 11<j-i := by
    by_contra! short
    have ratio : 2^(j-i) ≤ 2048 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) short
    have :=(cap.trans (Nat.mul_le_mul_right (upper P) ratio)).not_gt peak
    exact this
  exact ⟨i,by omega,time,peak⟩

/-- Every donor funded by the original paper fee satisfies the excursion
bound, without any length or odd-count assumption on its route. -/
theorem paid {P C y j : ℕ} (edge : Edge P C) (yp : 0<y) (fee : 196609*y ≤ P)
    (visit : T^[j] y=upper P) : ∃ i, i+12 ≤ j ∧ j ≤ i+92 ∧ 2048*upper P<T^[i] y :=
  peak edge (by unfold upper;omega) visit

theorem nonterminal {H k P Z y j : ℕ} (way : Run H (k+1) P Z) (yp : 0<y) (fee : 196609*y ≤ P)
    (visit : T^[j] y=upper P) : ∃ i, i+12 ≤ j ∧ j ≤ i+92 ∧ 2048*upper P<T^[i] y := by
  cases way with
  | succ _ edge _ => exact paid edge yp fee visit

#print axioms address
#print axioms first
#print axioms peak
#print axioms nonterminal
end CollatzConjecture.OriginalTransientUpstreamArrivalPeak
