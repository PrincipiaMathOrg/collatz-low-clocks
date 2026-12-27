import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Ledger.SignedFiveAdaptive

/-! # A fourth-step contact at arbitrary incoming tower height

For B=10 modulo 48, the integer V=(8192B+22)/3 follows a fixed
seventeen-step path to T^4(9B−1). Every available ternary factor of
V+1 exchanges one power of three for a power of two on an incoming
all-odd path. The resulting physical donor has an exact integer price.
-/
namespace CollatzConjecture.OriginalFourthUpperTowerBridge

open Function
open OriginalSinglePairReduction (upper)
open OriginalSeparatedRunHeights (Bounded)
open OriginalExpandingPairDescent (fee)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open private check check_sound from Collatz.Community.Ledger.OriginalSeparatedRunHeights
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

theorem tail {P v : ℕ} (phase : P%16=10) (center : 3*v=8192*P+22) :
    T^[17] v=T^[4] (upper P) ∧ T^[16] v≠T^[3] (upper P) ∧ Bounded v 17 v := by
  let t:=(P/16)/3
  have line : P=10+48*t := by dsimp only [t];omega
  have seen : v=27314+2^17*t := by rw [line] at center;omega
  have up : upper P=89+432*t := by unfold upper;rw [line];omega
  have third : T^[3] (upper P)=101+486*t := up ▸ lift_at (u:=54) (by decide) (by decide +kernel) (by decide +kernel) t
  have fourth : T^[4] (upper P)=152+729*t := up ▸ lift_at (u:=27) (by decide) (by decide +kernel) (by decide +kernel) t
  have pen : T^[16] v=304+1458*t := seen ▸ lift_at (u:=2) (by decide) (by decide +kernel) (by decide +kernel) t
  have last : T^[17] v=152+729*t := seen ▸ lift_at (u:=1) (by decide) (by decide +kernel) (by decide +kernel) t
  refine ⟨last.trans fourth.symm,by omega,?_⟩
  rw [seen]
  exact check_sound (by decide +kernel : check 27314 (2^17) 17 27314 (2^17)=true) t

private theorem climb {g u : ℕ} (up : 0<u) : Bounded (2^g*u-1) g (3^g*u-1) := by
  intro i scope
  have addr : 2^g*u=2^i*(2^(g-i)*u) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le scope]
  rw [addr,signedFive_adaptive_odd_run i _ (by positivity)]
  apply Nat.sub_le_sub_right
  calc
    _ ≤ 3^i*(3^(g-i)*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le scope]

def start (g u : ℕ) := 2^g*u-1
def top (g u : ℕ) := 3^g*u-1

/-- All visible contacts use the same outgoing seventeen letters.
The incoming clock, the reduction in size, and the chosen donor vary. -/
theorem bridge {P g u : ℕ} (phase : P%16=10) (div : 8192*P+25=3^(g+1)*u) :
    0<start g u ∧ 3*top g u=8192*P+22 ∧ T^[g] (start g u)=top g u ∧
    T^[g+17] (start g u)=T^[4] (upper P) ∧ Bounded (start g u) (g+17) (top g u) := by
  have up : 0<u := by by_contra! zero;rw [show u=0 by omega,Nat.mul_zero] at div;omega
  have mass : 3*(3^g*u)=8192*P+25 := by rw [←Nat.mul_assoc,←pow_succ'];exact div.symm
  have center : 3*top g u=8192*P+22 := by dsimp only [top];omega
  have route : T^[g] (start g u)=top g u := signedFive_adaptive_odd_run g u up
  have live : 0<start g u := by
    cases g with
    | zero => dsimp only [start,pow_zero,Nat.one_mul];simp only [pow_zero,Nat.one_mul] at mass;omega
    | succ k =>
      have wide : 0<2^k*u := by positivity
      dsimp only [start];rw [pow_succ',Nat.mul_assoc];omega
  have suffix:=tail phase center
  refine ⟨live,center,route,?_,?_⟩
  · rw [Nat.add_comm g 17,iterate_add_apply,route,suffix.1]
  · intro i time
    by_cases le : i ≤ g
    · exact climb up i le
    · rw [show i=(i-g)+g by omega,iterate_add_apply,route]
      exact suffix.2.2 _ (by omega)

theorem small_iff {P g u c : ℕ} (div : 8192*P+25=3^(g+1)*u) :
    start g u<c ↔ 2^g*(8192*P+25) ≤ 3^(g+1)*c := by
  have up : 0<u := by by_contra! zero;rw [show u=0 by omega,Nat.mul_zero] at div;omega
  have p : 0<2^g*u := by positivity
  rw [div,Nat.mul_left_comm, Nat.mul_le_mul_left_iff (by positivity : 0<3^(g+1))]
  unfold start;omega

theorem price_iff {P g u F : ℕ} (div : 8192*P+25=3^(g+1)*u) :
    F*start g u ≤ P ↔ (F*2^g)*(8192*P+25) ≤ 3^(g+1)*(P+F) := by
  have up : 0<u := by by_contra! zero;rw [show u=0 by omega,Nat.mul_zero] at div;omega
  have p : 0<2^g*u := by positivity
  have bal : 2^g*u=start g u+1 := by unfold start;omega
  rw [div,show (F*2^g)*(3^(g+1)*u)=3^(g+1)*(F*(2^g*u)) by ring,
    Nat.mul_le_mul_left_iff (by positivity : 0<3^(g+1)),bal,Nat.mul_add,Nat.mul_one]
  omega

private theorem rate {r g M N : ℕ} (threshold : M*2^r ≤ N*3^(r+1)) (depth : r ≤ g) :
    M*2^g ≤ N*3^(g+1) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le depth
  have grow:=Nat.mul_le_mul threshold (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
  simpa only [pow_add,Nat.mul_assoc,Nat.add_right_comm r j 1] using grow

/-- Seventeen odd steps lower the donor below the original raw source,
twenty below the original lower arm, and fifty below its paper fee. -/
theorem thresholds {P g u : ℕ} (big : 25 ≤ P) (div : 8192*P+25=3^(g+1)*u) :
    (17 ≤ g → start g u<4*P-1) ∧ (20 ≤ g → start g u<P) ∧ (50 ≤ g → fee*start g u ≤ P) := by
  have r : 8192*P+25 ≤ 8193*P := by omega
  have calcR {M N : ℕ} (good : (8193*M)*2^g ≤ N*3^(g+1)) :
      M*(2^g*(8192*P+25)) ≤ (N*3^(g+1))*P := calc
    _ ≤ M*(2^g*(8193*P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r)
    _ = ((8193*M)*2^g)*P := by ring
    _ ≤ _ := Nat.mul_le_mul_right P good
  refine ⟨?_,?_,?_⟩
  · intro depth
    have rate17:=rate (M:=8193) (N:=3) (r:=17) (by decide +kernel) depth
    have ceiling:=calcR (M:=1) (N:=3) (by simpa using rate17)
    apply (small_iff div).mpr
    simpa only [Nat.one_mul] using ceiling.trans (show (3*3^(g+1))*P ≤ 3^(g+1)*(4*P-1) from
      by rw [show (3*3^(g+1))*P=3^(g+1)*(3*P) by ring];exact Nat.mul_le_mul_left _ (by omega))
  · intro depth
    apply (small_iff div).mpr
    simpa using calcR (M:=1) (N:=1) (rate (r:=20) (by decide +kernel) depth)
  · intro depth
    apply (price_iff div).mpr
    have small:=calcR (M:=fee) (N:=1) (rate (r:=50) (by decide +kernel) depth)
    rw [←Nat.mul_assoc,Nat.one_mul] at small
    exact small.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

#print axioms tail
#print axioms bridge
#print axioms price_iff
#print axioms thresholds
end CollatzConjecture.OriginalFourthUpperTowerBridge
