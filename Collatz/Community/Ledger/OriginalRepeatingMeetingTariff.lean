import Collatz.Community.Ledger.OriginalRepeatingMeetingChains
import Collatz.Community.Ledger.OriginalTwoDonorInterval
import Collatz.Community.Ledger.OriginalRowZeroPrimitiveCutoff

/-! # Exact affordability on the 312-step original return

Four edges make the terminal label affordable at the original parent. Its
ordinary path to the lower endpoint already fits the parent's binary horizon.
The same label meets the upper endpoint at its 301st iterate. On a surviving
historical fourth-residual parent, every affordable path to the upper endpoint
itself must therefore take longer than the full historical search.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingTariff

open Function
open OriginalRepeatingMeetingChart (clock period odds intercept Phase Edge)
open OriginalRepeatingMeetingChains (Run)
open OriginalSinglePairReduction (upper)
open OriginalTwoDonorInterval (Affordable)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 10000

private abbrev D : ℕ := 3^odds-2^period
private def mass (x : ℕ) := D*x+intercept

private theorem edge_mass {P C : ℕ} (edge : Edge P C) :
    3^odds*mass C=2^period*mass P := by
  have split : D+2^period=3^odds := by decide +kernel
  have move:=congrArg (D*·) (show 3^odds*C+intercept=2^period*P from edge)
  unfold mass
  linear_combination move + intercept*split.symm

private theorem run_mass {k P Z : ℕ} (run : Run k P Z) :
    3^(odds*k)*mass Z=2^(period*k)*mass P := by
  induction run with
  | zero => simp
  | @succ k P C Z root edge tail ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_add,pow_add]
    calc
      _ = 3^odds*(3^(odds*k)*mass Z) := by ring
      _ = 3^odds*(2^(period*k)*mass C) := by rw [ih]
      _ = 2^(period*k)*(3^odds*mass C) := by ring
      _ = _ := by rw [edge_mass edge];ring

private theorem binary_mass {P : ℕ} (phase : Phase P) : 2^clock∣mass P := by
  apply Nat.modEq_zero_iff_dvd.mp
  exact ((phase.mul_left D).add_right intercept).trans (by decide +kernel)

private theorem mass_bound {Z : ℕ} (phase : Phase Z) : mass Z ≤ 2^317*Z := by
  have small : intercept ≤ (2^317-D)*OriginalRepeatingMeetingChart.seed := by decide +kernel
  have room : D ≤ 2^317 := by decide +kernel
  have price := small.trans (Nat.mul_le_mul_left _ (OriginalRepeatingMeetingChains.seed_le phase))
  calc
    mass Z ≤ D*Z+(2^317-D)*Z := Nat.add_le_add_left price _
    _ = 2^317*Z := by rw [←Nat.add_mul,Nat.add_sub_of_le room]

private theorem lower_ratio {k P Z : ℕ} (run : Run k P Z) : 31^k*Z ≤ P := by
  induction run with
  | zero => simp
  | succ root edge tail ih =>
    rw [pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 31]
    exact (Nat.mul_le_mul_left 31 ih).trans edge.contracts.le

/-- The terminal label itself pays the original tariff from the fourth edge on. -/
theorem price_iff {k P Z : ℕ} (run : Run k P Z) : 196609*Z ≤ P ↔ 4 ≤ k := by
  constructor
  · intro fee
    by_contra! short
    have bound:=run.price.trans (Nat.mul_le_mul_right Z
      (Nat.pow_le_pow_right (by decide : 0 < (33:ℕ)) (by omega : k ≤ 3)))
    have pos:=(OriginalRepeatingMeetingResidual.large run.last.1.1)
    norm_num at bound
    omega
  · intro long
    exact (Nat.mul_le_mul_right Z ((by decide : 196609 ≤ (31:ℕ)^4).trans
      (Nat.pow_le_pow_right (by decide) long))).trans (lower_ratio run)

/-- The binary address retained at the terminal covers the whole clock
up to a factor of 65536, at every depth. -/
theorem binary_clock {k P Z : ℕ} (run : Run k P Z) : 2^(period*k) ≤ 65536*Z := by
  obtain ⟨v,eqn⟩:=binary_mass run.first.1.1
  have div : 2^(period*k+clock) ∣ 3^(odds*k)*mass Z := by
    rw [run_mass run,eqn,pow_add,←Nat.mul_assoc]
    exact dvd_mul_right ..
  have onZ := ((by decide : Nat.Coprime 2 3).pow (period*k+clock) (odds*k)).dvd_of_dvd_mul_left div
  have positive : 0 < mass Z := Nat.add_pos_right _ (by decide +kernel)
  have bound := (Nat.le_of_dvd positive onZ).trans (mass_bound run.last.1.1)
  have rearr : (2:ℕ)^317*Z=2^clock*(65536*Z) := by
    rw [←Nat.mul_assoc];rfl
  rw [pow_add,Nat.mul_comm _ (2^clock),rearr] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

theorem inside {k P Z : ℕ} (run : Run k P Z) (long : 4 ≤ k) : period*k ≤ P.log2 := by
  have fee:=(price_iff run).mpr long
  have width:=(binary_clock run).trans ((Nat.mul_le_mul_right Z (by decide : 65536≤196609)).trans fee)
  exact (Nat.le_log2 (by have := OriginalRepeatingMeetingResidual.large run.first.1.1;omega)).mpr width

/-- One explicit affordable ordinary orbit supplies both sides. -/
theorem paid_meetings {k P Z : ℕ} (run : Run k P Z) (long : 4 ≤ k) :
    T^[period*k] Z=P ∧ T^[clock+period*k] Z=T^[clock] (upper P) ∧
    Affordable P P ∧ Affordable P (upper P) := by
  have hit : T^[clock+period*k] Z=T^[clock] (upper P) := by
    rw [iterate_add_apply,run.lower,OriginalRepeatingMeetingChart.meeting run.first.1.1]
  have fee:=(price_iff run).mpr long
  have large:=OriginalRepeatingMeetingResidual.large run.last.1.1
  exact ⟨run.lower,hit,⟨Z,by omega,fee,period*k,0,run.lower⟩,
    ⟨Z,by omega,fee,clock+period*k,clock,hit⟩⟩

/-- On this family the lower half of the literal full-pair test always
passes after four edges. The residual then excludes every affordable inverse
arrival to the upper label throughout the binary horizon. -/
theorem residual_upper {k P Z : ℕ} (run : Run k P Z) (long : 4 ≤ k) (miss : Residual4 P) :
    ∀ {y j : ℕ}, 0<y → 196609*y ≤ P → T^[j] y=upper P → P.log2+1 < j := by
  have pos:=OriginalRepeatingMeetingResidual.large run.last.1.1
  have lower : TriplingShortAncestorResidual.search P (P.log2+1) P=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨Z,period*k,by omega,(price_iff run).mpr long,(inside run long).trans (Nat.le_succ _),run.lower⟩
  intro y j yp fee hit
  by_contra! early
  have upperHit : TriplingShortAncestorResidual.search P (P.log2+1) (9*P-1)=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨y,j,yp,fee,early,hit⟩
  have profile:=run.first.2
  have row : 10+144*(P/144)=P := by omega
  change TriplingFullHorizonResidual.test4 (P/144)=false at miss
  delta TriplingFullHorizonResidual.test4 TriplingFullHorizonResidual.fullPair at miss
  simp only [row,lower,upperHit,Bool.and_self,Bool.or_true] at miss
  contradiction

#print axioms price_iff
#print axioms binary_clock
#print axioms paid_meetings
#print axioms residual_upper
end CollatzConjecture.OriginalRepeatingMeetingTariff
