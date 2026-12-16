import Collatz.Community.Ledger.OriginalSharpTowerExitAudit
import Collatz.Community.Ledger.OriginalSharpTowerThirdDescent

/-! # The exact excess clock at the first affordable upper meeting

At the canonical fee the first short-lag observation has a 58-step
excess. The lower bound checks all possible affordable starts. The
certificate attaining it follows a fixed 68-step word and then the
remaining odd run.
-/
namespace CollatzConjecture.OriginalSharpTowerOptimalExit

open Function
open OriginalSharpTowerCompanion (lower height)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerFirstExit (exitClock)
open OriginalSharpTowerThirdDescent (Contact)
open OriginalSharpTowerExitFork (Reach)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

theorem as_reach {B F lag s : ℕ} (fp : 0<F) : Contact B F lag s ↔
    Reach (B/F) (s+lag) (T^[s] (upper B)) := by
  constructor
  · rintro ⟨y,yp,j,paid,time,hit⟩
    exact ⟨y,yp,j,time,(Nat.le_div_iff_mul_le fp).mpr (by simpa only [Nat.mul_comm y] using paid),hit⟩
  · rintro ⟨y,yp,j,time,small,hit⟩
    exact ⟨y,yp,j,by simpa only [Nat.mul_comm y] using (Nat.le_div_iff_mul_le fp).mp small,time,hit⟩

theorem fixed {m B w : ℕ} (p : Placed m B) (address : Normalized m B w) (phase : w%4=3) :
    ∃ y>0,276745*y≤B ∧ T^[exitClock m+58] y=T^[exitClock m] (upper B) := by
  obtain ⟨y,yp,paid,atTwo⟩:=OriginalSharpTowerExitAudit.attained_price p address
  have size : 2≤height m := by dsimp only [height];omega
  have top : T^[height m+66] y=T^[height m] (lower B) := by
    rw [show height m+66=(height m-2)+68 by omega,iterate_add_apply,atTwo,←iterate_add_apply]
    rw [Nat.sub_add_cancel size]
  obtain ⟨t,fork⟩:=OriginalSharpTowerCompanion.fork p.physical.binary address phase
  refine ⟨y,yp,paid,?_⟩
  rw [fork.common,show exitClock m+58=2+(height m+66) by dsimp only [height,exitClock];omega,iterate_add_apply]
  exact (OriginalSharpTowerExitFork.two_preimages t _).mpr (.inl (top.trans fork.lower_top))

/-- At the first possible upper clock the remaining choice of lag has
an exact threshold, for every budget at the canonical price. -/
theorem exact_lag {m B w F lag : ℕ} (p : Placed m B) (address : Normalized m B w) (phase : w%4=3)
    (low : 196609≤F) (high : F≤276745) : Contact B F lag (exitClock m) ↔ 58≤lag := by
  constructor
  · intro path
    by_contra! fast
    have big:=p.scale
    have room : lag+2≤10*m := by omega
    have short:=(OriginalSharpTowerCompanion.at_exit_iff p address phase ((by decide : 155670≤196609).trans low) room).mp
      ((as_reach ((by decide : 0<196609).trans_le low)).mp path)
    obtain ⟨y,yp,j,clock,small,hit⟩:=short
    have full : F*y≤B := by simpa only [Nat.mul_comm y] using (Nat.le_div_iff_mul_le ((by decide : 0<196609).trans_le low)).mp small
    have paid := (Nat.mul_le_mul_right y low).trans full
    have facts:=OriginalSharpTowerCompanion.start p.physical.binary address
    have price : y<lower B := by have bound:=facts.2.2;omega
    have bits : 2^(height m)∣lower B+1 := ⟨w,facts.1⟩
    have enough : 128≤height m := by dsimp only [height,OriginalSharpTowerPairDescent.laps];omega
    obtain ⟨i,under,_,meet⟩:=OriginalSharpTowerExitFork.rollback (c:=128) (d:=65) price (by decide)
      (height m) enough bits (by omega) hit
    exact OriginalSharpTowerExitAudit.excluded p address yp paid under meet
  · intro enough
    obtain ⟨y,yp,paid,hit⟩:=fixed p address phase
    exact ⟨y,yp,exitClock m+58,(Nat.mul_le_mul_right y high).trans paid,Nat.add_le_add_left enough _,hit⟩

theorem first {m B w F lag : ℕ} (p : Placed m B) (address : Normalized m B w) (phase : w%4=3)
    (low : 196609≤F) (high : F≤276745) (enough : 58≤lag) (room : lag+2≤10*m) :
    IsLeast {s | Contact B F lag s} (exitClock m) := by
  refine ⟨(exact_lag p address phase low high).mpr enough,?_⟩
  intro s member
  by_contra! early
  obtain ⟨y,yp,j,paid,time,hit⟩:=member
  have delay:=OriginalSharpTowerFirstExit.before p address phase yp
    ((Nat.mul_le_mul_right y ((by decide : 155670≤196609).trans low)).trans paid) early hit
  omega

#print axioms exact_lag
#print axioms first
end CollatzConjecture.OriginalSharpTowerOptimalExit
