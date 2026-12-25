import Collatz.Community.Ledger.OriginalTwoMeetingWordReduction
import Collatz.Community.Ledger.OriginalFourthUpperPartner

/-! # A smaller original pair with a 26-step first meeting

For a positive start y congruent to -1 modulo 2^37, set
C=3^23(y+1)-29366. Both original child tips enter the orbit of y
at clock 37. They first meet one another after 26 synchronous steps.
-/
namespace CollatzConjecture.OriginalThirtySevenChild

open Function
open OriginalSinglePairReduction (upper)
open OriginalPaidGateTransport (Enters)
open OriginalTwoMeetingWordReduction (First)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 210000

abbrev D : ℕ := 3^23
private abbrev lo : ℕ := D*2^37-29366
private abbrev hi : ℕ := 9*lo-1
private abbrev delta : ℕ := 2^37*D

theorem chart {y : ℕ} (div : 2^37 ∣ y+1) :
    let C:=D*(y+1)-29366
    0 < C ∧ C%144=10 ∧ T^[25] C≠T^[25] (upper C) ∧ T^[26] C=T^[26] (upper C) ∧
      T^[37] C=T^[37] y ∧ T^[37] (upper C)=T^[37] y := by
  obtain ⟨v,eqn⟩:=div
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show v≠0 by rintro rfl;simp at eqn)
  let C:=D*(y+1)-29366
  have yf : y=(2^37-1)+2^37*v := by omega
  have cf : C=lo+delta*v := by dsimp only [C,D,lo,delta];omega
  have uf : upper C=hi+(9*delta)*v := by rw [cf];unfold upper;dsimp only [hi,lo,delta,D];omega
  have l25:=lift_at (n:=25) (a:=lo) (step:=delta) (u:=D*2^12)
    (base:=204929208725502799408) (slope:=204929208725502799872)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  have u25:=lift_at (n:=25) (a:=hi) (step:=9*delta) (u:=9*D*2^12)
    (base:=68309736241834266469) (slope:=68309736241834266624)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  have l26:=lift_at (n:=26) (a:=lo) (step:=delta) (u:=D*2^11)
    (base:=102464604362751399704) (slope:=102464604362751399936)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  have u26:=lift_at (n:=26) (a:=hi) (step:=9*delta) (u:=9*D*2^11)
    (base:=102464604362751399704) (slope:=102464604362751399936)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  have l37:=lift_at (n:=37) (a:=lo) (step:=delta) (u:=D)
    (base:=3^37-1) (slope:=3^37) rfl (by decide +kernel) (by decide +kernel) v
  have u37:=lift_at (n:=37) (a:=hi) (step:=9*delta) (u:=9*D)
    (base:=3^37-1) (slope:=3^37) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  have y37:=lift_at (n:=37) (a:=2^37-1) (step:=2^37) (u:=1)
    (base:=3^37-1) (slope:=3^37) (by decide) (by decide +kernel) (by decide +kernel) v
  have different : T^[25] (lo+delta*v) ≠ T^[25] (hi+(9*delta)*v) := by
    intro h
    have gt:=Nat.add_lt_add_of_lt_of_le (by decide : 68309736241834266469 < 204929208725502799408)
      (Nat.mul_le_mul_right v (by decide : 68309736241834266624 ≤ 204929208725502799872))
    exact gt.ne' (l25.symm.trans (h.trans u25))
  change 0 < C ∧ C%144=10 ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [cf];dsimp only [lo,delta,D];omega
  · rw [cf];dsimp only [lo,delta,D];omega
  · change T^[25] C ≠ T^[25] (upper C)
    rw [uf,cf];exact different
  · change T^[26] C = T^[26] (upper C)
    rw [uf,cf];exact l26.trans u26.symm
  · change T^[37] C = T^[37] y
    rw [cf,yf];exact l37.trans y37.symm
  · change T^[37] (upper C) = T^[37] y
    rw [uf,yf];exact u37.trans y37.symm

theorem enters (L : ℕ) : Enters (fun C=>L<C ∧ C%144=10 ∧ First C 26) 37 D
    (29366+max L (2*3^52)) := by
  intro y large div
  let C:=D*(y+1)-29366
  obtain ⟨cp,prof,apart,together,low,high⟩:=chart div
  have paid : y+1 ≤ D*(y+1) := Nat.le_mul_of_pos_left _ (by decide : 0 < D)
  have enough : max L (2*3^52) < C := by dsimp only [C];omega
  have first : First C 26 := by
    intro i j lim
    constructor
    · intro hit
      have bound : 2*3^(max i j) < C := (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : max i j ≤ 52))).trans_lt
        ((le_max_right ..).trans_lt enough)
      obtain ⟨rfl,_,_⟩:=OriginalMeetingClockDichotomy.short_meeting bound hit
      by_contra! other
      have early : i ≤ 25 := by omega
      have later:=congrArg (T^[25-i]) hit
      rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel early] at later
      exact apart later
    · rintro ⟨rfl,rfl⟩;exact together
  exact ⟨C,cp,Nat.sub_le ..,⟨(le_max_left ..).trans_lt enough,prof,first⟩,low,high⟩

#print axioms chart
#print axioms enters
end CollatzConjecture.OriginalThirtySevenChild
