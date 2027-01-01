import Collatz.Community.Ledger.OriginalSharpTowerFirstExit

/-! # All incoming paths at the first possible exit from an odd run

The target 9t+2 has exactly two two-step predecessors. For a sufficiently
small source a visit to that target is equivalent to a visit to one of
the two crests two clocks earlier. A bounded excess over a long odd run
can in turn be checked at a fixed height.
-/
namespace CollatzConjecture.OriginalSharpTowerExitFork

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 120000

private theorem prev (x y : ℕ) : T x=y ↔ x=2*y ∨ 3*x+1=2*y := by
  unfold shortcutStep
  split <;> rename_i parity <;> rw [Nat.even_iff] at parity <;> omega

theorem two_preimages (t x : ℕ) : T^[2] x=9*t+2 ↔ x=12*t+2 ∨ x=36*t+8 := by
  change T (T x)=9*t+2 ↔ _
  constructor
  · intro h
    rcases (prev ..).mp h with a|b
    · have e : T x=18*t+4 := by omega
      have p:=(prev ..).mp e
      omega
    · have e : T x=6*t+1 := by omega
      have p:=(prev ..).mp e
      omega
  · rintro (rfl|rfl)
    · have low : T (12*t+2)=6*t+1 := (prev ..).mpr (.inl (by omega))
      rw [low];exact (prev ..).mpr (.inr (by omega))
    · have high : T (36*t+8)=18*t+4 := (prev ..).mpr (.inl (by omega))
      rw [high];exact (prev ..).mpr (.inl (by omega))

def Reach (cash time x : ℕ) : Prop := ∃ y>0,∃ j≤time, y≤cash ∧ T^[j] y=x

/-- The source budget excludes starting at the fork or at either of
the intervening points. Both alternatives in the equivalence are ordinary. -/
theorem reach_iff {cash t : ℕ} (small : cash<6*t+1) (time : ℕ) :
    Reach cash (time+2) (9*t+2) ↔ Reach cash time (12*t+2) ∨ Reach cash time (36*t+8) := by
  constructor
  · rintro ⟨y,yp,j,room,fee,hit⟩
    have d : 2≤j := by
      by_contra! short
      interval_cases j
      · rw [iterate_zero_apply] at hit;omega
      · rw [iterate_one] at hit
        have e:=(prev ..).mp hit
        omega
    obtain ⟨i,ji⟩:=Nat.exists_eq_add_of_le d
    rw [ji,iterate_add_apply] at hit
    rcases (two_preimages t (T^[i] y)).mp hit with low|high
    · exact .inl ⟨y,yp,i,by omega,fee,low⟩
    · exact .inr ⟨y,yp,i,by omega,fee,high⟩
  · rintro (⟨y,yp,j,room,fee,hit⟩|⟨y,yp,j,room,fee,hit⟩)
    · exact ⟨y,yp,2+j,by omega,fee,(iterate_add_apply T 2 j y).trans ((two_preimages t _).mpr (.inl hit))⟩
    · exact ⟨y,yp,2+j,by omega,fee,(iterate_add_apply T 2 j y).trans ((two_preimages t _).mpr (.inr hit))⟩

/-- Any path from below the starting point that reaches an arbitrarily
high odd crest with at most d excess steps has already entered by height c
once c+5 is at least 2d. -/
theorem rollback {X y c d : ℕ} (small : y<X) (threshold : 2*d≤c+5) (h : ℕ) (room : c≤h)
    (aligned : 2^h∣X+1) {j : ℕ} (time : j≤h+d) (hit : T^[j] y=T^[h] X) :
    ∃ i≤c+d, j=(h-c)+i ∧ T^[i] y=T^[c] X := by
  induction h generalizing j with
  | zero =>
    obtain rfl : c=0 := by omega
    exact ⟨j,time,by omega,hit⟩
  | succ h ih =>
    by_cases last : c=h+1
    · subst c
      exact ⟨j,time,by omega,hit⟩
    obtain ⟨u,up,start,top⟩:=OriginalOddTowerContactWindow.tower aligned
    obtain ⟨odds,prevHit|cost⟩:=OriginalOddTowerFirstContact.contact (Nat.succ_pos h) up
      (small.trans_eq start) (hit.trans top)
    · have positive : 0<j := (Nat.succ_pos h).trans (odds.trans_le (shortcutOddCount_le j y))
      rw [Nat.succ_sub_one,←start] at prevHit
      have sub : 2^h∣X+1 := (pow_dvd_pow 2 (Nat.le_succ h)).trans aligned
      obtain ⟨i,early,clock,meets⟩:=ih (by omega) sub (by omega : j-1≤h+d) prevHit
      exact ⟨i,early,by omega,meets⟩
    · omega

#print axioms reach_iff
#print axioms rollback
end CollatzConjecture.OriginalSharpTowerExitFork
