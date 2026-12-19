import Collatz.Community.Ledger.OriginalOddTowerFirstContact

/-! # Extending a paid incoming-word bound through an odd tower

A certificate for long incoming paths and one short-path exclusion at a
fixed tower height suffice for every height up to the available binary
precision. An earlier contact rolls back one odd step on each path.
-/
namespace CollatzConjecture.OriginalOddTowerContactWindow

open Function
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false

theorem tower {X h : ℕ} (address : 2^h∣X+1) :
    ∃ u>0, X=2^h*u-1 ∧ T^[h] X=3^h*u-1 := by
  obtain ⟨u,factor⟩:=address
  have pos : 0<u := by by_contra! bad;rw [show u=0 by omega,Nat.mul_zero] at factor;omega
  have start : X=2^h*u-1 := by omega
  exact ⟨u,pos,start,start ▸ signedFive_adaptive_odd_run h u pos⟩

/-- The long/short split has clock `q+h` at height `h`. The terminal
short exclusion at height `d` controls all earlier heights as well. -/
theorem propagate {X y D q d cost : ℕ} (aligned : 2^D∣X+1) (small : y<X)
    (threshold : 2*q ≤ d+7)
    (long : ∀ h ≤ D, ∀ j, q+h ≤ j → T^[j] y=T^[h] X → cost+h<shortcutOddCount j y)
    (early : ∀ j ≤ q+d, T^[j] y≠T^[d] X)
    {h j : ℕ} (scope : h ≤ D) (hit : T^[j] y=T^[h] X) : cost+h<shortcutOddCount j y := by
  induction h using Nat.strong_induction_on generalizing j with
  | ind h ih =>
    by_cases late : q+h ≤ j
    · exact long h scope j late hit
    by_cases short : h ≤ d
    · apply False.elim (early (d-h+j) (by omega) ?_)
      rw [iterate_add_apply,hit,←iterate_add_apply,Nat.sub_add_cancel short]
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    obtain ⟨u,pos,start,top⟩:=tower ((pow_dvd_pow 2 scope).trans aligned)
    have hOdd:=OriginalOddTowerFirstContact.more_odds pos (small.trans_eq start) (hit.trans top)
    have jpos : j≠0 := by have:=shortcutOddCount_le j y;omega
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jpos
    obtain ⟨_,back|unpaid⟩:=OriginalOddTowerFirstContact.contact (by omega) pos
      (small.trans_eq start) (hit.trans top)
    · simp only [Nat.succ_sub_one,←start] at back
      have prev:=ih r (by omega) (by omega) back
      have odd : ¬Even (T^[n] y) := by
        rw [back,start,OriginalOddTowerFirstContact.previous r u pos,Nat.even_iff]
        have pos' : 0<3^r*u := by positivity
        omega
      have count : shortcutOddCount (n+1) y=shortcutOddCount n y+1 := by
        rw [shortcutOddCount_add];simp [shortcutOddCount,odd]
      change cost+(r+1)<shortcutOddCount (n+1) y
      omega
    · omega

#print axioms propagate
end CollatzConjecture.OriginalOddTowerContactWindow
