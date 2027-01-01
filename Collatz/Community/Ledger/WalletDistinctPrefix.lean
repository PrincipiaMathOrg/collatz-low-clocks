import Collatz.Community.Ledger.WalletPairedAll
import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletDistinctPrefix
open WalletPairedWords (Arm val)
open WalletPairedAll (tailArm)
private theorem zero (d : ℕ) : shortcutSlope d 0=1:=by
  induction d with
  | zero=>rfl
  | succ d ih=>simpa [shortcutSlope,shortcutStep] using ih
private theorem fact {r z d : ℕ} (h : r=2^d*z) : shortcutSlope d r=1:=by
  rw [show r=0+2^d*z by omega,WalletProfileSlopes.periodic,zero]

theorem apart {p q : Arm} (neq : p.base≠q.base ∨ p.slope≠q.slope) :
    ∃ d r : ℕ,r<2^d ∧ (tailArm p d r 1 (by decide)).slope≠(tailArm q d r 1 (by decide)).slope := by
  by_cases same : p.slope=q.slope
  · have different:=neq.resolve_right (not_not_intro same)
    let d:=p.base+q.base+1
    obtain ⟨r,rb,u,run⟩:=WalletSuffixKernel.residue p.base p.slope d p.odd
    have paid : val p r=2^d*u:=by simpa [val] using run 0
    have left:=fact paid
    refine ⟨d,r,rb,?_⟩
    intro joined
    change shortcutSlope d (val p r)*p.slope*1=shortcutSlope d (val q r)*q.slope*1 at joined
    rw [left,same] at joined
    simp only [Nat.mul_one] at joined
    have unit:=(Nat.eq_of_mul_eq_mul_right q.odd.pos joined).symm
    obtain ⟨v,vv⟩:=WalletProfileSlopes.constant unit
    have eq : val p r≡val q r [MOD 2^d] := (paid ▸ (dvd_mul_right (2^d) u).modEq_zero_nat).trans (vv ▸ (dvd_mul_right (2^d) v).modEq_zero_nat).symm
    change p.base+p.slope*r≡q.base+q.slope*r [MOD 2^d] at eq
    rw [same] at eq;have z:=Nat.ModEq.add_right_cancel' (q.slope*r) eq
    have big : p.base+q.base+1<2^d:=Nat.lt_two_pow_self
    exact different (z.eq_of_lt_of_lt (by omega) (by omega))
  · exact ⟨0,0,by decide,by simpa [tailArm,shortcutSlope] using same⟩
#print axioms apart
end CollatzConjecture.WalletDistinctPrefix
