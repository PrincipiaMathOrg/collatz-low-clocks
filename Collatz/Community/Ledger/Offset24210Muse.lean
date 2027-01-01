import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314SeedContraction
import Collatz.Community.Ledger.Row314CompSixCuts
import Collatz.Community.Ledger.Row314OwnTwoLift
import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314JointPrice
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Offset24210Muse

/-- The offset-24210 owner class (n-1af908ed22): `h = 32815+884736*t`,
`C = parent h = 9450802+254803968*t`, `c = 16801426+452984832*t`. -/
def hh (t : ℕ) : ℕ := 32815+884736*t
def CC (t : ℕ) : ℕ := 9450802+254803968*t
def cc (t : ℕ) : ℕ := 16801426+452984832*t

set_option maxHeartbeats 0 in
/-- `46+162h` is never divisible by `64` and `56+216h` never by `128` on this
class, and `v2(3C-278)=7` exactly, so `2^22 ∤ 4^(g+11)*w` closes the third
guard clause. -/
theorem guard_hh (t : ℕ) : Row314CommonRank.Guard (hh t) := by
  rintro (own|comp|⟨g,w,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*(hh t) at own
    obtain ⟨k,hk⟩ := own
    unfold hh at hk
    omega
  · change (128 : ℕ) ∣ 56+216*(hh t) at comp
    obtain ⟨k,hk⟩ := comp
    unfold hh at hk
    omega
  · have dvd : (4194304 : ℕ) ∣ 4^(g+11)*w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ)^11 ∣ 4^(g+11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z,hz⟩ := dvd
    rw [hz] at eq
    unfold Row314SeedContraction.parent hh at eq
    omega

/-- Each of the six `Row314CompSixCuts.Six` forms is residue-incompatible
with `hh t` (already `47 mod 512` kills the first three). -/
theorem not_six (t : ℕ) : ¬Row314CompSixCuts.Six (hh t) := by
  rintro ⟨s,e⟩
  unfold hh at e
  rcases e with e|e|e|e|e|e <;> omega

theorem hh_residues (t : ℕ) : (hh t)%8 = 7 ∧ (hh t)%32768 = 47 := by
  unfold hh
  omega

/-- `c % 576 = 82` and `c % 147456 = 138898 ≠ 65170` on the whole class. -/
theorem own_one_cc (t : ℕ) : Row314OwnTwoLift.OwnOne (cc t) := by
  unfold Row314OwnTwoLift.OwnOne cc
  omega

/-- `Keep` at `C` reduces to `Foot C ∨ LowDonors C`: the two image clauses
would force `h ≡ 127 (mod 288)` resp. `h ≡ 1007 (mod 1728)`, but
`h ≡ 271 (mod 288)` and `h ≡ 1711 (mod 1728)` on this class, and the donor
predicate `Donors` is `False`. -/
theorem keep_iff_cc (t : ℕ) :
    Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (CC t) ↔
    Row314FootRank.Foot (CC t) ∨ Row314LocalizedFootprints.LowDonors (CC t) := by
  constructor
  · intro hit
    unfold Row314StratifiedPrice.Keep Row314JointPrice.Keep at hit
    rcases hit with base|⟨s,hs,_⟩|⟨s,hs,_⟩
    · unfold Row314JointPrice.Base at base
      rcases base with foot|extra
      · exact Or.inl foot
      · unfold Row314StratifiedPrice.Extra at extra
        rcases extra with low|none
        · exact Or.inr low
        · exact False.elim none
    · unfold CC Row314JointPrice.parent at hs
      omega
    · unfold CC Row314JointPrice.parent at hs
      omega
  · rintro (foot|low)
    · exact Or.inl (Or.inl foot)
    · exact Or.inl (Or.inr (Or.inl low))

/-- The five offset-24210 owner-class reductions of n-1af908ed22. This does
not decide `Mark c`: the remaining conditions (not Paid, not Extra,
terminal, stock order) stay open. -/
theorem reductions (t : ℕ) :
    Row314CommonRank.Guard (hh t) ∧ ¬Row314CompSixCuts.Six (hh t) ∧
    (hh t)%8 = 7 ∧ (hh t)%32768 = 47 ∧ Row314OwnTwoLift.OwnOne (cc t) ∧
    (Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (CC t) ↔
     Row314FootRank.Foot (CC t) ∨ Row314LocalizedFootprints.LowDonors (CC t)) :=
  ⟨guard_hh t, not_six t, (hh_residues t).1, (hh_residues t).2, own_one_cc t,
    keep_iff_cc t⟩

#print axioms reductions

end CollatzConjecture.Offset24210Muse
