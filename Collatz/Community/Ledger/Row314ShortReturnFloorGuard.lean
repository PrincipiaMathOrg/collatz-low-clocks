import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314IndependentFloorReturn

/-! # Retained Floor guards on the widened 1872-step return chart (part lean-e050f692ff6d)

The 1872-step repeated return (n-223ebcd518) acts on the companion-five index `t` of
`h = 7 + 8t` (caller `parent h = 2098 + 2304 t`). Its input chart is
`t = sourcePhase + period * v`, with `period = 2^1888` and
`sourcePhase = s_78 = 15222046 * (59049 - 2^24)⁻¹ mod 2^1888`. They are stated here as
literals, so this file does not depend on the unpublished `Row314RepeatedReturnShort`; there,
`sourcePhase` and `period` should be these same numbers.

On the extension `v = 8580 + 19683 z` every guard of `Row314ShieldFloor.Explicit'` holds:

* The caller `2098 + 2304 t` lies on the registered interior receipt `b41472_29874`, ray
  `(252655199794, 92876046336)`. Hence it is in `LowDonors`, so it is `Keep`, it is in
  `Floor'`, and it is not `Promoted'`; that is, it is `Kept'`.
* `h % 32768 = 10103 ≠ 20871`, and `h` lies in no `Row314CompSixCuts.Six` class.
* `h` is odd, so `Cheap`, `Splice` and the even `Interior` tests fail. The odd clause (the cone
  catalogues `StratDirectPlus.Cells` and `VirtualLocalRays.Cells` on `t`) is excluded by CRT.

Everything depends only on `t mod 2^100 * 3^9`. `explicit_of` proves it for the whole residue
class, and `explicit` specializes it to the chart. -/

namespace CollatzConjecture.Row314ShortReturnFloorGuard
open Row314TariffBottom (parent)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Checked)
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

/-- `s_78`, the source phase of the 1872-step return. -/
def sourcePhase : ℕ := 3176850742516067312926425542068631589794423232278335749543202587628407404889651805072320613420694008735772147918902703705526896932258571396956599962950767682671243476854664792515331853869814788591420630004068319347838833473374305788005774615005437072075958545931657304590050887535291756082739922780257830227414553547528529643940956258707435890315004886056706444717440133974341514481791940365274696503988656202593714910461164222667112995979941080571151142551087438700655520167723164423269817842636147257116778838726648966355180105677515955892351126074713465382526235886
/-- The period `2^(24*78+16)` of the 1872-step return chart. -/
def period : ℕ := 2^1888

/-- The residue of the whole chart `v = 8580 + 19683 z` modulo `2^100 * 3^9`. -/
def R : ℕ := 2131382504569671955746941662115054

private theorem donor {t : ℕ} (ht : t % 24951166764292239309659609191415808 = R) : LowDonors (2098+2304*t) := by
  let r : Row314FootInterior.Receipt := ⟨⟨⟨252655199794,92876046336⟩,19,false⟩,none⟩
  refine Or.inr (Or.inl ⟨_, Row314JointInterior.PathData.b41472_29874Path, r,
    by simp [Row314JointInterior.b41472_29874, r], ?_⟩)
  simp only [r]
  unfold R at ht
  omega

theorem kept {t : ℕ} (ht : t % 24951166764292239309659609191415808 = R) : Row314ShieldFloor.Kept' (2098+2304*t) := by
  have d := donor ht
  exact ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (Or.inl (Or.inl d)),
    fun p => p.2.2.2.1 (Or.inl d)⟩

set_option maxHeartbeats 0 in
private theorem unchecked {t : ℕ} (ht : t % 24951166764292239309659609191415808 = R) : ¬Checked (7+8*t) := by
  unfold R at ht
  intro hit
  rcases hit with ⟨s,e⟩ | ⟨s,e⟩ | middle | ⟨s,e,(direct | more) | virtual⟩
  · repeat' first | cases e | omega
  · repeat' first | cases e | omega
  · rcases middle with a|a|a
    · unfold Row314JointInterior.Part0 at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 at a
      omega
  · cases direct <;> omega
  · cases more <;> omega
  · cases virtual <;> omega

/-- Every `t ≡ R (mod 2^100 * 3^9)` passes all retained Floor guards. -/
theorem explicit_of {t : ℕ} (ht : t % 24951166764292239309659609191415808 = R) : Row314ShieldFloor.Explicit' (7+8*t) := by
  have e : parent (7+8*t) = 2098+2304*t := by unfold parent; omega
  refine ⟨Or.inr ⟨by omega, ?_⟩, ?_, ?_, unchecked ht⟩
  · rw [e]; exact kept ht
  · unfold R at ht; omega
  · rintro ⟨s,tr⟩
    unfold R at ht
    rcases tr with q|q|q|q|q|q <;> omega

theorem chart_residue (z : ℕ) :
    (sourcePhase+period*(8580+19683*z)) % 24951166764292239309659609191415808 = R := by
  rw [show sourcePhase+period*(8580+19683*z) =
      (sourcePhase+period*8580) + 24951166764292239309659609191415808*(2^1788*z) by unfold period; ring,
    Nat.add_mul_mod_self_left]
  decide +kernel

/-- The retained Floor guards hold on the whole widened 1872-step chart `v = 8580 + 19683 z`. -/
theorem explicit (z : ℕ) :
    Row314ShieldFloor.Explicit' (7+8*(sourcePhase+period*(8580+19683*z))) :=
  explicit_of (chart_residue z)

#print axioms explicit_of
#print axioms explicit
end CollatzConjecture.Row314ShortReturnFloorGuard
