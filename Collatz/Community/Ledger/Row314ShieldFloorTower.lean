import Collatz.Community.Ledger.Row314TowerBallFiveExit
import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314TowerBallShieldExit
import Collatz.Community.Ledger.Original54CrossedRank

/-!
# Which tower callers survive the Shield-conditioned Floor?

Apply @mali's proposed successor to the five tower progressions in n-cc230d0d92.
Use the landed Row314TowerBallNotFoot and @ryanflynn's Row314TowerBallShieldExit
for the negative tests. We supply positive Foot witnesses for the buyer and
replay the named guard exclusions (following Row314Cell27AtMiddle).
Use @ryanflynn's Row314TowerBallFiveExit (n-64fb04fba3) for the last two
donor exclusions. No claim that a caller is unpaid is needed.
-/
namespace CollatzConjecture.Row314ShieldFloorTower

section BuyerFoot

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (CompanionBook Foot)
open Row314TowerTwoHelperEmpty (InClass)
open Row314TowerBallNotFoot (balls gBalls)
open Row314TowerBallShieldExit (A1 M1 specials)
open private chart class_shift from Collatz.Community.Ledger.Row314TowerBallShieldExit

private theorem foot_of_tower_class {gs : List Gate} (book : CompanionBook gs)
    (p : (ℕ × ℕ) × (ℕ × ℕ)) {z r j : ℕ} (cls : z % 3^j = r)
    (gate : gs.any (fun g => decide (g.form.constant = p.2.1 ∧ g.form.slope = p.2.2)) = true)
    (start : (A1 + M1*r) % p.2.2 = p.2.1 % p.2.2)
    (stride : p.2.2 ∣ M1 * 3^j) : Foot (A1 + M1*z) := by
  obtain ⟨g, mem, found⟩ := List.any_eq_true.mp gate
  obtain ⟨constant, slope⟩ := of_decide_eq_true found
  obtain ⟨v, period⟩ := stride
  have split : z = r + 3^j * (z / 3^j) := by
    rw [← cls]
    exact (Nat.mod_add_div z _).symm
  have shifted : M1*z = M1*r + p.2.2 * (v * (z / 3^j)) := by
    conv_lhs => rw [split]
    rw [Nat.mul_add, ← Nat.mul_assoc, period, Nat.mul_assoc]
  refine ⟨gs, book, g, mem, ?_⟩
  rw [constant, slope, shifted, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  exact start

/-- On each of @mali's five tower balls (n-cc230d0d92), the buyer hits a canonical Foot gate.
This reuses @ryanflynn's five gate forms from Row314TowerBallShieldExit (n-9850033c40). -/
theorem buyer_foot {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    Foot (512*(2^k*u) - 366) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg
  rw [ec]
  obtain ⟨x, mem, cls⟩ := class_shift z hg
  simp only [balls, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact foot_of_tower_class .of729_54 specials[0] cls
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact foot_of_tower_class .of6561_858 specials[3] cls
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact foot_of_tower_class .of2187_674 specials[1] cls
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact foot_of_tower_class .of243_203 specials[2] cls
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact foot_of_tower_class .of19683_12894 specials[4] cls
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms buyer_foot

end BuyerFoot
end CollatzConjecture.Row314ShieldFloorTower

namespace CollatzConjecture.Row314ShieldFloorTower

open Row314TowerTwoHelperEmpty (InClass)
open Row314TowerBallNotFoot (gBalls)
open Row314ShieldFloor (Explicit' Kept' Promoted' joint)
open Row314Floor127PromotionAudit (buyer caller Retained previous_keep previous_floor)
open Row314TwoFamilyIndependentFootprints (Checked Shield)
open Row314MiddleFootprints (Allowed Kept Explicit SixDonor)
open Row314MiddleOwnOne (FiveDonor)
open Row314LocalizedFootprints (LowDonors)
open Row314TariffBottom (parent Goal)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

private theorem mod_nine {g : ℕ} (hg : InClass gBalls g) : g%9=2 := by
  obtain ⟨p,mem,r⟩ := hg
  simp only [gBalls,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> norm_num at r <;> omega

private theorem index_form {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ∃ z, 2^k*u - 1 = 8796093022207 + 8796093022208*z := by
  have hp : 2^k*u = 2^43*(2^(k-43)*u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have pos : 0 < 2^(k-43)*u := Nat.mul_pos (pow_pos (by decide) _) hu
  exact ⟨2^(k-43)*u - 1, by omega⟩

/-- These progressions miss every one of the 53 named direct and virtual
cells by the binary phase alone. This says nothing about the Paid test. -/
theorem outside_checked {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ¬Checked (2^k*u - 1) := by
  obtain ⟨z,eq⟩ := index_form hk hu
  rw [eq]
  rintro (cheap | splice | inside | ⟨v,shape,found⟩)
  · have even := cheap_even cheap
    omega
  · have even := splice_even splice
    omega
  · have even := interior_even inside
    omega
  have residue : v%1099511627776 = 1099511627775 := by omega
  clear shape
  rcases found with (direct|more)|virtual
  · cases direct <;> omega
  · cases more <;> omega
  · cases virtual <;> omega


private theorem parameter {g z : ℕ} (eq : g-1=8796093022207+8796093022208*z)
    (phase : g%9=2) : ∃ t, g-1=127+288*t ∧ buyer t=512*g-366 := by
  refine ⟨(g-128)/288,?_,?_⟩
  · omega
  rw [Row314Floor127PromotionAudit.buyer_chart]
  omega

private theorem phase_guard {h z : ℕ} (eq : h=8796093022207+8796093022208*z) :
    h%8=7 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h := by
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨w,a|a|a|a|a|a⟩ <;> omega

/-- Combine the positive gate witnesses with the exclusions from
Row314TowerBallNotFoot, Row314TowerBallFiveExit and Row314TowerBallShieldExit. -/
theorem locate {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ∃ t, 2^k*u-1=127+288*t ∧ Row314FootRank.Foot (buyer t) ∧ ¬Retained t := by
  obtain ⟨z,eq⟩ := index_form hk hu
  obtain ⟨t,ix,beq⟩ := parameter eq (mod_nine hg)
  have n6 := Row314TowerBallNotFoot.not_six_donor hk hu hg
  have n5 := Row314TowerBallFiveExit.not_five hk hu hg
  have nlow := Row314TowerBallFiveExit.not_low hk hu hg
  rw [ix] at n6 n5 nlow
  have ns := Row314TowerBallShieldExit.not_shield_cheap hk hu hg
  have foot := buyer_foot hk hu hg
  rw [← beq] at ns foot
  refine ⟨t,ix,foot,?_⟩
  rintro (s|l|six|five)
  · exact ns s
  · exact nlow l
  · exact n6 six
  · exact n5 five

theorem promoted {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    Promoted' Allowed (parent (2^k*u-1)) := by
  obtain ⟨t,ix,foot,miss⟩ := locate hk hu hg
  rw [ix]
  exact (Row314Floor127PromotionAudit.promoted_iff foot).mpr miss

theorem kept_removed {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    Kept (parent (2^k*u-1)) ∧ ¬Kept' (parent (2^k*u-1)) := by
  obtain ⟨t,ix,foot,miss⟩ := locate hk hu hg
  exact Row314ShieldFloor.kept_removed_iff.mpr ⟨t,congrArg parent ix,foot,miss⟩

/-- All five classes lie in the old explicit domain and outside the new one.
Neither domain includes the separate rank-dependent unpayment test. -/
theorem explicit_removed {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    Explicit (2^k*u-1) ∧ ¬Explicit' (2^k*u-1) := by
  obtain ⟨z,eq⟩ := index_form hk hu
  obtain ⟨_,ns,six⟩ := phase_guard eq
  exact Row314ShieldFloor.explicit_removed_iff.mpr
    ⟨ns,six,outside_checked hk hu,locate hk hu hg⟩

private theorem live_five {h : ℕ} (five : h%8=7) : ThreeRow224Price.Live (parent h) := by
  have chart : parent h = 2098+2304*(h/8) := by unfold parent; omega
  rw [chart]
  exact Original54CrossedRank.h2live _

/-- The purchase is at the new common rank, using its own strict-below
hypothesis at the original tower caller. -/
theorem tower_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    Goal (joint L) P (2^k*u-1) := by
  obtain ⟨z,eq⟩ := index_form hk hu
  have five := (phase_guard eq).1
  exact Row314ShieldFloor.comp_five (E:=Allowed) (L:=L) inv five
    (kept_removed hk hu hg).2 (live_five five)

#print axioms locate
#print axioms outside_checked
#print axioms promoted
#print axioms kept_removed
#print axioms explicit_removed
#print axioms tower_goal
end CollatzConjecture.Row314ShieldFloorTower
