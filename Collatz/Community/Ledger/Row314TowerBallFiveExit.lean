-- Row314TowerBallFiveExit (part lean-bd91575f7008, piece (b) of lean-e892e238ad68).
-- For the five h = -1 tower balls (k >= 43, u > 0, g = 2^k u in a gBalls class), c = 82 + 288 (g - 1):
-- not FiveDonor, not MiddleImages, not Legacy, not LowDonors, not Image LowDonors.
import Collatz.Community.Ledger.Row314TowerBallNotFoot
import Collatz.Community.Ledger.Row314MiddleOwnOne
import Collatz.Community.Ledger.Row314RaisedFiveLower
import Collatz.Community.Ledger.Row314MiddleLegacy
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314VirtualLocalRays

namespace CollatzConjecture.Row314TowerBallFiveExit
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TowerTwoHelperEmpty (InClass)
open Row314TowerBallNotFoot (checkN soundN A0 M0 balls gBalls)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## In the coordinate `c = A0 + M0 z` -/

theorem gate_miss {g : Gate} (ok : checkN A0 M0 48 balls g = true) {z : ℕ} (cls : InClass balls z)
    (t : ℕ) : A0 + M0*z ≠ value g.form t := by
  intro eq
  apply soundN ok z cls
  rw [eq]; unfold value; exact Nat.add_mul_mod_self_left _ _ _

/-- A bare congruence `(C, S)` as a gate, to reuse `checkN`. -/
def asGate (C S : ℕ) : Gate := ⟨⟨C, S⟩, 0, false⟩

theorem ray_miss {C S : ℕ} (ok : checkN A0 M0 48 balls (asGate C S) = true) {z : ℕ}
    (cls : InClass balls z) : (A0 + M0*z) % S ≠ C % S :=
  soundN ok z cls

theorem used_ok : ∀ rs, Row314TwoFamilyIndependentOne.Used rs →
    rs.all (fun r => checkN A0 M0 48 balls r.gate) = true := by
  intro rs h
  cases h <;> decide +kernel

theorem not_five_z (z : ℕ) (cls : InClass balls z) : ¬ Row314MiddleOwnOne.FiveDonor (A0 + M0*z) := by
  rintro ⟨_, rs, used, r, mem, t, eq⟩
  exact gate_miss (List.all_eq_true.mp (used_ok rs used) r mem) cls t eq

def midRays : List (ℕ × ℕ) :=
  [(368490207538, 309237645312), (727777711666, 695784701952), (750660274738, 587068342272),
   (2669014310194, 2087354105856)]

theorem mid_ok : midRays.all (fun p => checkN A0 M0 48 balls (asGate p.1 p.2)) = true := by
  decide +kernel

theorem mid_cover (c : ℕ) (h : Row314RaisedFiveLower.MiddleImages c) :
    ∃ p ∈ midRays, c % p.2 = p.1 % p.2 := by
  cases h <;> exact ⟨(_, _), by decide +kernel, Nat.add_mul_mod_self_left _ _ _⟩

theorem not_mid_z (z : ℕ) (cls : InClass balls z) :
    ¬ Row314RaisedFiveLower.MiddleImages (A0 + M0*z) := by
  intro h
  obtain ⟨p, mem, eq⟩ := mid_cover _ h
  exact ray_miss (List.all_eq_true.mp mid_ok p mem) cls eq

theorem called_ok : ∀ f gs, Row314FootCallerCheap.Paired f gs →
    gs.all (fun g => checkN A0 M0 48 balls g) = true := by
  intro f gs h
  cases h <;> decide +kernel

theorem interior_ok : ∀ rs, Row314JointInterior.PathData rs →
    rs.all (fun r => checkN A0 M0 48 balls r.gate) = true := by
  intro rs h
  cases h <;> decide +kernel

def directRays : List (ℕ × ℕ) :=
  [(31129325362, 19327352832), (102956847922, 57982058496), (64302142258, 57982058496),
   (132185465650, 77309411328), (810292663090, 463856467968), (14296163122, 9663676416),
   (655673840434, 463856467968), (83629495090, 57982058496), (501055017778, 463856467968),
   (678889313074, 463856467968), (833508135730, 463856467968), (524270490418, 463856467968),
   (136054711090, 77309411328)]

theorem direct_ok : directRays.all (fun p => checkN A0 M0 48 balls (asGate p.1 p.2)) = true := by
  decide +kernel

theorem direct_cover (c : ℕ) (h : Row314DirectSupport.Donors c) :
    ∃ p ∈ directRays, c % p.2 = p.1 % p.2 := by
  cases h <;> exact ⟨(_, _), by decide +kernel, Nat.add_mul_mod_self_left _ _ _⟩

theorem virtual_ok : ∀ gs a d, Row314VirtualLocalRays.Used gs a d →
    gs.all (fun g => checkN A0 M0 48 balls g) = true := by
  intro gs a d h
  cases h <;> decide +kernel

theorem not_low_z (z : ℕ) (cls : InClass balls z) :
    ¬ Row314LocalizedFootprints.LowDonors (A0 + M0*z) := by
  rintro (⟨f, gs, pair, g, mem, t, _, eq⟩ | ⟨rs, pd, r, mem, eq⟩ | d | ⟨gs, a, d, used, g, mem, t, eq⟩)
  · exact gate_miss (List.all_eq_true.mp (called_ok f gs pair) g mem) cls t eq
  · exact soundN (List.all_eq_true.mp (interior_ok rs pd) r mem) z cls eq
  · obtain ⟨p, pm, eq⟩ := direct_cover _ d
    exact ray_miss (List.all_eq_true.mp direct_ok p pm) cls eq
  · exact gate_miss (List.all_eq_true.mp (virtual_ok gs a d used) g mem) cls (a + d*t) eq

/-! ## Back to `g = 2^k u` -/

private theorem class_shift (z : ℕ) (hg : InClass gBalls (2^43*(z+1))) : InClass balls z := by
  obtain ⟨x, mem, hx⟩ := hg
  have pairs : ∀ x ∈ gBalls, ∃ y ∈ balls, y.2 = x.2 ∧ y.1 < 3^y.2 ∧
      (2^43*(y.1+1)) % 3^x.2 = x.1 ∧ Nat.gcd (3^x.2) (2^43) = 1 := by decide +kernel
  obtain ⟨y, ymem, e2, ylt, ey, cop⟩ := pairs x mem
  refine ⟨y, ymem, ?_⟩
  have m1 : 2^43*(z+1) ≡ 2^43*(y.1+1) [MOD 3^x.2] := by
    unfold Nat.ModEq; rw [hx, ey]
  have m2 := Nat.ModEq.cancel_left_div_gcd (pow_pos (by decide) _) m1
  rw [cop, Nat.div_one] at m2
  have m3 : z ≡ y.1 [MOD 3^x.2] := Nat.ModEq.add_right_cancel' 1 m2
  unfold Nat.ModEq at m3
  rw [← e2] at m3
  rw [m3, Nat.mod_eq_of_lt ylt]

private theorem chart {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ∃ z, 2^k*u = 2^43*(z+1) ∧ 82 + 288*(2^k*u - 1) = A0 + M0*z := by
  have hp : 2^k*u = 2^43*(2^(k-43)*u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have pos : 0 < 2^(k-43)*u := Nat.mul_pos (pow_pos (by decide) _) hu
  obtain ⟨v, hv⟩ : ∃ v, 2^(k-43)*u = v + 1 := ⟨2^(k-43)*u - 1, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · rw [hp, hv]
  · rw [hp, hv, show (2:ℕ)^43 = 8796093022208 by norm_num]
    simp only [A0, M0]
    omega

/-- `c` is never `parent (1007 + 1728 t)`: that needs `g ≡ 1008 mod 1728`, but `64 ∣ g`. -/
theorem not_parent_1007 {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (t : ℕ) :
    82 + 288*(2^k*u - 1) ≠ Row314StratifiedPrice.parent (1007+1728*t) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [ec]
  show A0 + M0*z ≠ 82 + 288*(1007+1728*t)
  simp only [A0, M0]
  omega

theorem not_five {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314MiddleOwnOne.FiveDonor (82 + 288*(2^k*u - 1)) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg; rw [ec]
  exact not_five_z z (class_shift z hg)

theorem not_middle_images {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314RaisedFiveLower.MiddleImages (82 + 288*(2^k*u - 1)) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg; rw [ec]
  exact not_mid_z z (class_shift z hg)

theorem not_low {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (hg : InClass gBalls (2^k*u)) :
    ¬ Row314LocalizedFootprints.LowDonors (82 + 288*(2^k*u - 1)) := by
  obtain ⟨z, eg, ec⟩ := chart hk hu
  rw [eg] at hg; rw [ec]
  exact not_low_z z (class_shift z hg)

theorem not_legacy {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) :
    ¬ Row314MiddleLegacy.Legacy (82 + 288*(2^k*u - 1)) := by
  rintro ⟨t, eq, _⟩
  exact not_parent_1007 hk hu t eq

theorem not_image {k u : ℕ} (hk : 43 ≤ k) (hu : 0 < u) (S : ℕ → Prop) :
    ¬ Row314StratifiedPrice.Image S (82 + 288*(2^k*u - 1)) := by
  rintro ⟨t, eq, _⟩
  exact not_parent_1007 hk hu t eq

#print axioms not_five
#print axioms not_middle_images
#print axioms not_low
#print axioms not_legacy
#print axioms not_image
end CollatzConjecture.Row314TowerBallFiveExit
