import Collatz.Community.Ledger.Row314MiddleCell28Donor29

/-! The j=29 cell-28 donor `C z` lies in the Middle `Shield` (`Row314CarrySixShield.Shield CheapSix`)
on five explicit dyadic progressions, as a `Row314RepriceLower.DirectImages` point
(`Row314CarrySixShield.direct`). On them `cheaper_of_shield` applies. Part think-814a20172b9e. -/

namespace CollatzConjecture.Row314MiddleCell28Donor29Direct
open Row314MiddleCell28Donor29 (C)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314RepriceLower (DirectImages)

private theorem at_ray {z m z0 r0 rs a s : ℕ} (hz : z % m = z0)
    (key : ∀ k, C (z0 + m*k) = r0 + rs*(a + s*k)) (ray : ∀ t, DirectImages (r0 + rs*t)) :
    Shield (C z) := by
  have e : z = z0 + m*(z/m) := by
    have := Nat.mod_add_div z m
    rw [hz] at this
    exact this.symm
  rw [e, key]
  exact Row314CarrySixShield.direct (ray _)

theorem shield_direct (z : ℕ)
    (h : z % 32768 = 1240 ∨ z % 524288 = 131156 ∨ z % 524288 = 172436 ∨
      z % 2097152 = 38787 ∨ z % 2097152 = 1176195) : Shield (C z) := by
  rcases h with h|h|h|h|h
  · exact at_ray h (r0:=5086988434) (rs:=4831838208) (a:=69057917219182095900033242110166512)
      (s:=1824800363140073127359051977856583921) (fun k => by unfold C; ring) (fun t => .ray4 t)
  · exact at_ray h (r0:=136744552594) (rs:=77309411328) (a:=456492717378890799202787181916583809)
      (s:=1824800363140073127359051977856583921) (fun k => by unfold C; ring) (fun t => .ray9 t)
  · exact at_ray h (r0:=154156157074) (rs:=77309411328) (a:=600169015502102123317360976559832909)
      (s:=1824800363140073127359051977856583921) (fun k => by unfold C; ring) (fun t => .ray10 t)
  · exact at_ray h (r0:=357017716882) (rs:=309237645312) (a:=33749899418954126659108454651855035)
      (s:=1824800363140073127359051977856583921) (fun k => by unfold C; ring) (fun t => .ray15 t)
  · exact at_ray h (r0:=498764220562) (rs:=309237645312) (a:=1023445701839772596490195849380468604)
      (s:=1824800363140073127359051977856583921) (fun k => by unfold C; ring) (fun t => .ray16 t)

/-- On these progressions the donor is strictly cheaper than any positively priced caller. -/
theorem cheaper (z : ℕ)
    (h : z % 32768 = 1240 ∨ z % 524288 = 131156 ∨ z % 524288 = 172436 ∨
      z % 2097152 = 38787 ∨ z % 2097152 = 1176195)
    (pos : 0 < Row314MiddleRaise.price Row314MiddleCell28Donor29.E (Row314MiddleCell28Donor29.B z)) :
    Row314MiddleRaise.price Row314MiddleCell28Donor29.E (C z) * C z <
      Row314MiddleRaise.price Row314MiddleCell28Donor29.E (Row314MiddleCell28Donor29.B z) *
        Row314MiddleCell28Donor29.B z :=
  Row314MiddleCell28Donor29.cheaper_of_shield (shield_direct z h) pos

#print axioms shield_direct
#print axioms cheaper
end CollatzConjecture.Row314MiddleCell28Donor29Direct
