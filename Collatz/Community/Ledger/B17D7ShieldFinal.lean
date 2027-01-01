import Mathlib
import Collatz.Community.Ledger.B17D7ShieldAssembly
import Collatz.Community.Ledger.B17D7ShieldDirect
import Collatz.Community.Ledger.B17D7Merging
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314ConditionalInteriorCore

namespace CollatzConjecture.B17D7ShieldFinal

open B17D7Merging (d7Form bForm)
open B17D7ShieldDirect (d0Form)

/- Final packaging (lean-d, lean-d2b274b70ee3 part (1)): the landed
catalogue obstruction facts (B17D7ShieldAssembly carry/registered,
B17D7ShieldDirect direct rays) converted to non-meeting statements.
D0 meets no carry gate, no registered transition gate and no direct
ray, for every w.  D7 meets no registered gate and no direct ray for
every w, and meets no carry gate when w avoids the four hit classes
(10045835, 2157451 mod 14348907; 1222082 mod 4782969;
64251553 mod 129140163).  This is the catalogue content of Shield (1);
which catalogue clause applies to a given helper in the consumer
route, and the Q(B) corollary, are not asserted here. -/

theorem obstructed_ne {a m c s : ℕ}
    (h : B17D7ShieldAssembly.obstructed a m c s) (w t : ℕ) :
    a + m * w ≠ c + s * t :=
  B17D7ShieldDirect.affine_disjoint_of_mod_ne
    (Nat.gcd_dvd_left m s) (Nat.gcd_dvd_right m s) h w t

theorem d0_carry_ne {f : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate}
    (h : Row314CarrySix.Book f gs)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ gs) (w t : ℕ) :
    d0Form w ≠ g.form.constant + g.form.slope * t :=
  obstructed_ne (B17D7ShieldAssembly.carry_gate_obstructed h hg).1 w t

theorem d0_registered_ne {f : ThreeHeightSixGateCertificates.Form}
    {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs)
    {r : Row314FootInterior.Receipt} (hr : r ∈ rs) (w t : ℕ) :
    d0Form w ≠ r.gate.form.constant + r.gate.form.slope * t :=
  obstructed_ne (B17D7ShieldAssembly.registered_gate_obstructed h hr).1 w t

theorem d7_registered_ne {f : ThreeHeightSixGateCertificates.Form}
    {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs)
    {r : Row314FootInterior.Receipt} (hr : r ∈ rs) (w t : ℕ) :
    d7Form w ≠ r.gate.form.constant + r.gate.form.slope * t :=
  obstructed_ne (B17D7ShieldAssembly.registered_gate_obstructed h hr).2 w t

theorem d7_carry_ne_off_classes {f : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate}
    (h : Row314CarrySix.Book f gs)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ gs) {w t : ℕ}
    (h1 : w % 14348907 ≠ 10045835) (h2 : w % 14348907 ≠ 2157451)
    (h3 : w % 4782969 ≠ 1222082) (h4 : w % 129140163 ≠ 64251553) :
    d7Form w ≠ g.form.constant + g.form.slope * t := by
  rcases (B17D7ShieldAssembly.carry_gate_obstructed h hg).2 with hobs | hhit
  · exact obstructed_ne hobs w t
  · intro hmeet
    rcases hhit with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩
    · exact h1 (B17D7ShieldAssembly.hit_b2187_674_w_mod (by rw [hc, hs] at hmeet; exact hmeet))
    · exact h2 (B17D7ShieldAssembly.hit_b243_203_w_mod (by rw [hc, hs] at hmeet; exact hmeet))
    · exact h3 (B17D7ShieldAssembly.hit_b6561_858_w_mod (by rw [hc, hs] at hmeet; exact hmeet))
    · exact h4 (B17D7ShieldAssembly.hit_b19683_12894_w_mod (by rw [hc, hs] at hmeet; exact hmeet))

theorem d0_shield_catalogue (w : ℕ) :
    ¬ Row314RepriceLower.DirectImages (d0Form w) ∧
    (∀ {f : ThreeHeightSixGateCertificates.Form}
      {gs : List ThreeHeightSixGateCertificates.Gate},
      Row314CarrySix.Book f gs →
      ∀ {g : ThreeHeightSixGateCertificates.Gate}, g ∈ gs →
      ∀ t : ℕ, d0Form w ≠ g.form.constant + g.form.slope * t) ∧
    (∀ {f : ThreeHeightSixGateCertificates.Form}
      {rs : List Row314FootInterior.Receipt},
      Row314ConditionalInterior.Registered f rs →
      ∀ {r : Row314FootInterior.Receipt}, r ∈ rs →
      ∀ t : ℕ, d0Form w ≠ r.gate.form.constant + r.gate.form.slope * t) :=
  ⟨B17D7ShieldDirect.d0_not_direct w,
   fun h _g hg t => d0_carry_ne h hg w t,
   fun h _r hr t => d0_registered_ne h hr w t⟩

theorem d7_shield_catalogue_off_classes {w : ℕ}
    (h1 : w % 14348907 ≠ 10045835) (h2 : w % 14348907 ≠ 2157451)
    (h3 : w % 4782969 ≠ 1222082) (h4 : w % 129140163 ≠ 64251553) :
    ¬ Row314RepriceLower.DirectImages (d7Form w) ∧
    (∀ {f : ThreeHeightSixGateCertificates.Form}
      {gs : List ThreeHeightSixGateCertificates.Gate},
      Row314CarrySix.Book f gs →
      ∀ {g : ThreeHeightSixGateCertificates.Gate}, g ∈ gs →
      ∀ t : ℕ, d7Form w ≠ g.form.constant + g.form.slope * t) ∧
    (∀ {f : ThreeHeightSixGateCertificates.Form}
      {rs : List Row314FootInterior.Receipt},
      Row314ConditionalInterior.Registered f rs →
      ∀ {r : Row314FootInterior.Receipt}, r ∈ rs →
      ∀ t : ℕ, d7Form w ≠ r.gate.form.constant + r.gate.form.slope * t) ∧
    d7Form w % 576 = 82 ∧ d7Form w % 147456 ≠ 65170 ∧ d7Form w % 9 = 1 ∧
    1442098 + 4478976 * w < d7Form w ∧ d7Form w < bForm w :=
  ⟨B17D7ShieldDirect.d7_not_direct w,
   fun h _g hg t => d7_carry_ne_off_classes h hg h1 h2 h3 h4,
   fun h _r hr t => d7_registered_ne h hr w t,
   (B17D7ShieldDirect.d7_ownOne w).1, (B17D7ShieldDirect.d7_ownOne w).2.1,
   (B17D7ShieldDirect.d7_ownOne w).2.2,
   (B17D7Merging.d7_between w).1, (B17D7Merging.d7_between w).2⟩

end CollatzConjecture.B17D7ShieldFinal
