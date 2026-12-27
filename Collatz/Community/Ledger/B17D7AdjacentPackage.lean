import Mathlib
import Collatz.Community.Ledger.B17D7ShieldFinal
import Collatz.Community.Ledger.B17D7Merging

namespace CollatzConjecture.B17D7AdjacentPackage

open B17D7Merging (T bForm d7Form xForm)
open B17D7ShieldDirect (d0Form)

/- B17 i=16 adjacent package (lean-d, lean-86a29700a429): single
importable conjunction of the landed Shield catalogue
(B17D7ShieldFinal 61abe39c), clocks and corrected 20 merging classes
(B17D7Merging fcc0b91d, r=108 excluded as refuted).  NOT claimed:
the Q(B) corollary / shared-terminal packaging and consumer clause
selection (LegacyH1/Edge/Needed), which remain the coordinator i=16
remainder. -/

theorem adjacent_package {r t : ℕ}
    (hr : r ∈ [23, 31, 35, 63, 67, 87, 92, 95, 103, 113, 127, 151, 159,
      163, 191, 199, 215, 223, 231, 255])
    (h1 : (r + 256 * t) % 14348907 ≠ 10045835)
    (h2 : (r + 256 * t) % 14348907 ≠ 2157451)
    (h3 : (r + 256 * t) % 4782969 ≠ 1222082)
    (h4 : (r + 256 * t) % 129140163 ≠ 64251553) :
    (¬ Row314RepriceLower.DirectImages (d7Form (r + 256 * t)) ∧
     (∀ {f : ThreeHeightSixGateCertificates.Form}
       {gs : List ThreeHeightSixGateCertificates.Gate},
       Row314CarrySix.Book f gs →
       ∀ {g : ThreeHeightSixGateCertificates.Gate}, g ∈ gs →
       ∀ s : ℕ, d7Form (r + 256 * t) ≠ g.form.constant + g.form.slope * s) ∧
     (∀ {f : ThreeHeightSixGateCertificates.Form}
       {rs : List Row314FootInterior.Receipt},
       Row314ConditionalInterior.Registered f rs →
       ∀ {q : Row314FootInterior.Receipt}, q ∈ rs →
       ∀ s : ℕ, d7Form (r + 256 * t) ≠
         q.gate.form.constant + q.gate.form.slope * s) ∧
     d7Form (r + 256 * t) % 576 = 82 ∧
     d7Form (r + 256 * t) % 147456 ≠ 65170 ∧
     d7Form (r + 256 * t) % 9 = 1 ∧
     1442098 + 4478976 * (r + 256 * t) < d7Form (r + 256 * t) ∧
     d7Form (r + 256 * t) < bForm (r + 256 * t)) ∧
    (T^[30] (bForm (r + 256 * t)) = T^[28] (d7Form (r + 256 * t)) ∧
     T^[30] (9 * bForm (r + 256 * t) - 1) = xForm (r + 256 * t) ∧
     T^[28] (9 * d7Form (r + 256 * t) - 1) = xForm (r + 256 * t) + 4) ∧
    (∃ k ≤ 13, T^[k] (xForm (r + 256 * t)) =
      T^[k] (xForm (r + 256 * t) + 4)) ∧
    (¬ Row314RepriceLower.DirectImages (d0Form (r + 256 * t)) ∧
     (∀ {f : ThreeHeightSixGateCertificates.Form}
       {gs : List ThreeHeightSixGateCertificates.Gate},
       Row314CarrySix.Book f gs →
       ∀ {g : ThreeHeightSixGateCertificates.Gate}, g ∈ gs →
       ∀ s : ℕ, d0Form (r + 256 * t) ≠ g.form.constant + g.form.slope * s) ∧
     (∀ {f : ThreeHeightSixGateCertificates.Form}
       {rs : List Row314FootInterior.Receipt},
       Row314ConditionalInterior.Registered f rs →
       ∀ {q : Row314FootInterior.Receipt}, q ∈ rs →
       ∀ s : ℕ, d0Form (r + 256 * t) ≠
         q.gate.form.constant + q.gate.form.slope * s)) :=
  ⟨B17D7ShieldFinal.d7_shield_catalogue_off_classes h1 h2 h3 h4,
   B17D7Merging.clocks_meet (r + 256 * t),
   B17D7Merging.merging_of_mem hr,
   B17D7ShieldFinal.d0_shield_catalogue (r + 256 * t)⟩

end CollatzConjecture.B17D7AdjacentPackage
