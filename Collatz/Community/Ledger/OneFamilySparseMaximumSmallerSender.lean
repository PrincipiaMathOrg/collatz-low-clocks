import Collatz.Community.Ledger.OneFamilySparseMaximumIssuersCatalogue
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice


namespace CollatzConjecture.OneFamilySparseMaximumSmallerSender
open Function OneFamilyChainEndToEnd TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilySparseMaximumIssuers
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

private theorem absent {B : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) (pos : 0<B) (dead : ¬ S B) : Q P B := by
  have wallet : rank Nat.size paperRequests 196609 B=9*196609*B :=
    if_neg (show ¬ sparse Nat.size paperRequests B = true from dead)
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (by rw [wallet]; omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<9*B-1 by omega) (by rw [wallet]; omega)
  exact lo.trans hi.symm

/-- Either of the two physical ports may be reached by any smaller positive sender. -/
theorem original18717_of_smaller (u x h k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*u))
    (pos : 0<x) (small : x<(113994523+107495424*u))
    (hit : shortcutStep^[h] (113994523+107495424*u)=shortcutStep^[k] x ∨
            shortcutStep^[h] (2191166228+2066242608*u)=shortcutStep^[k] x) : Q P (22412235390346+21134460321792*u) := by
  by_cases live : S (22412235390346+21134460321792*u)
  · have paid : P x ↔ P 1 :=
      OriginalSparseSourceWallet.label_of_sourceWallet inv live below pos
        (OriginalSparseSharpSourcePrice.sourceWallet_of_affine_fee (by omega))
    rcases hit with src | high
    · exact (comparison18717 OneFamilySparseMaximumIssuersCatalogue.catalogue u inv below).mpr
        ((move inv src).trans paid)
    · change P (22412235390346+21134460321792*u) ↔ P (9*(22412235390346+21134460321792*u)-1)
      rw [show 9*(22412235390346+21134460321792*u)-1=(201710118513113+190210142896128*u) by omega]
      have low : P (22412235390346+21134460321792*u) ↔ P 1 :=
        (move inv ((row 22412235390346 21134460321792 24 324617219 306110016 u (by decide) (by decide +kernel)).trans (row 96182879 90699264 3 324617219 306110016 u (by decide) (by decide +kernel)).symm)).trans
            (price inv below (by omega) (by omega))
      have physical : P (201710118513113+190210142896128*u) ↔ P (2191166228+2066242608*u) :=
        move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 u (by decide) (by decide +kernel)).trans (row 2191166228 2066242608 0 2191166228 2066242608 u (by decide) (by decide +kernel)).symm)
      exact low.trans ((physical.trans (move inv high)).trans paid).symm
  · exact absent inv below (by omega) live
#print axioms original18717_of_smaller

/-- Either of the two physical ports may be reached by any smaller positive sender. -/
theorem original18808_of_smaller (u x h k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*u))
    (pos : 0<x) (small : x<(1661904667+1289945088*u))
    (hit : shortcutStep^[h] (1661904667+1289945088*u)=shortcutStep^[k] x ∨
            shortcutStep^[h] (31944599201+24794911296*u)=shortcutStep^[k] x) : Q P (326743752981898+253613523861504*u) := by
  by_cases live : S (326743752981898+253613523861504*u)
  · have paid : P x ↔ P 1 :=
      OriginalSparseSourceWallet.label_of_sourceWallet inv live below pos
        (OriginalSparseSharpSourcePrice.sourceWallet_of_affine_fee (by omega))
    rcases hit with src | high
    · exact (comparison18808 OneFamilySparseMaximumIssuersCatalogue.catalogue u inv below).mpr
        ((move inv src).trans paid)
    · change P (326743752981898+253613523861504*u) ↔ P (9*(326743752981898+253613523861504*u)-1)
      rw [show 9*(326743752981898+253613523861504*u)-1=(2940693776837081+2282521714753536*u) by omega]
      have low : P (326743752981898+253613523861504*u) ↔ P 1 :=
        (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 u (by decide) (by decide +kernel)).trans (row 1402232063 1088391168 3 4732533215 3673320192 u (by decide) (by decide +kernel)).symm)).trans
            (price inv below (by omega) (by omega))
      have physical : P (2940693776837081+2282521714753536*u) ↔ P (31944599201+24794911296*u) :=
        move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 u (by decide) (by decide +kernel)).trans (row 31944599201 24794911296 0 31944599201 24794911296 u (by decide) (by decide +kernel)).symm)
      exact low.trans ((physical.trans (move inv high)).trans paid).symm
  · exact absent inv below (by omega) live
#print axioms original18808_of_smaller

theorem row18717_2030 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*(2030+134217728*j))) : Q P (22412235390346+21134460321792*(2030+134217728*j)) := by
  apply original18717_of_smaller (2030+134217728*j) (112163902399+7412080755407364*j) 41 2 inv below (by omega) (by omega)
  left
  rw [show (113994523+107495424*(2030+134217728*j)) = (218329705243+14427791579676672*j) by omega]
  exact (row 218329705243 14427791579676672 41 252368780399 16677181699666569 j (by decide) (by decide +kernel)).trans (row 112163902399 7412080755407364 2 252368780399 16677181699666569 j (by decide) (by decide +kernel)).symm
#print axioms row18717_2030

theorem row18808_128 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(128+549755813888*j))) : Q P (326743752981898+253613523861504*(128+549755813888*j)) := by
  apply original18808_of_smaller (128+549755813888*j) (154395102751+656513934789074155254*j) 55 1 inv below (by omega) (by omega)
  left
  rw [show (1661904667+1289945088*(128+549755813888*j)) = (166774875931+709154811724267782144*j) by omega]
  exact (row 166774875931 709154811724267782144 55 231592654127 984770902183611232881 j (by decide) (by decide +kernel)).trans (row 154395102751 656513934789074155254 1 231592654127 984770902183611232881 j (by decide) (by decide +kernel)).symm
#print axioms row18808_128

theorem row18808_24 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(24+8388608*j))) : Q P (326743752981898+253613523861504*(24+8388608*j)) := by
  apply original18808_of_smaller (24+8388608*j) (16758380669+5559060566555523*j) 29 0 inv below (by omega) (by omega)
  right
  rw [show (31944599201+24794911296*(24+8388608*j)) = (627022470305+207994791256915968*j) by omega]
  exact (row 627022470305 207994791256915968 29 16758380669 5559060566555523 j (by decide) (by decide +kernel)).trans (row 16758380669 5559060566555523 0 16758380669 5559060566555523 j (by decide) (by decide +kernel)).symm
#print axioms row18808_24

end CollatzConjecture.OneFamilySparseMaximumSmallerSender
