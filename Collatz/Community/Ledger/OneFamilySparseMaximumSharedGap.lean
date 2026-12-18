import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
namespace CollatzConjecture.OneFamilySparseMaximumSharedGap
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseDeadCylinder OneFamilySparseMaximumIssuers
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private sibling18717 sibling18808 from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
abbrev outer (t : ℕ) := 22412235390346+21134460321792*t
abbrev cap (t : ℕ) := 136947889+129140163*t

/-- The earlier sibling at the current retained source has its own price in the outer buyer. -/
theorem at18717 (t u : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (outer t))
    (size_bound : (113994523+107495424*u) ≤ cap t)
    (retained : drops (113994523+107495424*u) (Nat.size (113994523+107495424*u)) (113994523+107495424*u)=false) :
    P (113994523+107495424*u) ↔ P (201710118513113+190210142896128*u) := by
  have inside : (32830422922+30958682112*u) < outer t := by dsimp [outer,cap] at *; omega
  have purchase : Q P (32830422922+30958682112*u) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) inside _ below
    intro _
    change S (parent C18717 u)
    apply sparse_of_request sibling18717 (by decide) (by dsimp [parent,C18717]; omega)
    exact retained
  change P (32830422922+30958682112*u) ↔ P (9*(32830422922+30958682112*u)-1) at purchase
  rw [show 9*(32830422922+30958682112*u)-1 = (295473806297+278628139008*u) by omega] at purchase
  have first : P (32830422922+30958682112*u) ↔ P (113994523+107495424*u) := move inv ((row 32830422922 30958682112 10 288548639 272097792 u (by decide) (by decide +kernel)).trans (row 113994523 107495424 5 288548639 272097792 u (by decide) (by decide +kernel)).symm)
  have last : P (201710118513113+190210142896128*u) ↔ P (295473806297+278628139008*u) := move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 u (by decide) (by decide +kernel)).trans (row 295473806297 278628139008 15 2191166228 2066242608 u (by decide) (by decide +kernel)).symm)
  exact (first.symm.trans purchase).trans last.symm
#print axioms at18717

theorem six18717 (t u : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (outer t))
    (size_bound : (113994523+107495424*u) ≤ cap t)
    (retained : drops (113994523+107495424*u) (Nat.size (113994523+107495424*u)) (113994523+107495424*u)=false) :
    P (2191166228+2066242608*u) ↔ P ((2191166228+2066242608*u)+6) := by
  have h := at18717 t u inv below size_bound retained
  have left : P (201710118513113+190210142896128*u) ↔ P (2191166228+2066242608*u) := move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 u (by decide) (by decide +kernel)).trans (row 2191166228 2066242608 0 2191166228 2066242608 u (by decide) (by decide +kernel)).symm)
  have right : P (113994523+107495424*u) ↔ P (2191166234+2066242608*u) := move inv ((row 113994523 107495424 10 2191166234 2066242608 u (by decide) (by decide +kernel)).trans (row 2191166234 2066242608 0 2191166234 2066242608 u (by decide) (by decide +kernel)).symm)
  rw [show (2191166228+2066242608*u)+6=(2191166234+2066242608*u) by omega]
  exact (left.symm.trans h.symm).trans right
#print axioms six18717

/-- The earlier sibling at the current retained source has its own price in the outer buyer. -/
theorem at18808 (t u : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (outer t))
    (size_bound : (1661904667+1289945088*u) ≤ cap t)
    (retained : drops (1661904667+1289945088*u) (Nat.size (1661904667+1289945088*u)) (1661904667+1289945088*u)=false) :
    P (1661904667+1289945088*u) ↔ P (2940693776837081+2282521714753536*u) := by
  have inside : (478628544394+371504185344*u) < outer t := by dsimp [outer,cap] at *; omega
  have purchase : Q P (478628544394+371504185344*u) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) inside _ below
    intro _
    change S (parent C18808 u)
    apply sparse_of_request sibling18808 (by decide) (by dsimp [parent,C18808]; omega)
    exact retained
  change P (478628544394+371504185344*u) ↔ P (9*(478628544394+371504185344*u)-1) at purchase
  rw [show 9*(478628544394+371504185344*u)-1 = (4307656899545+3343537668096*u) by omega] at purchase
  have first : P (478628544394+371504185344*u) ↔ P (1661904667+1289945088*u) := move inv ((row 478628544394 371504185344 10 4206696191 3265173504 u (by decide) (by decide +kernel)).trans (row 1661904667 1289945088 5 4206696191 3265173504 u (by decide) (by decide +kernel)).symm)
  have last : P (2940693776837081+2282521714753536*u) ↔ P (4307656899545+3343537668096*u) := move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 u (by decide) (by decide +kernel)).trans (row 4307656899545 3343537668096 15 31944599201 24794911296 u (by decide) (by decide +kernel)).symm)
  exact (first.symm.trans purchase).trans last.symm
#print axioms at18808

theorem six18808 (t u : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (outer t))
    (size_bound : (1661904667+1289945088*u) ≤ cap t)
    (retained : drops (1661904667+1289945088*u) (Nat.size (1661904667+1289945088*u)) (1661904667+1289945088*u)=false) :
    P (31944599201+24794911296*u) ↔ P ((31944599201+24794911296*u)+6) := by
  have h := at18808 t u inv below size_bound retained
  have left : P (2940693776837081+2282521714753536*u) ↔ P (31944599201+24794911296*u) := move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 u (by decide) (by decide +kernel)).trans (row 31944599201 24794911296 0 31944599201 24794911296 u (by decide) (by decide +kernel)).symm)
  have right : P (1661904667+1289945088*u) ↔ P (31944599207+24794911296*u) := move inv ((row 1661904667 1289945088 10 31944599207 24794911296 u (by decide) (by decide +kernel)).trans (row 31944599207 24794911296 0 31944599207 24794911296 u (by decide) (by decide +kernel)).symm)
  rw [show (31944599201+24794911296*u)+6=(31944599207+24794911296*u) by omega]
  exact (left.symm.trans h.symm).trans right
#print axioms six18808

/-- Original source and price contact for the first outstanding binary re-entry. -/
theorem volunteer_bridge (t u : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (outer t)) (size_bound : (1401740392969250587+11080543933191684096*u)≤cap t)
    (retained : drops (1401740392969250587+11080543933191684096*u) (Nat.size (1401740392969250587+11080543933191684096*u)) (1401740392969250587+11080543933191684096*u)=false) :
    P (1401740392969250587+11080543933191684096*u) ↔ P (1280222170407393051+10119960924716187648*u) := by
  have h := at18808 t (1086666715+8589934592*u) inv below
  have eq₁ : (1661904667+1289945088*(1086666715+8589934592*u)) = (1401740392969250587+11080543933191684096*u) := by omega
  have eq₂ : (2940693776837081+2282521714753536*(1086666715+8589934592*u)) = (2480340376628085776591321+19606712234552555640717312*u) := by omega
  rw [eq₁,eq₂] at h
  exact (h size_bound retained).trans (move inv ((row 2480340376628085776591321 19606712234552555640717312 52 1920333255611089577 15179941387074281472 u (by decide) (by decide +kernel)).trans (row 1280222170407393051 10119960924716187648 1 1920333255611089577 15179941387074281472 u (by decide) (by decide +kernel)).symm))
#print axioms volunteer_bridge
end CollatzConjecture.OneFamilySparseMaximumSharedGap
