import Collatz.Community.Ledger.OneFamilySparse14310EarlierCensus

namespace CollatzConjecture.OneFamilySparse14310WholeTrits
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse14310Earlier (wholeBuyer wholeDonor)
open private result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem affordable {P : ℕ → Prop} (B x : ℕ)
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B)
    (pos : 0<x) (price : 196609*x≤B) : P x ↔ P 1 := by
  have floor : B≤V B := by unfold V rank;split <;> omega
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (price.trans floor)

theorem original154956007404183 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (wholeBuyer (3*(154956007404183+617673396283947*j)))) :
    Q P (wholeBuyer (3*(154956007404183+617673396283947*j))) := by
  have lower := affordable (wholeBuyer (3*(154956007404183+617673396283947*j))) (1156935780489232383+4611686018427387904*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have upper := affordable (wholeBuyer (3*(154956007404183+617673396283947*j))) (867701835366924287+3458764513820540928*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have ld : shortcutStep^[47] (1156935780489232383+4611686018427387904*j)=wholeDonor (3*(154956007404183+617673396283947*j)) := by
    rw [show wholeDonor (3*(154956007404183+617673396283947*j))=137095158166747560154+546477889934674132992*j by unfold wholeDonor;omega]
    exact result 47 1156935780489232383 4611686018427387904 137095158166747560154 546477889934674132992 j (by decide +kernel)
  have ui := result 52 867701835366924287 3458764513820540928 21081593735906970519620 84033783653001491872512 j (by decide +kernel)
  have ub : shortcutStep^[13] (9*wholeBuyer (3*(154956007404183+617673396283947*j))-1)=21081593735906970519620+84033783653001491872512*j := by
    rw [show 9*wholeBuyer (3*(154956007404183+617673396283947*j))-1=2132103899809258055515097+8498824144264052116291584*j by unfold wholeBuyer;omega]
    exact result 13 2132103899809258055515097 8498824144264052116291584 21081593735906970519620 84033783653001491872512 j (by decide +kernel)
  apply (OneFamilySparse14310EarlierCensus.original_row _ inv below).mpr
  have left := (label_iterate inv 47 (1156935780489232383+4611686018427387904*j)).trans (Iff.of_eq (congrArg P ld))
  have right := ((label_iterate inv 13 (9*wholeBuyer (3*(154956007404183+617673396283947*j))-1)).trans (Iff.of_eq (congrArg P ub))).trans
    (((label_iterate inv 52 (867701835366924287+3458764513820540928*j)).trans (Iff.of_eq (congrArg P ui))).symm)
  exact (left.symm.trans lower).trans (right.trans upper).symm
#print axioms original154956007404183

theorem original330816154845527 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (wholeBuyer (3*(330816154845527+617673396283947*j)))) :
    Q P (wholeBuyer (3*(330816154845527+617673396283947*j))) := by
  have lower := affordable (wholeBuyer (3*(330816154845527+617673396283947*j))) (2469946488143216639+4611686018427387904*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have upper := affordable (wholeBuyer (3*(330816154845527+617673396283947*j))) (2084017349370839039+3891110078048108544*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have ld : shortcutStep^[47] (2469946488143216639+4611686018427387904*j)=wholeDonor (3*(330816154845527+617673396283947*j)) := by
    rw [show wholeDonor (3*(330816154845527+617673396283947*j))=292684961573412485338+546477889934674132992*j by unfold wholeDonor;omega]
    exact result 47 2469946488143216639 4611686018427387904 292684961573412485338 546477889934674132992 j (by decide +kernel)
  have ui := result 48 2084017349370839039 3891110078048108544 30004781763799364317229 56022522435334327915008 j (by decide +kernel)
  have ub : shortcutStep^[12] (9*wholeBuyer (3*(330816154845527+617673396283947*j))-1)=30004781763799364317229+56022522435334327915008*j := by
    rw [show 9*wholeBuyer (3*(330816154845527+617673396283947*j))-1=4551836522389710971976665+8498824144264052116291584*j by unfold wholeBuyer;omega]
    exact result 12 4551836522389710971976665 8498824144264052116291584 30004781763799364317229 56022522435334327915008 j (by decide +kernel)
  apply (OneFamilySparse14310EarlierCensus.original_row _ inv below).mpr
  have left := (label_iterate inv 47 (2469946488143216639+4611686018427387904*j)).trans (Iff.of_eq (congrArg P ld))
  have right := ((label_iterate inv 12 (9*wholeBuyer (3*(330816154845527+617673396283947*j))-1)).trans (Iff.of_eq (congrArg P ub))).trans
    (((label_iterate inv 48 (2084017349370839039+3891110078048108544*j)).trans (Iff.of_eq (congrArg P ui))).symm)
  exact (left.symm.trans lower).trans (right.trans upper).symm
#print axioms original330816154845527

theorem original569480997250548 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (wholeBuyer (3*(569480997250548+617673396283947*j)))) :
    Q P (wholeBuyer (3*(569480997250548+617673396283947*j))) := by
  have lower := affordable (wholeBuyer (3*(569480997250548+617673396283947*j))) (4251870921721118719+4611686018427387904*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have upper := affordable (wholeBuyer (3*(569480997250548+617673396283947*j))) (3188903191290839039+3458764513820540928*j) inv below
    (by omega) (by unfold wholeBuyer; omega)
  have ld : shortcutStep^[47] (4251870921721118719+4611686018427387904*j)=wholeDonor (3*(569480997250548+617673396283947*j)) := by
    rw [show wholeDonor (3*(569480997250548+617673396283947*j))=503840339583461144794+546477889934674132992*j by unfold wholeDonor;omega]
    exact result 47 4251870921721118719 4611686018427387904 503840339583461144794 546477889934674132992 j (by decide +kernel)
  have ui := result 51 3188903191290839039 3458764513820540928 51651507312610758921773 56022522435334327915008 j (by decide +kernel)
  have ub : shortcutStep^[12] (9*wholeBuyer (3*(569480997250548+617673396283947*j))-1)=51651507312610758921773+56022522435334327915008*j := by
    rw [show 9*wholeBuyer (3*(569480997250548+617673396283947*j))-1=7835724961201987723836377+8498824144264052116291584*j by unfold wholeBuyer;omega]
    exact result 12 7835724961201987723836377 8498824144264052116291584 51651507312610758921773 56022522435334327915008 j (by decide +kernel)
  apply (OneFamilySparse14310EarlierCensus.original_row _ inv below).mpr
  have left := (label_iterate inv 47 (4251870921721118719+4611686018427387904*j)).trans (Iff.of_eq (congrArg P ld))
  have right := ((label_iterate inv 12 (9*wholeBuyer (3*(569480997250548+617673396283947*j))-1)).trans (Iff.of_eq (congrArg P ub))).trans
    (((label_iterate inv 51 (3188903191290839039+3458764513820540928*j)).trans (Iff.of_eq (congrArg P ui))).symm)
  exact (left.symm.trans lower).trans (right.trans upper).symm
#print axioms original569480997250548

end CollatzConjecture.OneFamilySparse14310WholeTrits
