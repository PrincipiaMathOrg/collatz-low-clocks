import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers
namespace CollatzConjecture.OneFamilySparseFourSourceLabels
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseVariableClockBuyers
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

theorem fixed18713 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22505367443338+14843406974976*j)) : P (22505367443338+14843406974976*j) ↔ P 1 := by
  exact OneFamilySparseVariableClockBuyers.label 22505367443338 14843406974976 22505367443338 14843406974976
    ⟨24,0,108655379,71663616,108655379,71663616⟩ (by decide +kernel) j inv below

theorem source18713 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22505367443338+14843406974976*j)) : Q P (22505367443338+14843406974976*j) ↔ (P (162983067+107495424*j) ↔ P 1) := by
  have paid := fixed18713 j inv below
  have edge := move inv ((result 36 202548306990041 133590662774784 522134723 344373768 j (by decide +kernel)).trans
    (result 11 162983067 107495424 522134723 344373768 j (by decide +kernel)).symm)
  change (P (22505367443338+14843406974976*j) ↔ P (9*(22505367443338+14843406974976*j)-1)) ↔ (P (162983067+107495424*j) ↔ P 1)
  rw [show 9*(22505367443338+14843406974976*j)-1=202548306990041+133590662774784*j by omega]
  exact ⟨fun h => edge.symm.trans (h.symm.trans paid),
         fun h => paid.trans (edge.trans h).symm⟩

#print axioms fixed18713
#print axioms source18713

theorem fixed18714 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (27453169768330+14843406974976*j)) : P (27453169768330+14843406974976*j) ↔ P 1 := by
  exact OneFamilySparseVariableClockBuyers.label 27453169768330 14843406974976 27453169768330 14843406974976
    ⟨24,0,132543251,71663616,132543251,71663616⟩ (by decide +kernel) j inv below

theorem source18714 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (27453169768330+14843406974976*j)) : Q P (27453169768330+14843406974976*j) ↔ (P (198814875+107495424*j) ↔ P 1) := by
  have paid := fixed18714 j inv below
  have edge := move inv ((result 36 247078527914969 133590662774784 636925979 344373768 j (by decide +kernel)).trans
    (result 11 198814875 107495424 636925979 344373768 j (by decide +kernel)).symm)
  change (P (27453169768330+14843406974976*j) ↔ P (9*(27453169768330+14843406974976*j)-1)) ↔ (P (198814875+107495424*j) ↔ P 1)
  rw [show 9*(27453169768330+14843406974976*j)-1=247078527914969+133590662774784*j by omega]
  exact ⟨fun h => edge.symm.trans (h.symm.trans paid),
         fun h => paid.trans (edge.trans h).symm⟩

#print axioms fixed18714
#print axioms source18714

theorem fixed18715 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (34527865765258+19791209299968*j)) : P (9*(34527865765258+19791209299968*j)-1) ↔ P 1 := by
  rw [show 9*(34527865765258+19791209299968*j)-1=310750791887321+178120883699712*j by omega]
  exact OneFamilySparseVariableClockBuyers.label 34527865765258 19791209299968 310750791887321 178120883699712
    ⟨38,1,133510355,76527504,200265533,114791256⟩ (by decide +kernel) j inv below

theorem source18715 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (34527865765258+19791209299968*j)) : Q P (34527865765258+19791209299968*j) ↔ (P (187537179+107495424*j) ↔ P 1) := by
  have paid := fixed18715 j inv below
  have edge := move inv ((result 31 34527865765258 19791209299968 316468991 181398528 j (by decide +kernel)).trans
    (result 4 187537179 107495424 316468991 181398528 j (by decide +kernel)).symm)
  change (P (34527865765258+19791209299968*j) ↔ P (9*(34527865765258+19791209299968*j)-1)) ↔ (P (187537179+107495424*j) ↔ P 1)
  exact ⟨fun h => edge.symm.trans (h.trans paid),
         fun h => (edge.trans h).trans paid.symm⟩

#print axioms fixed18715
#print axioms source18715

theorem fixed18806 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (292720100441482+158329674399744*j)) : P (9*(292720100441482+158329674399744*j)-1) ↔ P 1 := by
  rw [show 9*(292720100441482+158329674399744*j)-1=2634480903973337+1424967069597696*j by omega]
  exact OneFamilySparseVariableClockBuyers.label 292720100441482 158329674399744 2634480903973337 1424967069597696
    ⟨36,4,1341479303,725594112,2263746325,1224440064⟩ (by decide +kernel) j inv below

theorem source18806 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (292720100441482+158329674399744*j)) : Q P (292720100441482+158329674399744*j) ↔ (P (2384852095+1289945088*j) ↔ P 1) := by
  have paid := fixed18806 j inv below
  have edge := move inv ((result 29 292720100441482 158329674399744 3577278143 1934917632 j (by decide +kernel)).trans
    (result 1 2384852095 1289945088 3577278143 1934917632 j (by decide +kernel)).symm)
  change (P (292720100441482+158329674399744*j) ↔ P (9*(292720100441482+158329674399744*j)-1)) ↔ (P (2384852095+1289945088*j) ↔ P 1)
  exact ⟨fun h => edge.symm.trans (h.trans paid),
         fun h => (edge.trans h).trans paid.symm⟩

#print axioms fixed18806
#print axioms source18806

end CollatzConjecture.OneFamilySparseFourSourceLabels
