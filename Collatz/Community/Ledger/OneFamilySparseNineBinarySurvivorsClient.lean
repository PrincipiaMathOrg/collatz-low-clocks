import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsRows0
import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsRows1
import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsRows2
import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsRows3
import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsRows4
namespace CollatzConjecture.OneFamilySparseNineBinarySurvivors
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder OneFamilySparseSingleSurvivor
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all checkRow = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all checkRow = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all checkRow = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem catalogue : paperRequests.all checkRow = true :=
  (congrArg (fun xs : List RequestRay => xs.all checkRow) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

private theorem atRow {b d e : ℕ} (item : (b,d,e) ∈ screens) : paperRequests.all (singleCheck b d e) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.all_eq_true.mp (List.all_eq_true.mp catalogue r hr) _ item

theorem retained11096 (j : ℕ) (issued : S (1597834+4718592*j)) : 1597834+4718592*j=20472202 :=
  retained (atRow (b:=1597834) (d:=4718592) (e:=20472202) (by decide +kernel)) j issued

theorem original11096 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (1597834+4718592*j)) : Q P (1597834+4718592*j) :=
  original (atRow (b:=1597834) (d:=4718592) (e:=20472202) (by decide +kernel)) (lo:=72) (hi:=164) (by decide +kernel) j (by omega) inv below

#print axioms retained11096
#print axioms original11096
theorem retained19648 (j : ℕ) (issued : S (2829322+4718592*j)) : 2829322+4718592*j=875768842 :=
  retained (atRow (b:=2829322) (d:=4718592) (e:=875768842) (by decide +kernel)) j issued

theorem original19648 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (2829322+4718592*j)) : Q P (2829322+4718592*j) :=
  original (atRow (b:=2829322) (d:=4718592) (e:=875768842) (by decide +kernel)) (lo:=152) (hi:=217) (by decide +kernel) j (by omega) inv below

#print axioms retained19648
#print axioms original19648
theorem retained4353 (j : ℕ) (issued : S (626842+9437184*j)) : 626842+9437184*j=44449763482 :=
  retained (atRow (b:=626842) (d:=9437184) (e:=44449763482) (by decide +kernel)) j issued

theorem original4353 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (626842+9437184*j)) : Q P (626842+9437184*j) :=
  original (atRow (b:=626842) (d:=9437184) (e:=44449763482) (by decide +kernel)) (lo:=202) (hi:=159) (by decide +kernel) j (by omega) inv below

#print axioms retained4353
#print axioms original4353
theorem retained569 (j : ℕ) (issued : S (81946+18874368*j)) : 81946+18874368*j=81946 :=
  retained (atRow (b:=81946) (d:=18874368) (e:=81946) (by decide +kernel)) j issued

theorem original569 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (81946+18874368*j)) : Q P (81946+18874368*j) :=
  original (atRow (b:=81946) (d:=18874368) (e:=81946) (by decide +kernel)) (lo:=34) (hi:=110) (by decide +kernel) j (by omega) inv below

#print axioms retained569
#print axioms original569
theorem retained34784 (j : ℕ) (issued : S (5008906+18874368*j)) : 5008906+18874368*j=17218432522 :=
  retained (atRow (b:=5008906) (d:=18874368) (e:=17218432522) (by decide +kernel)) j issued

theorem original34784 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (5008906+18874368*j)) : Q P (5008906+18874368*j) :=
  original (atRow (b:=5008906) (d:=18874368) (e:=17218432522) (by decide +kernel)) (lo:=77) (hi:=199) (by decide +kernel) j (by omega) inv below

#print axioms retained34784
#print axioms original34784
theorem retained157521 (j : ℕ) (issued : S (22683034+37748736*j)) : 22683034+37748736*j=60431770 :=
  retained (atRow (b:=22683034) (d:=37748736) (e:=60431770) (by decide +kernel)) j issued

theorem original157521 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22683034+37748736*j)) : Q P (22683034+37748736*j) :=
  original (atRow (b:=22683034) (d:=37748736) (e:=60431770) (by decide +kernel)) (lo:=107) (hi:=137) (by decide +kernel) j (by omega) inv below

#print axioms retained157521
#print axioms original157521
theorem retained158223 (j : ℕ) (issued : S (22784122+37748736*j)) : 22784122+37748736*j=20105111674 :=
  retained (atRow (b:=22784122) (d:=37748736) (e:=20105111674) (by decide +kernel)) j issued

theorem original158223 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (22784122+37748736*j)) : Q P (22784122+37748736*j) :=
  original (atRow (b:=22784122) (d:=37748736) (e:=20105111674) (by decide +kernel)) (lo:=231) (hi:=139) (by decide +kernel) j (by omega) inv below

#print axioms retained158223
#print axioms original158223
theorem retained208065 (j : ℕ) (issued : S (29961370+37748736*j)) : 29961370+37748736*j=294202522 :=
  retained (atRow (b:=29961370) (d:=37748736) (e:=294202522) (by decide +kernel)) j issued

theorem original208065 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (29961370+37748736*j)) : Q P (29961370+37748736*j) :=
  original (atRow (b:=29961370) (d:=37748736) (e:=294202522) (by decide +kernel)) (lo:=144) (hi:=114) (by decide +kernel) j (by omega) inv below

#print axioms retained208065
#print axioms original208065
theorem retained259464 (j : ℕ) (issued : S (37362826+37748736*j)) : 37362826+37748736*j=565845130 :=
  retained (atRow (b:=37362826) (d:=37748736) (e:=565845130) (by decide +kernel)) j issued

theorem original259464 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (37362826+37748736*j)) : Q P (37362826+37748736*j) :=
  original (atRow (b:=37362826) (d:=37748736) (e:=565845130) (by decide +kernel)) (lo:=137) (hi:=137) (by decide +kernel) j (by omega) inv below

#print axioms retained259464
#print axioms original259464
end CollatzConjecture.OneFamilySparseNineBinarySurvivors
