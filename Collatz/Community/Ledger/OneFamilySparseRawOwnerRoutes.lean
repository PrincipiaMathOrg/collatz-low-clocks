import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparseRawOwnerRoutes
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseDeadCylinder
open private resolve_cofactor from Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
open private row move top from Collatz.Community.Ledger.OneFamilySparse15063Direct

set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def owner13617 : RequestRay := ⟨628639, 497664, 407358154, 322486272⟩
def owner11924 : RequestRay := ⟨528063, 497664, 192479050, 181398528⟩
def owner14035 : RequestRay := ⟨659455, 497664, 600250618, 452984832⟩
def check0 (r : RequestRay) := decide (r=owner13617) || rawCheck 1706698 7077888 r
def check1 (r : RequestRay) := decide (r=owner11924) || rawCheck 16803658 21233664 r
def check2 (r : RequestRay) := decide (r=owner14035) || rawCheck 3938554 3981312 r
def check3 (r : RequestRay) := decide (r=owner14035) || rawCheck 1726714 3981312 r
def check4 (r : RequestRay) := decide (r=owner14035) || rawCheck 3496186 3981312 r
def checkRow (r : RequestRay) := check0 r && check1 r && check2 r && check3 r && check4 r

private def loan13618 : RequestRay := ⟨628639, 497664, 128890666, 102036672⟩
private def chunk13618 := numericGroup13[4]'(by decide)
private theorem member13618 : loan13618 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨chunk13618, List.mem_flatten.mpr ⟨numericGroup13, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=13)
      (show verifiedPackedGroups[13]? = some numericGroup13 from rfl)
  · exact List.getElem_mem (n:=4) (by decide : 4<numericGroup13.length)
  · exact List.mem_of_getElem? (i:=48)
      (show (certifiedReader chunk13618.count chunk13618.start chunk13618.bits)[48]?=some loan13618 by decide +kernel)

private def loan11923 : RequestRay := ⟨528063, 497664, 144359290, 136048896⟩
private def chunk11923 := numericGroup11[10]'(by decide)
private theorem member11923 : loan11923 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨chunk11923, List.mem_flatten.mpr ⟨numericGroup11, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=11)
      (show verifiedPackedGroups[11]? = some numericGroup11 from rfl)
  · exact List.getElem_mem (n:=10) (by decide : 10<numericGroup11.length)
  · exact List.mem_of_getElem? (i:=17)
      (show (certifiedReader chunk11923.count chunk11923.start chunk11923.bits)[17]?=some loan11923 by decide +kernel)

private theorem outside {B : ℕ} (pos : 0<B) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (live : ¬ S B)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  change ¬ sparse Nat.size paperRequests B = true at live
  have neg := Bool.eq_false_iff.mpr live
  have fee : V B=9*196609*B := by simp [V,rank,neg]
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (show 196609*B≤V B by rw [fee];omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<9*B-1 by omega)
      (show 196609*(9*B-1)≤V B by rw [fee];omega)
  exact lo.trans hi.symm

private theorem hit_0 (r : RequestRay) (screened : checkRow r=true) : check0 r=true := by
  simp only [checkRow,Bool.and_eq_true] at screened
  exact screened.1.1.1.1

private theorem address_0 (j k : ℕ) (filed : parent owner13617 (3+16*k)=1706698+7077888*j) : 1706698+7077888*j=1374816970+5159780352*k := by
  dsimp [parent,owner13617] at filed
  omega

private theorem strict_0 (k : ℕ) : 435000682+1632586752*k < 1374816970+5159780352*k := by omega

theorem buyer1706698_of_table (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (1706698+7077888*j)) : Q P (1706698+7077888*j) := by
  by_cases live : S (1706698+7077888*j)
  · obtain ⟨r,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
    have screened := List.all_eq_true.mp table r mem
    have hit : check0 r = true := hit_0 r screened
    simp only [check0,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl | dead
    · obtain ⟨k,ht⟩ := resolve_cofactor (r:=owner13617) (D:=7077888) (B:=1706698) (t:=t) (j:=j) (g:=442368) (m:=16) (v:=9) (u:=3) filed
          (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      subst t
      have addr : 1706698+7077888*j=1374816970+5159780352*k := address_0 j k filed
      rw [addr] at below live ⊢
      have lo := row 1374816970 5159780352 18 11469745 43046721 k (by decide +kernel) (by decide +kernel)
      have up := row (9*1374816970-1) (9*5159780352) 18 2787147926 10460353203 k (by decide +kernel) (by decide +kernel)
      rw [←top 1374816970 5159780352 (by decide) k] at up
      have issued : S (parent loan13618 (3+16*k)) :=
        sparse_of_request member13618 (by decide) (by dsimp [parent,loan13618]; omega) retained
      have donor : parent loan13618 (3+16*k)=435000682+1632586752*k := by dsimp [parent,loan13618];omega
      rw [donor] at issued
      have financed : Q P (435000682+1632586752*k) := by
        apply below (435000682+1632586752*k) (by omega) (by omega)
        change rank Nat.size paperRequests 196609 _ < rank Nat.size paperRequests 196609 _
        rw [rank_at_sparse issued,rank_at_sparse live]
        exact strict_0 k
      have donorLo := row 435000682 1632586752 10 11469745 43046721 k (by decide +kernel) (by decide +kernel)
      have donorUp := row (9*435000682-1) (9*1632586752) 10 2787147926 10460353203 k (by decide +kernel) (by decide +kernel)
      rw [←top 435000682 1632586752 (by decide) k] at donorUp
      exact (move inv (lo.trans donorLo.symm)).trans (financed.trans (move inv (donorUp.trans up.symm)))
    · have drop := OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (drop.symm.trans retained))
  · exact outside (by omega) inv live below
#print axioms buyer1706698_of_table

private theorem hit_1 (r : RequestRay) (screened : checkRow r=true) : check1 r=true := by
  simp only [checkRow,Bool.and_eq_true] at screened
  exact screened.1.1.1.2

private theorem address_1 (j k : ℕ) (filed : parent owner11924 (110+256*k)=16803658+21233664*j) : 16803658+21233664*j=20146317130+46438023168*k := by
  dsimp [parent,owner11924] at filed
  omega

private theorem strict_1 (k : ℕ) : 15109737850+34828517376*k < 20146317130+46438023168*k := by omega

theorem buyer16803658_of_table (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (16803658+21233664*j)) : Q P (16803658+21233664*j) := by
  by_cases live : S (16803658+21233664*j)
  · obtain ⟨r,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
    have screened := List.all_eq_true.mp table r mem
    have hit : check1 r = true := hit_1 r screened
    simp only [check1,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl | dead
    · obtain ⟨k,ht⟩ := resolve_cofactor (r:=owner11924) (D:=21233664) (B:=16803658) (t:=t) (j:=j) (g:=82944) (m:=256) (v:=35) (u:=110) filed
          (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      subst t
      have addr : 16803658+21233664*j=20146317130+46438023168*k := address_1 j k filed
      rw [addr] at below live ⊢
      have lo := row 20146317130 46438023168 18 1512679904 3486784401 k (by decide +kernel) (by decide +kernel)
      have up := row (9*20146317130-1) (9*46438023168) 18 4538039705 10460353203 k (by decide +kernel) (by decide +kernel)
      rw [←top 20146317130 46438023168 (by decide) k] at up
      have issued : S (parent loan11923 (110+256*k)) :=
        sparse_of_request member11923 (by decide) (by dsimp [parent,loan11923]; omega) retained
      have donor : parent loan11923 (110+256*k)=15109737850+34828517376*k := by dsimp [parent,loan11923];omega
      rw [donor] at issued
      have financed : Q P (15109737850+34828517376*k) := by
        apply below (15109737850+34828517376*k) (by omega) (by omega)
        change rank Nat.size paperRequests 196609 _ < rank Nat.size paperRequests 196609 _
        rw [rank_at_sparse issued,rank_at_sparse live]
        exact strict_1 k
      have donorLo := row 15109737850 34828517376 16 1512679904 3486784401 k (by decide +kernel) (by decide +kernel)
      have donorUp := row (9*15109737850-1) (9*34828517376) 16 4538039705 10460353203 k (by decide +kernel) (by decide +kernel)
      rw [←top 15109737850 34828517376 (by decide) k] at donorUp
      exact (move inv (lo.trans donorLo.symm)).trans (financed.trans (move inv (donorUp.trans up.symm)))
    · have drop := OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (drop.symm.trans retained))
  · exact outside (by omega) inv live below
#print axioms buyer16803658_of_table

private theorem hit_2 (r : RequestRay) (screened : checkRow r=true) : check2 r=true := by
  simp only [checkRow,Bool.and_eq_true] at screened
  exact screened.1.1.2

private theorem address_2 (j k : ℕ) (filed : parent owner14035 (8+9*k)=3938554+3981312*j) : 3938554+3981312*j=4224129274+4076863488*k := by
  dsimp [parent,owner14035] at filed
  omega

theorem buyer3938554_of_table (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (3938554+3981312*j)) : Q P (3938554+3981312*j) := by
  by_cases live : S (3938554+3981312*j)
  · obtain ⟨r,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
    have screened := List.all_eq_true.mp table r mem
    have hit : check2 r = true := hit_2 r screened
    simp only [check2,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl | dead
    · obtain ⟨k,ht⟩ := resolve_cofactor (r:=owner14035) (D:=3981312) (B:=3938554) (t:=t) (j:=j) (g:=442368) (m:=9) (v:=4) (u:=8) filed
          (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      subst t
      have addr : 3938554+3981312*j=4224129274+4076863488*k := address_2 j k filed
      rw [addr] at below live ⊢
      have lo := row 4224129274 4076863488 24 4955741 4782969 k (by decide +kernel) (by decide +kernel)
      have up := row (9*4224129274-1) (9*4076863488) 24 4955741 4782969 k (by decide +kernel) (by decide +kernel)
      rw [←top 4224129274 4076863488 (by decide) k] at up
      exact move inv (lo.trans up.symm)
    · have drop := OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (drop.symm.trans retained))
  · exact outside (by omega) inv live below
#print axioms buyer3938554_of_table

private theorem hit_3 (r : RequestRay) (screened : checkRow r=true) : check3 r=true := by
  simp only [checkRow,Bool.and_eq_true] at screened
  exact screened.1.2

private theorem address_3 (j k : ℕ) (filed : parent owner14035 (6+9*k)=1726714+3981312*j) : 1726714+3981312*j=3318159610+4076863488*k := by
  dsimp [parent,owner14035] at filed
  omega

theorem buyer1726714_of_table (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (1726714+3981312*j)) : Q P (1726714+3981312*j) := by
  by_cases live : S (1726714+3981312*j)
  · obtain ⟨r,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
    have screened := List.all_eq_true.mp table r mem
    have hit : check3 r = true := hit_3 r screened
    simp only [check3,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl | dead
    · obtain ⟨k,ht⟩ := resolve_cofactor (r:=owner14035) (D:=3981312) (B:=1726714) (t:=t) (j:=j) (g:=442368) (m:=9) (v:=4) (u:=6) filed
          (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      subst t
      have addr : 1726714+3981312*j=3318159610+4076863488*k := address_3 j k filed
      rw [addr] at below live ⊢
      have lo := row 3318159610 4076863488 24 3892859 4782969 k (by decide +kernel) (by decide +kernel)
      have up := row (9*3318159610-1) (9*4076863488) 24 3892859 4782969 k (by decide +kernel) (by decide +kernel)
      rw [←top 3318159610 4076863488 (by decide) k] at up
      exact move inv (lo.trans up.symm)
    · have drop := OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (drop.symm.trans retained))
  · exact outside (by omega) inv live below
#print axioms buyer1726714_of_table

private theorem hit_4 (r : RequestRay) (screened : checkRow r=true) : check4 r=true := by
  simp only [checkRow,Bool.and_eq_true] at screened
  exact screened.2

private theorem address_4 (j k : ℕ) (filed : parent owner14035 (4+9*k)=3496186+3981312*j) : 3496186+3981312*j=2412189946+4076863488*k := by
  dsimp [parent,owner14035] at filed
  omega

theorem buyer3496186_of_table (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (3496186+3981312*j)) : Q P (3496186+3981312*j) := by
  by_cases live : S (3496186+3981312*j)
  · obtain ⟨r,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
    have screened := List.all_eq_true.mp table r mem
    have hit : check4 r = true := hit_4 r screened
    simp only [check4,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl | dead
    · obtain ⟨k,ht⟩ := resolve_cofactor (r:=owner14035) (D:=3981312) (B:=3496186) (t:=t) (j:=j) (g:=442368) (m:=9) (v:=4) (u:=4) filed
          (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      subst t
      have addr : 3496186+3981312*j=2412189946+4076863488*k := address_4 j k filed
      rw [addr] at below live ⊢
      have lo := row 2412189946 4076863488 24 2829977 4782969 k (by decide +kernel) (by decide +kernel)
      have up := row (9*2412189946-1) (9*4076863488) 24 2829977 4782969 k (by decide +kernel) (by decide +kernel)
      rw [←top 2412189946 4076863488 (by decide) k] at up
      exact move inv (lo.trans up.symm)
    · have drop := OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (drop.symm.trans retained))
  · exact outside (by omega) inv live below
#print axioms buyer3496186_of_table

end CollatzConjecture.OneFamilySparseRawOwnerRoutes
