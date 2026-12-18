import Collatz.Community.Ledger.Row314AsymmetricDirect
import Collatz.Community.Ledger.Row314CrossedBatchFrontier

namespace CollatzConjecture.Row314AsymmetricDirectRow40

open Row314AsymmetricDirect (Cell purchase_batch)
open Row314CommonRank (parent Guard Below)
open Row314DirectShieldCrossings (Root)
open Row314DirectGraphGroups (Group groups Hit)
open Row314BatchPointed (Discounted weight)
open Row314RepriceLower (DirectImages)
open Original54CrossedRank (Swapped)
open OriginalPaidRayResidual (Merged)
open ThreeLowPairRank (Q)
open private addr from Collatz.Community.Ledger.Row314AsymmetricDirect
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

private theorem row40_unmarked (v : ℕ) : ¬Discounted (Root.row40.buyer v) := by
  apply Row314DirectBatchCertified.unmarked_of_group
  refine ⟨Row314DirectGraphGroups.row40,by simp [groups],(0,1),by simp [Row314DirectGraphGroups.row40],?_⟩
  change Root.row40.buyer v%21134460321792=27023769890578%21134460321792
  simp only [Root.buyer,Root.p,Root.seed,Root.stride]
  omega

def cell0 : Cell := ⟨⟨4591047423317536698130,45385907950353138057216⟩,⟨36356908585061058706,359414999291950792704⟩,49,23,26,0⟩

theorem valid0 : cell0.Valid := by decide +kernel

theorem helper0 (v : ℕ) : DirectImages (cell0.helper.value v) := by
  convert DirectImages.ray15 (117569477+1162261467*v) using 1 <;>
    simp only [cell0,TriplingLowerAffineForm.value] <;> omega

theorem buyer0 (v : ℕ) : cell0.buyer.value v=Root.row40.buyer (217230406+2^31*v) := by
  simp only [cell0,TriplingLowerAffineForm.value,Root.buyer,Root.p,Root.seed,Root.stride]
  omega

def cell1 : Cell := ⟨⟨16186093392702037323538,90771815900706276114432⟩,⟨128179098050459674258,718829998583901585408⟩,62,36,26,0⟩

theorem valid1 : cell1.Valid := by decide +kernel

theorem helper1 (v : ℕ) : DirectImages (cell1.helper.value v) := by
  convert DirectImages.ray27 (92111177+516560652*v) using 1 <;>
    simp only [cell1,TriplingLowerAffineForm.value] <;> omega

theorem buyer1 (v : ℕ) : cell1.buyer.value v=Root.row40.buyer (765862630+2^32*v) := by
  simp only [cell1,TriplingLowerAffineForm.value,Root.buyer,Root.p,Root.seed,Root.stride]
  omega

def cell2 : Cell := ⟨⟨175036771218938020523794,181543631801412552228864⟩,⟨1386131595572287448722,1437659997167803170816⟩,63,37,26,0⟩

theorem valid2 : cell2.Valid := by decide +kernel

theorem helper2 (v : ℕ) : DirectImages (cell2.helper.value v) := by
  convert DirectImages.ray27 (996092318+1033121304*v) using 1 <;>
    simp only [cell2,TriplingLowerAffineForm.value] <;> omega

theorem buyer2 (v : ℕ) : cell2.buyer.value v=Root.row40.buyer (8282055398+2^33*v) := by
  simp only [cell2,TriplingLowerAffineForm.value,Root.buyer,Root.p,Root.seed,Root.stride]
  omega

def cell3 : Cell := ⟨⟨220422679169291158581010,363087263602825104457728⟩,⟨1745546594864238241426,2875319994335606341632⟩,64,38,26,0⟩

theorem valid3 : cell3.Valid := by decide +kernel

theorem helper3 (v : ℕ) : DirectImages (cell3.helper.value v) := by
  convert DirectImages.ray27 (1254372644+2066242608*v) using 1 <;>
    simp only [cell3,TriplingLowerAffineForm.value] <;> omega

theorem buyer3 (v : ℕ) : cell3.buyer.value v=Root.row40.buyer (10429539046+2^34*v) := by
  simp only [cell3,TriplingLowerAffineForm.value,Root.buyer,Root.p,Root.seed,Root.stride]
  omega

inductive Named : Cell → Prop where
  | row0 : Named cell0
  | row1 : Named cell1
  | row2 : Named cell2
  | row3 : Named cell3

private theorem valid {f : Cell} (hit : Named f) : f.Valid := by
  cases hit
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3

private theorem helper {f : Cell} (hit : Named f) (v : ℕ) : DirectImages (f.helper.value v) := by
  cases hit
  · exact helper0 v
  · exact helper1 v
  · exact helper2 v
  · exact helper3 v

theorem buyer {f : Cell} (hit : Named f) (v : ℕ) : ∃ z, f.buyer.value v=Root.row40.buyer z := by
  cases hit
  · exact ⟨_,buyer0 v⟩
  · exact ⟨_,buyer1 v⟩
  · exact ⟨_,buyer2 v⟩
  · exact ⟨_,buyer3 v⟩

theorem source_image {f : Cell} (hit : Named f) (v : ℕ) : DirectImages (f.buyer.value v) := by
  obtain ⟨z,eq⟩ := buyer hit v
  rw [eq]
  exact (Row314DirectShieldCrossings.images .row40 z).1

theorem batch_source {f : Cell} (hit : Named f) (v : ℕ) : Swapped weight (f.buyer.value v) := by
  obtain ⟨z,eq⟩ := buyer hit v
  exact purchase_batch (valid hit) v (helper hit v) (fun marked => row40_unmarked z (eq ▸ marked))

def Covered (h : ℕ) : Prop := ∃ f : Cell, Named f ∧ ∃ v, parent h=f.buyer.value v

theorem guarded {h : ℕ} (hit : Covered h) : Guard h := by
  obtain ⟨f,cell,v,address⟩ := hit
  have geom := valid cell
  have phase := addr geom.1 geom.2.1 v
  rw [←address] at phase
  have even : h%2=0 := by unfold parent at phase; omega
  rintro (own | comp | ⟨g,w,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*h at own
    omega
  · change (128 : ℕ) ∣ 56+216*h at comp
    omega
  · obtain ⟨k,hk⟩ : (4 : ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11)=256*k at hk
    rw [hk,Nat.mul_assoc] at eq
    change 3*(82+288*h)=278+256*(k*w) at eq
    omega

theorem cover {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below weight P (parent h)) :
    Q P (parent h) := by
  obtain ⟨f,cell,v,eq⟩ := hit
  rw [eq] at below ⊢
  exact Original54CrossedRank.buy inv (batch_source cell v) below

theorem concrete_nonmergers :
    ¬Merged (cell0.buyer.value 0) ∧ ¬Merged (cell1.buyer.value 0) ∧
    ¬Merged (cell2.buyer.value 0) ∧ ¬Merged (cell3.buyer.value 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact not_merged_of_phases (s:=358) (Or.inl (by decide +kernel))
  · exact not_merged_of_phases (s:=371) (Or.inl (by decide +kernel))
  · exact not_merged_of_phases (s:=395) (Or.inr (by decide +kernel))
  · exact not_merged_of_phases (s:=324) (Or.inl (by decide +kernel))

#print axioms source_image
#print axioms batch_source
#print axioms cover
#print axioms concrete_nonmergers
end CollatzConjecture.Row314AsymmetricDirectRow40
