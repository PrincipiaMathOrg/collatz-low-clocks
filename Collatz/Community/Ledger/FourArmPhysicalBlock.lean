import Collatz.Community.Ledger.FourArmFreeDigits

namespace CollatzConjecture.FourArmPhysicalBlock
open Finset FourArmFreeDigits OriginalGate54BothGrades
open MixedParityMesh MixedParityEnergy OriginalGate54Balanced FundedPopulationStrip
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4000

def A (m : ℕ) := 3^(lower m)*K
def B (m : ℕ) := 3^(upper m)*K
def joint (m v h : ℕ) := Good h (A m*v-1) ∧ Good h (B m*v-10) ∧
    Good h (A m*(v+108)-1) ∧ Good h (B m*(v+108)-10)

private theorem big (m : ℕ) : 10 ≤ A m ∧ 10 ≤ B m := by
  have a:=Nat.mul_le_mul_right K (Nat.one_le_pow (lower m) 3 (by decide))
  have b:=Nat.mul_le_mul_right K (Nat.one_le_pow (upper m) 3 (by decide))
  unfold A B K at *
  omega

private theorem phase (m : ℕ) : A m%16=11 ∧ B m%16=11 := by
  have e (r : ℕ) : (3^(4*r+1)*K)%16=11 := by
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.mul_mod ((3^4)^r) (3^1) 16,Nat.pow_mod]
    norm_num [K]
  exact ⟨by unfold A; rw [show lower m=4*(193+108*m)+1 by unfold lower;omega];exact e _,
         by unfold B; rw [show upper m=4*(130+72*m)+1 by unfold upper;omega];exact e _⟩

private theorem start (x : ℕ) : Good 2 x := by
  have l (k : ℕ) : |score k x|≤k := by
    simpa [score,shortcutOddCount] using distance 0 k x
  exact ⟨fun k h => (l k).trans (by omega),l 2⟩

private theorem fail {n : ℕ} (h : n%16=0 ∨ n%16=15) : ¬Good 4 n := by
  have e : score 4 n=score 4 (n%16) := by
    unfold score
    rw [show 16=(2:ℕ)^4 by decide,shortcutOddCount_mod_pow]
  intro g
  have a:=g.2
  rw [e] at a
  rcases h with h|h <;> rw [h] at a <;> revert a <;> decide

theorem blocked (m v : ℕ) (res : v%4=3) :
    joint m v 2 ∧ ∀ j : ℕ, ¬joint m (v+4*j) 4 := by
  refine ⟨⟨start _,start _,start _,start _⟩,?_⟩
  intro j hj
  let z:=v+4*j
  have l (x : ℕ) (p : 0<x) : (A m*x-1)%16=0 ∨ x%16≠3 := by
    have t := Nat.le_mul_of_pos_right (A m) p
    have e : (A m*x)%16=(11*x)%16 := by simp [Nat.mul_mod,(phase m).1]
    have := (big m).1
    omega
  have u (x : ℕ) (p : 0<x) : (B m*x-10)%16=15 ∨ x%16≠11 := by
    have t := Nat.le_mul_of_pos_right (B m) p
    have e : (B m*x)%16=(11*x)%16 := by simp [Nat.mul_mod,(phase m).2]
    have := (big m).2
    omega
  obtain ⟨g,h,i,k⟩ : joint m z 4 := by assumption
  have n1 : (A m*z-1)%16≠0 := fun e => fail (.inl e) g
  have n2 : (B m*z-10)%16≠15 := fun e => fail (.inr e) h
  have n3 : (A m*(z+108)-1)%16≠0 := fun e => fail (.inl e) i
  have n4 : (B m*(z+108)-10)%16≠15 := fun e => fail (.inr e) k
  have := l z (by unfold z;omega)
  have lo := u z (by unfold z;omega)
  have other := l (z+108) (by omega)
  have up := u (z+108) (by omega)
  unfold z at *
  omega

private theorem shift {v a c m : ℕ} (h : 108≤v) (p : v<2^(cut (9*m))) (le : c≤a*(v-108))
    (good : v ∉ mesh a (a*108+c) (9*m)) : v-108 ∉ mesh a c (9*m) := by
  intro bad
  obtain ⟨j,hj,armhit⟩:=mem_biUnion.mp bad
  have e : a*v=a*(v-108)+a*108 := by rw [←Nat.mul_add,Nat.sub_add_cancel h]
  have eq : a*v-(a*108+c)=a*(v-108)-c := by omega
  apply good
  refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_range.mpr p,by omega,?_⟩⟩
  rw [eq]
  exact (mem_filter.mp armhit).2.2

private theorem pair_lane {m v : ℕ} {low : Bool}
    (base : (if low then 3072 else 3585)*2^(E m-12)+111 ≤ v)
    (hm : 3 ≤ m)
    (hit : v∈kept m (A m) (A m*108+1) (B m) (B m*108+10) low) :
    v-108∈lane m low ∧ v∈lane m low := by
  obtain ⟨inside,raw⟩:=mem_sdiff.mp hit
  refine ⟨?_,inside⟩
  obtain ⟨sl,_⟩:=mem_sdiff.mp inside
  obtain ⟨_,hi,ph⟩:=slice_mem.mp sl
  have cap : 2^(E m)=4096*2^(E m-12) := by
    conv_lhs => rw [show E m=12+(E m-12) by unfold E;omega,pow_add]
    norm_num
  have span : cut (9*m)=E m := by unfold cut E;omega
  have small : v<2^(cut (9*m)) := by
    rw [span]
    cases low <;> simp [ends,boundary] at hi <;> omega
  have lt : 108<v := by omega
  refine mem_sdiff.mpr ⟨slice_mem.mpr ⟨?_,by omega,by omega⟩,?_⟩
  · cases low <;> simp [ends,boundary] at base ⊢ <;> omega
  · intro g
    apply raw
    rcases mem_union.mp g with l|r
    · by_contra bad
      have b : v ∉ mesh (A m) (A m*108+1) (9*m) := fun x => bad (mem_union.mpr (.inl x))
      exact shift lt.le small ((show 1 ≤ A m by have := (big m).1;omega).trans
        (Nat.le_mul_of_pos_right _ (by omega))) b l
    · by_contra bad
      have b : v ∉ mesh (B m) (B m*108+10) (9*m) := fun x => bad (mem_union.mpr (.inr x))
      exact shift lt.le small ((big m).2.trans (Nat.le_mul_of_pos_right _ (by omega))) b r

def obstruction (m v : ℕ) (low : Bool) :=
  v∈lane m low ∧ v+108∈lane m low ∧ joint m v 2 ∧ ∀ j : ℕ, ¬joint m (v+4*j) 4

theorem physical {m : ℕ} (hm : 3 ≤ m) :
    ∃ v, obstruction m v true ∧ obstruction m (v+gap m) false := by
  have oa : Odd (A m) := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have ob : Odd (B m) := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have width : 7 ≤ bits m := by unfold bits;omega
  have hr : 110<2^bits m := (by decide : 110<(2:ℕ)^7).trans_le
    (Nat.pow_le_pow_right (by decide) width)
  obtain ⟨v,base,p,lo,hi⟩ := paired_from (c:=A m*108+1) (d:=B m*108+10)
    (show 2≤ m by omega) oa ob 110 hr (by have := (big m).1;omega) (by have := (big m).2;omega)
  have b : 3072*2^(E m-12)+111≤v := by omega
  have bh : 3585*2^(E m-12)+111≤v+gap m := by unfold gap;omega
  have l := pair_lane (low:=true) b hm lo
  have h := pair_lane (low:=false) bh hm hi
  have dv : 4 ∣ 2^bits m := pow_dvd_pow 2 (show 2≤bits m by omega)
  have dg : 4 ∣ gap m := dvd_mul_of_dvd_right
    (pow_dvd_pow 2 (show 2≤E m-12 by unfold E;omega)) _
  have res : (v-1)%4=2 := by rw [←Nat.mod_mod_of_dvd _ dv,p]
  refine ⟨v-108,?_,?_⟩
  · exact ⟨l.1,by rw [Nat.sub_add_cancel (by omega)];exact l.2, blocked _ _ (by omega)⟩
  · rw [show v-108+gap m=v+gap m-108 by omega]
    exact ⟨h.1,by rw [Nat.sub_add_cancel (by omega)];exact h.2, blocked _ _ (by omega)⟩

#print axioms blocked
#print axioms physical
end CollatzConjecture.FourArmPhysicalBlock
