import Collatz.Community.Ledger.OriginalGapSaving
import Collatz.Community.Ledger.TranslatedParityVisits
namespace CollatzConjecture.WalletOriginalLocalSaving
open Finset WholeParentPowerBlocks TranslatedParityVisits
open OriginalGapSaving (Fails floorSize)

noncomputable def row (a d A Y : ℕ) : Finset ℕ :=by
  classical exact (Ioc A (A+Y)).filter (fun k=>Fails (a+d*k))
noncomputable def callers (A Y : ℕ) : Finset ℕ :=by
  classical exact (Ioc A (A+Y)).filter Fails
private theorem identity (A Y : ℕ) : row 0 1 A Y=callers A Y :=by classical simp [row,callers]

theorem translated_block {n a H u A Y : ℕ} (depth : 82400≤n) (hp : 0<H) (odd : Odd u)
    (size : 2^(680*n)≤a+H*u*(A+1)) :
    gain^n*(row a (H*u) A Y).card ≤ 2*(H*Y+2^(680*n)) := by
  classical
  let b:=a+H*u*(A+1)
  have bp : 0<b := (Nat.two_pow_pos _).trans_le size
  let lo:=visits n Y H u b
  let hi:=visits n Y H (9*u) (9*b-1)
  have union : (row a (H*u) A Y).card ≤ (lo ∪ hi).card := by
    apply card_le_card_of_injOn (fun k => k-(A+1)) _
    · intro i hi' j hj same
      change i-(A+1)=j-(A+1) at same
      have iok:=(mem_Ioc.mp (mem_filter.mp (show _ from hi')).1).1
      have jok:=(mem_Ioc.mp (mem_filter.mp (show _ from hj)).1).1
      omega
    intro k hk
    obtain ⟨within,unpaid⟩:=mem_filter.mp hk
    obtain ⟨p,len⟩:=mem_Ioc.mp within
    let t:=k-(A+1)
    have rt : t∈range Y := mem_range.mpr (by dsimp [t];omega)
    have orig : a+H*u*k=u*(H*t)+b := by
      have index : k=t+(A+1) := by dsimp [t];omega
      rw [index];dsimp [b];ring
    have top : 9*(a+H*u*k)-1=(9*u)*(H*t)+(9*b-1) := by
      rw [orig,Nat.mul_add,Nat.mul_assoc]
      omega
    have big : 2^(680*n)≤a+H*u*k := by rw [orig];exact size.trans (Nat.le_add_left ..)
    have bad : 429*n<shortcutOddCount (680*n) (a+H*u*k) ∨ 429*n<shortcutOddCount (680*n) (9*(a+H*u*k)-1) := by
      by_contra! good
      have pos : 0<a+H*u*k :=(Nat.two_pow_pos _).trans_le big
      have lp:=OriginalGapSaving.endpoint depth big pos (show a+H*u*k≤9*(a+H*u*k) by omega) good.1
      have rp:=OriginalGapSaving.endpoint depth big (show 0<9*(a+H*u*k)-1 by omega) (show 9*(a+H*u*k)-1≤9*(a+H*u*k) by omega) good.2
      exact unpaid _ ⟨lp.1,rp.1,lp.2,rp.2⟩
    change t ∈ lo ∪ hi
    rcases bad with l|r
    · apply mem_union_left
      exact mem_filter.mpr ⟨rt,orig ▸ l⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨rt,top ▸ r⟩
  have l:=visit_bound n Y b hp odd
  have r:=visit_bound n Y (9*b-1) hp ((by decide : Odd (9:ℕ)).mul odd)
  have count:=Nat.mul_le_mul_left (gain^n) (union.trans (card_union_le ..))
  rw [Nat.mul_add] at count
  dsimp only [lo,hi] at count
  omega

/-- On an interval whose first physical parent is at least its length,
the constant depends only on the dyadic factor H of the stride. -/
theorem late_row {a H u A Y : ℕ} (large : period^82400≤Y) (hp : 0<H) (odd : Odd u)
    (first : Y≤a+H*u*(A+1)) :
    (row a (H*u) A Y).card^20 ≤ ((2*(H+1))*gain)^20*Y^19 := by
  let n:=Nat.log period Y
  have pp : 0<period := Nat.two_pow_pos _
  have pgt : 1<period := by decide +kernel
  have yp : 0<Y := (Nat.pow_pos pp (n:=82400)).trans_le large
  have depth : 82400≤n := Nat.le_log_of_pow_le pgt large
  have low : 2^(680*n)≤Y := by rw [pow_mul];exact Nat.pow_log_le_self period yp.ne'
  have upper : Y≤period^(n+1) := (Nat.lt_pow_succ_log_self pgt Y).le
  have bound:=translated_block (a:=a) (A:=A) (Y:=Y) depth hp odd (low.trans first)
  apply raise _ upper
  nlinarith only [bound,low]

theorem late_interval {A Y : ℕ} (large : period^82400≤Y) (offset : Y≤A) :
    (callers A Y).card^20 ≤ (4*gain)^20*Y^19 := by
  have h:=late_row (a:=0) (H:=1) (u:=1) (A:=A) large (by decide) (by decide) (by omega)
  simpa only [one_mul,identity] using h

/-- Uniform in the starting position A, including intervals starting below their length. -/
theorem large_interval {A Y : ℕ} (large : floorSize≤Y) :
    (callers A Y).card^20 ≤ (2^19*constant)*Y^19 := by
  by_cases late : Y≤A
  · have small : period^82400≤floorSize := by
      unfold floorSize
      exact Nat.pow_le_pow_right (show 0<period from Nat.two_pow_pos _) (by decide)
    have h:=late_interval (small.trans large) late
    have cf : (4*gain)^20≤constant := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 4≤26)) 20
    have widen : constant≤2^19*constant := Nat.le_mul_of_pos_left _ (by decide +kernel)
    exact h.trans (Nat.mul_le_mul_right _ (cf.trans widen))
  classical
  have sub : callers A Y ⊆ OriginalGapSaving.count (2*Y) := by
    intro B hb
    obtain ⟨within,rest⟩:=mem_filter.mp hb
    obtain ⟨pos,limit⟩:=mem_Ioc.mp within
    exact OriginalGapSaving.count_mem.mpr ⟨by omega,by omega,rest⟩
  have hi:=(Nat.pow_le_pow_left (card_le_card sub) 20).trans (OriginalGapSaving.saving (by omega))
  calc _ ≤ _ := hi
       _ = _ := by rw [mul_pow];ring


theorem every_interval (A Y : ℕ) :
    (callers A Y).card^20≤(floorSize+2^19*constant)*Y^19 :=by
  by_cases large : floorSize≤Y
  · exact (large_interval (A:=A) large).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have small : (callers A Y).card≤Y :=by
    classical
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  calc (callers A Y).card^20 ≤ Y^20 :=Nat.pow_le_pow_left small _
       _ = Y*Y^19 :=pow_succ' ..
       _ ≤ _ :=Nat.mul_le_mul_right _ (by omega)

#print axioms translated_block
#print axioms large_interval
#print axioms every_interval
end CollatzConjecture.WalletOriginalLocalSaving
