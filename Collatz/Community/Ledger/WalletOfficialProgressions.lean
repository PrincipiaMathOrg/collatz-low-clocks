import Collatz.Community.Ledger.WalletOriginalLocalSaving
namespace CollatzConjecture.WalletOfficialProgressions
open Finset WholeParentPowerBlocks
open WalletOriginalLocalSaving (row late_row)
open OriginalGapSaving (floorSize)

def coefficient (H : ℕ) :=floorSize+2^20*(2^19*constant+(2*(H+1)*gain)^20)

theorem any_stride (a A Y : ℕ) {H u : ℕ} (hp : 0<H) (odd : Odd u) :
    (row a (H*u) A Y).card^20≤coefficient H*Y^19 :=by
  classical
  by_cases large : floorSize≤Y
  swap
  · have card : (row a (H*u) A Y).card≤Y :=(card_filter_le ..).trans_eq (by simp)
    have top : Y≤coefficient H :=by unfold coefficient;omega
    calc _ ≤ Y^20 :=Nat.pow_le_pow_left card _
         _ = Y*Y^19 :=pow_succ' ..
         _ ≤ _ :=Nat.mul_le_mul_right _ top
  have minsize : period^82400≤floorSize :=by
    unfold floorSize;exact Nat.pow_le_pow_right (show 0<period from Nat.two_pow_pos _) (by decide)
  let d:=H*u
  have up : 0<u :=by obtain ⟨v,e⟩:=odd;omega
  have dp : 0<d :=Nat.mul_pos hp up
  let K:=max A (Y/d)
  have first : Y≤a+d*(K+1) :=by
    have strict:=Nat.lt_mul_div_succ Y dp
    have ge := Nat.mul_le_mul_left d (show Y/d+1≤K+1 by dsimp [K];omega)
    omega
  have after:=(late_row (a:=a) (A:=K) (minsize.trans large) hp odd first)
  let high:=row a d K Y
  let low:= (row a d A Y).filter (fun t=>t≤K)
  have cover : row a d A Y⊆low∪high :=by
    intro t hm
    obtain ⟨inside,unpaid⟩:=mem_filter.mp hm
    obtain ⟨lt,le⟩:=mem_Ioc.mp inside
    by_cases small : t≤K
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,small⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by dsimp only [K];omega⟩,unpaid⟩)
  by_cases early : Y≤a
  · have all:=late_row (a:=a) (A:=A) (minsize.trans large) hp odd
        (early.trans (Nat.le_add_right a _))
    apply all.trans (Nat.mul_le_mul_right _ ?_)
    let c:=(2*(H+1)*gain)^20
    have h:c≤2^19*constant+c:=Nat.le_add_left ..
    exact (h.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2^20))).trans (Nat.le_add_left ..)
  have low_budget : low.card^20≤(2^19*constant)*Y^19 :=by
    have small : low.card≤(OriginalGapSaving.count (2*Y)).card :=by
      apply card_le_card_of_injOn (fun t=>a+d*t) _
      · intro i _ j _ eq;exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel eq)
      intro t h
      obtain ⟨orig,cut⟩:=mem_filter.mp h
      obtain ⟨inside,unpaid⟩:=mem_filter.mp orig
      obtain ⟨gt,le⟩:=mem_Ioc.mp inside
      have upto : t≤Y/d :=by change t ≤ max A (Y/d) at cut;omega
      have prod : d*t≤Y :=by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le dp).mp upto
      have positive : 0<d*t :=Nat.mul_pos dp (by omega)
      apply OriginalGapSaving.count_mem.mpr
      change 0<a+d*t ∧ a+d*t≤2*Y ∧ _
      exact ⟨by omega,by omega,unpaid⟩
    have bound:=(Nat.pow_le_pow_left small 20).trans (OriginalGapSaving.saving (by omega))
    simpa only [mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have bound:=(card_le_card cover).trans (card_union_le ..)
  have combine : (row a d A Y).card≤2*max low.card high.card :=by omega
  have max_bound : (max low.card high.card)^20≤(2^19*constant+(2*(H+1)*gain)^20)*Y^19 :=by
    rw [Nat.add_mul]
    rcases le_total low.card high.card with small|small
    · rw [max_eq_right small];exact after.trans (Nat.le_add_left ..)
    · rw [max_eq_left small];exact low_budget.trans (Nat.le_add_right ..)
  calc _ ≤ (2*max low.card high.card)^20 :=Nat.pow_le_pow_left combine _
       _ ≤ (2^20*(2^19*constant+(2*(H+1)*gain)^20))*Y^19 :=by
         rw [mul_pow,Nat.mul_assoc];exact Nat.mul_le_mul_left _ max_bound
       _ ≤ _ :=Nat.mul_le_mul_right _ (Nat.le_add_left ..)

#print axioms any_stride
end CollatzConjecture.WalletOfficialProgressions
