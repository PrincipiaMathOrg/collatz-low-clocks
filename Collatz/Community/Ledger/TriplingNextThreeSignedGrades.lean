import Collatz.Community.Ledger.TriplingNegativeCutoffTransfer

namespace CollatzConjecture.NextThreeSignedGrades
open TriplingAffineRoute TriplingTowerForkRoute NegativeCutoffTransfer
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
open private two_factor from Collatz.Community.Ledger.TriplingNegativeCutoffTransfer
set_option maxHeartbeats 2000000

def q (s : ℕ) := 7381+19683*s
def cutoff (s : ℕ) := 9215+24576*s

theorem common_crest (s : ℕ) :
    8*q s+1=3^9*(3+8*s) ∧ 0<q s ∧ q s<cutoff s ∧ q s%3=1 := by
  dsimp [q,cutoff]
  norm_num
  omega

private theorem three_cores (s : ℕ) :
    CrestCoreBelow (4*q s-1) (cutoff s) ∧
    CrestCoreBelow (12*q s-1) (cutoff s) ∧
    CrestCoreBelow (32*q s-1) (cutoff s) := by
  obtain ⟨_,hq,hcut,uq⟩ := common_crest s
  obtain ⟨d,v,hv,ov,shape⟩ := two_factor (q s) hq
  have pp : 0<(2:ℕ)^d := by positivity
  have vle : v≤q s := by rw [shape]; nlinarith
  have vc : v<cutoff s := by omega
  have uv : v%3≠0 := by
    intro bad
    have hm := congrArg (fun n : ℕ => n%3) shape
    simp [Nat.mul_mod,bad] at hm
    omega
  have s4 : 4*q s-1+1=2^(d+2)*3^0*v := by
    calc 4*q s-1+1=4*q s := by omega
         _=2^(d+2)*3^0*v := by rw [shape,Nat.pow_add]; norm_num; ring
  have s12 : 12*q s-1+1=2^(d+2)*3^1*v := by
    calc 12*q s-1+1=12*q s := by omega
         _=2^(d+2)*3^1*v := by rw [shape,Nat.pow_add]; norm_num; ring
  have s32 : 32*q s-1+1=2^(d+5)*3^0*v := by
    calc 32*q s-1+1=32*q s := by omega
         _=2^(d+5)*3^0*v := by rw [shape,Nat.pow_add]; norm_num; ring
  refine ⟨?_,?_,?_⟩
  · exact ⟨0,4*q s-1,d+2,0,v,by simp,by omega,by omega,
      by omega,s4,hv,ov,uv,vc⟩
  · exact ⟨0,12*q s-1,d+2,1,v,by simp,by omega,by omega,
      by omega,s12,hv,ov,uv,vc⟩
  · exact ⟨0,32*q s-1,d+5,0,v,by simp,by omega,by omega,
      by omega,s32,hv,ov,uv,vc⟩

theorem ordinary_next_three {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ) :
    (P (73723+196608*s) ↔ P (4*q s-1)) ∧
    (P (98299+262144*s) ↔ P (12*q s-1)) ∧
    (P (147451+393216*s) ↔ P (32*q s-1)) := by
  have a := plain hp (73723,196608) (29523,78732)
    (digits "OOHOOHOOHOOHOHHI") (by decide +kernel) s
  have b := plain hp (98299,262144) (88571,236196)
    (digits "OOHOOHOOHOOHOOHH") (by decide +kernel) s
  have c := plain hp (147451,393216) (236191,629856)
    (digits "OOHOOHOOHOOH") (by decide +kernel) s
  have e1 : 4*q s-1=29523+78732*s := by dsimp [q]; omega
  have e2 : 12*q s-1=88571+236196*s := by dsimp [q]; omega
  have e3 : 32*q s-1=236191+629856*s := by dsimp [q]; omega
  rw [e1,e2,e3]
  exact ⟨a,b,c⟩

theorem funded_next_three {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P) (s : ℕ)
    (negative : SmallerNegative P (cutoff s)) :
    (P (73723+196608*s) ↔ P 1) ∧
    (P (98299+262144*s) ↔ P 1) ∧
    (P (147451+393216*s) ↔ P 1) := by
  obtain ⟨a,b,c⟩ := ordinary_next_three hp s
  obtain ⟨ca,cb,cc⟩ := three_cores s
  exact ⟨a.trans (label_below_cutoff hp low _ negative _ ca),
    b.trans (label_below_cutoff hp low _ negative _ cb),
    c.trans (label_below_cutoff hp low _ negative _ cc)⟩

/-- The unproved grade is transported, not paid by the three preceding conclusions. -/
theorem ordinary_residual {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ) :
    P (49147+131072*s) ↔ P (27*q s-7) := by
  have a := plain hp (49147,131072) (199280,531441)
    (digits "OOHOOHOOHOOHOOOHO") (by decide +kernel) s
  have e : 27*q s-7=199280+531441*s := by dsimp [q]; omega
  rw [e]
  exact a

#print axioms common_crest
#print axioms ordinary_next_three
#print axioms funded_next_three
#print axioms ordinary_residual
end CollatzConjecture.NextThreeSignedGrades
