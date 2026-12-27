import Collatz.Community.Ledger.PureRawOddCenteredBlocks
import Collatz.Community.Ledger.PureRawInverseComposition
import Collatz.Community.Ledger.PureEvenRow303Price
import Collatz.Community.Ledger.MixedGradeUpperReceipt

namespace CollatzConjecture.PureRawOddCenteredRealize
open Function PureRawInverseComposition
open private exists_mul_mod_two_pow from Collatz.Community.Ledger.MixedGradeUpperReceipt
open private prefixIdentities from Collatz.Community.Ledger.PureRawOddCenteredBlocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem safeOfResidue {C : ℕ} (residue : C%1024=91 ∨ C%1024=667) :
    Zero81RankPurchases.Safe C := by
  have reduce := Nat.mod_mod_of_dvd C (by decide : 512∣1024)
  have admissible : C%512≠283 := by
    rcases residue with h|h <;> rw [h] at reduce <;> norm_num at reduce <;> omega
  constructor
  · intro bad
    have h := Nat.mod_mod_of_dvd C (by decide : 512∣82944)
    rw [bad] at h
    exact admissible h.symm
  · intro nine
    unfold ThreeHeightFourNineRank.Nine at nine
    have listed (x : ℕ) (mem : x∈[1819,11035,57115,66331,93979,158491,167707,176923,241435]) :
        x%512=283 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h := Nat.mod_mod_of_dvd C (by decide : 512∣248832)
    rw [listed _ nine] at h
    exact admissible h.symm

/-- The symbolic odd words produce actual certified inverse blocks. -/
theorem oddBlock (d k : ℕ) (branch : d=1245 ∨ d=1181) :
    ∃ b : Block, b.clock=15+k ∧ b.weightPower=8+k ∧
      b.intercept=PureRawOddCenteredBlocks.intercept d k ∧ b.crossed=true ∧
      b.residue%1024=(if d=1245 then 91 else 667) ∧ Valid b := by
  let m := 15+k
  let M : ℕ := 2^m
  let G : ℕ := 3^(8+k)
  let J := PureRawOddCenteredBlocks.intercept d k
  have odd : G%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  obtain ⟨r,small,phase⟩ := exists_mul_mod_two_pow odd m (M-J%M)
  have below : J%M≤M := (Nat.mod_lt _ (Nat.two_pow_pos m)).le
  have modZero : (G*r+J)%M=0 := calc
    _ = ((M-J%M)+(J%M))%M := by
      rw [Nat.add_mod,phase]
      conv_rhs => rw [Nat.add_mod]
      rw [Nat.mod_mod]
    _ = 0 := by rw [Nat.sub_add_cancel below,Nat.mod_self]
  have twoK : 1024∣(2:ℕ)^(10+k) := by
    change (2:ℕ)^10 ∣ 2^(10+k)
    exact Nat.pow_dvd_pow 2 (by omega)
  have twoM : 1024∣M := by
    change (2:ℕ)^10 ∣ 2^(15+k)
    exact Nat.pow_dvd_pow 2 (by omega)
  have side : 1024∣G*r+J := twoM.trans (Nat.dvd_of_mod_eq_zero modZero)
  have split : G*r+J=(9*3^k)*(729*r+d)+5*2^(10+k) := by
    unfold G J PureRawOddCenteredBlocks.intercept
    rw [pow_add (3:ℕ) 8 k]
    norm_num <;> ring
  rw [split] at side
  have sub := Nat.dvd_sub side (twoK.mul_left 5)
  rw [Nat.add_sub_cancel] at sub
  have cop : Nat.Coprime 1024 (9*3^k) := Nat.Coprime.mul_right
    (by decide : Nat.Coprime 1024 9) ((by decide : Nat.Coprime 1024 3).pow_right _)
  have residue := (prefixIdentities d r branch (cop.dvd_of_dvd_mul_left sub)).1
  have rPos : 0<r := by
    rcases branch with rfl|rfl <;> simp at residue <;> omega
  let b : Block := ⟨m,8+k,r,J,true⟩
  let z := b.base
  have baseEq : M*z=G*r+J := by
    unfold z Block.base
    change M*((G*r+J)/M)=G*r+J
    have h := Nat.mod_add_div (G*r+J) M
    simpa only [modZero,Nat.zero_add] using h
  have zPos : 0<z := by
    by_contra hz
    have zero : z=0 := by omega
    rw [zero,mul_zero] at baseEq
    have jPos : 0<J := by unfold J PureRawOddCenteredBlocks.intercept; positivity
    omega
  have nextEq : M*(z+G)=G*(r+M)+J := by
    calc
      _ = M*z+M*G := by ring
      _ = _ := by rw [baseEq]; ring
  obtain ⟨lo,hi⟩ := PureRawOddCenteredBlocks.contacts d k r z branch baseEq
  obtain ⟨loNext,hiNext⟩ := PureRawOddCenteredBlocks.contacts d k (r+M) (z+G) branch nextEq
  have loLift := shortcutIterate_add_pow m r 1
  change shortcutStep^[m] (r+M*1)=_ at loLift
  rw [mul_one,mul_one,lo,loNext] at loLift
  have sl : shortcutSlope m r=9*G := by omega
  have shape : 9*(r+M)-1=(9*r-1)+M*9 := by
    rw [show 9*(r+M)=9*r+M*9 by ring]
    omega
  have hiLift := shortcutIterate_add_pow m (9*r-1) 9
  change shortcutStep^[m] ((9*r-1)+M*9)=_ at hiLift
  rw [←shape,hi,hiNext] at hiLift
  have sh : 9*shortcutSlope m (9*r-1)=G := by omega
  exact ⟨b,rfl,rfl,rfl,rfl,residue,small,rPos,zPos,baseEq,lo,hi,sl,sh⟩

#print axioms safeOfResidue
#print axioms oddBlock
end CollatzConjecture.PureRawOddCenteredRealize
