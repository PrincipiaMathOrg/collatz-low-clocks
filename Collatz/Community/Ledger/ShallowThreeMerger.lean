import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.SignedFiveAdaptive

/-!
An actual smaller-unit merger inside the cofactor-3 modulo-256 branch.
The stronger gate 7683 modulo 8192 is proved for every replay length;
the rest of the user-selected branch remains open. Existing signed-cycle
and shortcut affine-translation APIs are imported unchanged.
-/

namespace CollatzConjecture.ShallowThreeMerger

open Function

set_option maxHeartbeats 2000000

private theorem checkpoint_merger (t : ℕ) :
    shortcutStep^[13] (9*(6315+8192*t)-17) =
      shortcutStep^[15] (4*(6315+8192*t)-5) := by
  rw [show 9*(6315+8192*t)-17=56818+2^13*(9*t) by norm_num; omega,
    show 4*(6315+8192*t)-5=25255+2^15*t by norm_num; omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[13] 56818=5057 by decide,
    show shortcutStep^[15] 25255=5057 by decide,
    show shortcutSlope 13 56818=729 by decide,
    show shortcutSlope 15 25255=6561 by decide]
  ring

private theorem checkpoint_gate {V : ℕ} (hV : V%8192=6315) :
    shortcutStep^[13] (9*V-17)=shortcutStep^[15] (4*V-5) := by
  have hrep : V=6315+8192*(V/8192) := by omega
  rw [hrep]
  exact checkpoint_merger _

private theorem physical_prefix {a R : ℕ} (h : 9*a+129=2^17*R) :
    shortcutStep^[17] a=3^9*R-17 := by
  let t:=R/9
  have hR : R=6+9*t := by norm_num at h; dsimp [t]; omega
  have ha : a=87367+2^17*t := by norm_num at h ⊢; omega
  rw [ha,shortcutIterate_add_pow,
    show shortcutStep^[17] 87367=118081 by decide,
    show shortcutSlope 17 87367=177147 by decide,hR]
  norm_num
  omega

/-- For arbitrarily long actual minus17 replays in this new one-halving
gate, a minus5 visitor is positive, odd, a 3-unit and below the ORIGINAL
physical source a. No boundedness or convergence hypothesis is supplied. -/
theorem smallerUnitMerger {q M a : ℕ} (hq : 0<q) (hM : 0<M)
    (hsource : 9*a+129=2^(11*q+17)*M)
    (hgate : (3^(7*q+9)*M)%8192=7683) :
    ∃ w t, 0<w ∧ Odd w ∧ ¬3∣w ∧ w<a ∧
      shortcutStep^[11*q+30] a=shortcutStep^[t] w := by
  let R:=2^(11*q)*M
  let G:=3^(7*q+9)*M
  let V:=3^(7*q+7)*M
  let j:=(7*q+6)/2
  let r:=7*q+7-2*j
  let P:=2^(3*j+2)*M
  let w:=3^r*P-5
  have hj : 0<j := by dsimp [j]; omega
  have hr : 1≤r ∧ r≤2 := by dsimp [r,j]; omega
  have hgrade : 2*j+r=7*q+7 := by dsimp [r,j]; omega
  have hclock : 3*j+9≤11*q+17 := by dsimp [j]; omega
  have hlo : 3≤(3:ℕ)^r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hr.1
  have hhi : (3:ℕ)^r≤9 := by
    simpa only [show (3:ℕ)^2=9 by decide] using
      Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hr.2
  have hP : 2≤P := by
    have hh : 2≤(2:ℕ)^(3*j+2) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (by omega : 1≤3*j+2)
    exact hh.trans (Nat.le_mul_of_pos_right _ hM)
  have hprodlo := Nat.mul_le_mul_right P hlo
  have hprodhi := Nat.mul_le_mul_right P hhi
  have hwshift : w+5=3^r*P := by dsimp [w]; omega
  have hwpos : 0<w := by omega
  have h128 : 128*P≤2^(11*q+17)*M := by
    calc
      _ = 2^(3*j+9)*M := by dsimp [P]; rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hclock)
  have hwlt : w<a := by omega
  have hwodd : Odd w := by
    have he : 2∣3^r*P := by
      refine ⟨3^r*(2^(3*j+1)*M),?_⟩
      dsimp [P]
      rw [show 3*j+2=(3*j+1)+1 by omega,pow_succ]
      ring
    have hh:=Nat.mod_eq_zero_of_dvd he
    exact Nat.odd_iff.mpr (by omega)
  have hwunit : ¬3∣w := by
    have hd : 3∣3^r*P := dvd_mul_of_dvd_left
      (by simpa only [pow_one] using pow_dvd_pow (3:ℕ) hr.1) P
    rw [←hwshift] at hd
    rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩:=hd
    omega
  have hRG : 9*a+129=2^17*R := by
    rw [hsource]
    dsimp [R]
    rw [pow_add]
    ring
  have hprefix:=physical_prefix hRG
  have hrep : shortcutStep^[11*q] (2^(11*q)*(3^9*M)-17)=
      3^(7*q)*(3^9*M)-17 := by
    simpa only [show (2048:ℕ)=2^11 by decide,show (2187:ℕ)=3^7 by decide,
      ←pow_mul] using shortcutIterate_minusSeventeenBlocks q (3^9*M) (by positivity)
  have hOld : shortcutStep^[11*q+17] a=G-17 := by
    rw [iterate_add_apply,hprefix,
      show 3^9*R=2^(11*q)*(3^9*M) by dsimp [R]; ring,hrep]
    simp only [G,pow_add,Nat.mul_assoc]
  have hG : 9*V=G := by
    dsimp [V,G]
    rw [show 7*q+9=(7*q+7)+2 by omega,pow_add]
    norm_num
    ring
  have hV : V%8192=6315 := by
    have hg : G%8192=7683 := hgate
    rw [←hG] at hg
    omega
  have hwform : w=2^(3*j)*(4*3^r*M)-5 := by
    dsimp [w,P]
    rw [pow_add]
    norm_num
    congr 1
    ring
  have hside : shortcutStep^[3*j] w=4*V-5 := by
    rw [hwform,shortcut_signedFive_periods_of_positive hj (by positivity)]
    have he : 3^(2*j)*(4*3^r*M)=4*V := by
      dsimp [V]
      rw [←hgrade,pow_add]
      ring
    rw [he]
  refine ⟨w,15+3*j,hwpos,hwodd,hwunit,hwlt,?_⟩
  rw [show 11*q+30=13+(11*q+17) by omega,iterate_add_apply,hOld,
    iterate_add_apply,hside,←hG]
  exact checkpoint_gate hV

/-- Direct consumer in the original physical hard-even variables. -/
theorem physical_meetsSmaller {q M a m : ℕ} (hq : 0<q) (hM : 0<M)
    (hrank : 9*a+1=128*m) (hshift : m+1=2^(10+11*q)*M)
    (hgate : (3^(7*q+9)*M)%8192=7683) : MeetsSmaller a := by
  have hs : 9*a+129=2^(11*q+17)*M := by
    calc
      _ = 128*(m+1) := by omega
      _ = 128*(2^(10+11*q)*M) := by rw [hshift]
      _ = _ := by rw [show 11*q+17=7+(10+11*q) by omega,pow_add]; norm_num; ring
  obtain ⟨w,t,hw,_ho,_hu,hlt,he⟩ := smallerUnitMerger hq hM hs hgate
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (11*q+30) a
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate t w
  exact ⟨w,i,j,hw,hlt,hi.trans (he.trans hj.symm)⟩

#print axioms smallerUnitMerger
#print axioms physical_meetsSmaller

end CollatzConjecture.ShallowThreeMerger
