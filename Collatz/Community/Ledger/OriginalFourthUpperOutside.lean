import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Community.Ledger.OriginalRepeatingMeetingChart

/-! # Cofinal live parents with a smaller partner and no affine child

The 170-step ordinary partner uses fewer ternary digits than any of the
three repeatable edge equations. A prescribed next digit excludes all
three edges. The signed binary prefix and an odd tail still supply
full row-zero survival and arbitrarily long two-clock separation.
-/
namespace CollatzConjecture.OriginalFourthUpperOutside

open Function
open OriginalFourthUpperPartner (p0 parent donor)
open OriginalTransientUpperCycleTerminal (data certified Node)
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open private binary node from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
set_option Elab.async false
set_option maxRecDepth 14000
set_option exponentiation.threshold 1600

private theorem reserve (x : ℕ) : 2*(265*x) ≤ 1000*x+109-(450*x+21) := by omega

/-- A prescribed ternary residue can accompany a long separated binary
prefix whenever its parent is admitted. -/
theorem cofinal_address (a s H cutoff : ℕ) (admit : a%9=1) :
    ∃ P, cutoff<P ∧ Node H P ∧ P ≡ a [MOD 3^s] := by
  obtain ⟨m,clock⟩ : ∃ m:ℕ, m=cutoff+s+H+200 := ⟨_,rfl⟩
  let h:=450*m
  let w:=h+21
  let L:=1000*m+109-w
  have bigM : 200≤ m := by omega
  have room : w≤1000*m+109 := by dsimp only [w,h];omega
  have requested : H≤h := by dsimp only [h];omega
  have range : 1251*m≤3*h := by dsimp only [h];omega
  have horizon : 1251*m+2≤w+2+L+265*m := by dsimp only [L,w,h];omega
  have budget : 2*(265*m)≤L := reserve m
  have digit : s≤10*m-1 := by omega
  obtain ⟨b,small,bp,bNear⟩:=binary certified w (by dsimp only [w];omega)
  obtain ⟨P,high,address,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange w b a m bp small (by omega) room
  obtain ⟨size,bit,_,tail⟩:=positions 0 (by exact Nat.zero_lt_succ _)
  simp only [Nat.mul_zero,Nat.add_zero] at size bit tail
  have znear : data.Near w P := Nat.modEq_zero_iff_dvd.mp
    (((bit.mul_left data.den).add_right data.intercept).trans (Nat.modEq_zero_iff_dvd.mpr bNear))
  have pp : cutoff<P := (Nat.lt_two_pow_self (n:=cutoff)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : cutoff≤1000*m)).trans high)
  have wide : 154≤P := (by decide : 154≤2^8).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8≤1000*m)).trans high)
  have nine : P%9=1 := Eq.trans (address.of_dvd (pow_dvd_pow 3 (by omega : 2≤10*m-1))) admit
  refine ⟨P,pp,?_,address.of_dvd (pow_dvd_pow 3 digit)⟩
  exact node (f:=data) (h:=h) (n:=w) (e:=1251*m) (L:=L) (C:=265*m) certified
    requested range le_rfl wide nine size znear tail horizon (gain budget)

private theorem off {P C A G q : ℕ} (near : P ≡ p0 [MOD 3^106]) (power : 3^106∣G)
    (apart : ¬q ≡ A*p0 [MOD 3^106]) : G*C+q≠A*P := by
  intro edge
  have pulse : G*C ≡ 0 [MOD 3^106] := Nat.modEq_zero_iff_dvd.mpr (power.mul_right C)
  apply apart
  have row : G*C+q ≡ q [MOD 3^106] := by simpa using pulse.add_right q
  exact row.symm.trans (edge ▸ near.mul_left A)

theorem no_edges {P : ℕ} (near : P ≡ p0 [MOD 3^106]) (C : ℕ) :
    ¬OriginalDisjointCycleChart.Edge P C ∧ ¬OriginalTransientUpperCycleChart.Edge P C ∧
      ¬OriginalRepeatingMeetingChart.Edge P C := by
  exact ⟨off near (pow_dvd_pow 3 (by decide : 106≤183)) (by decide +kernel),
    off near (pow_dvd_pow 3 (by decide : 106≤207)) (by decide +kernel),
    off near (pow_dvd_pow 3 (by decide : 106≤200)) (by decide +kernel)⟩

/-- Every cutoff and every pair of observation clocks permit the
ordinary partner on a genuine sparse input beyond all three edge tests. -/
theorem cofinal (H cutoff : ℕ) : ∃ t, cutoff<parent t ∧ Node H (parent t) ∧
    (∀ C, ¬OriginalDisjointCycleChart.Edge (parent t) C ∧ ¬OriginalTransientUpperCycleChart.Edge (parent t) C ∧
      ¬OriginalRepeatingMeetingChart.Edge (parent t) C) := by
  obtain ⟨P,big,site,near⟩:=cofinal_address p0 106 H cutoff (by decide +kernel)
  have ph:=site.profile
  obtain ⟨t,rfl⟩:=OriginalFourthUpperPartner.of_residues (by omega : P%16=10)
    (near.of_dvd (pow_dvd_pow 3 (by decide : 105≤106)))
  exact ⟨t,big,site,no_edges near⟩

#print axioms cofinal_address
#print axioms no_edges
#print axioms cofinal
end CollatzConjecture.OriginalFourthUpperOutside
