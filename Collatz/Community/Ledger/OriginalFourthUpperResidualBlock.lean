import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal
import Collatz.Community.Ledger.OriginalDisjointCycleChart
import Collatz.Community.Ledger.OriginalRepeatingMeetingChart
import Collatz.Community.Ledger.OriginalSeedClearanceTree

/-! # Actual fourth-residual inputs at the positive upper-return center

The parent center is 100685818. Its upper center reaches one, and every
possible affordable positive seed stays below 19683. At any prescribed
ternary precision and any separation horizon, the constructed complete
blocks have limiting fourth-residual share one.
-/
namespace CollatzConjecture.OriginalFourthUpperResidualBlock

open Function Filter
open OriginalTransientUpperCycleTerminal (data certified Node)
open OriginalCenteredReturnFamily (Block members)
open OriginalTransientShortPath (Transient SeedFree)
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroInheritedCallback (rowSource)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private binary node from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private descent descent_sound from Collatz.Community.Ledger.OriginalSeedClearanceTree
open private two from Collatz.Community.Ledger.OriginalPrimitiveTwoCenter
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1800

abbrev center : ℕ := 100685818
abbrev upperCenter : ℕ := 906172361

theorem transient : Transient (9*center-1) :=
  OriginalTransientShortPath.transient_of_reaches_one (by decide) (j:=125) (by decide +kernel)

private theorem seed_table : ∀ z : Fin 577, descent 19683 3 91 z.val=true := by decide +kernel

/-- The verified height bound holds for every ordinary clock. -/
theorem seed_bound {z : ℕ} (small : z ≤ 576) (j : ℕ) : T^[j] z ≤ 19682 := by
  have old : ∀ a<3, ∀ i, T^[i] a<19683 := fun a ha i=>(two (by omega : a ≤ 2) i).trans_lt (by decide)
  exact Nat.le_of_lt_succ (descent_sound old (seed_table ⟨z,by omega⟩) j)

theorem seed_free : SeedFree (9*center-1) := by
  intro z j _ price
  change 8*196609*z ≤ 906172361 at price
  exact ((seed_bound (by omega : z ≤ 576) j).trans_lt (by decide : 19682<9*center-1)).ne

/-- A whole block admits the same node and the same prescribed ternary
precision. The block's own center precision continues to grow with its scale. -/
def Family (H s B : ℕ) := B ≡ center [MOD 3^s] ∧ Node H B

def Joint (H s B : ℕ) := Family H s B ∧ Residual4 B

theorem block (H s : ℕ) : ∀ᶠ m in atTop, Block center (Family H s) m := by
  filter_upwards [eventually_ge_atTop (H+s+200)] with m bigM
  let h:=450*m
  let w:=h+21
  let L:=1000*m+109-w
  have room : w ≤ 1000*m+109 := by dsimp only [w,h];omega
  have request : H ≤ h := by dsimp only [h];omega
  have range : 1251*m ≤ 3*h := by dsimp only [h];omega
  have horizon : 1251*m+2 ≤ w+2+L+265*m := by dsimp only [L,w,h];omega
  have fee : 2*(265*m) ≤ L := by dsimp only [L,w,h];omega
  obtain ⟨b,small,bp,atBinary⟩:=binary certified w (by dsimp only [w];omega)
  obtain ⟨A,floor,originNear,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange w b center m bp small (by omega) room
  refine ⟨A,floor,originNear,?_⟩
  intro t ht
  let B:=A+stride m*t
  obtain ⟨size,bit,near,tail⟩:=positions t ht
  have wide : 154 ≤ B := calc
    _ ≤ 2^8 := by decide
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ A := floor
    _ ≤ _ := Nat.le_add_right ..
  have binaryNear : data.Near w B := Nat.modEq_zero_iff_dvd.mp
    (((bit.mul_left data.den).add_right data.intercept).trans (Nat.modEq_zero_iff_dvd.mpr atBinary))
  have nine : B%9=1 := Eq.trans (near.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))) (by decide)
  have actual := node (f:=data) (Z:=B) (h:=h) (n:=w) (e:=1251*m) (L:=L) (C:=265*m) certified
    request range le_rfl wide nine size binaryNear tail horizon (gain fee)
  have cap := (Nat.log2_lt (by omega : B≠0)).mpr size
  exact ⟨Nat.succ_le_of_lt cap,near.of_dvd (pow_dvd_pow 3 (by omega : s ≤ 10*m-1)),actual⟩

private theorem rule (H s : ℕ) : ∀ᶠ m in atTop, ∀ B : ℕ,
    B.log2+1 ≤ 1251*m → Family H s B → NoUpper B (2000*m) → Joint H s B := by
  filter_upwards with m B cap physical no
  have site:=physical.2
  exact ⟨physical,OriginalJointReturnResidual.scaled site.large le_rfl site.profile site.live
    cap (D:=0) (by omega) rfl no⟩

/-- Limiting relative share among all indices of the selected complete
blocks, for each fixed binary observation horizon and ternary precision. -/
theorem share (cz : CZRational23) (H s : ℕ) :
    Tendsto (fun m=>((members center (Family H s) (Joint H s) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide) transient seed_free (block H s) (rule H s)

theorem cofinal_address (cz : CZRational23) (H s L : ℕ) :
    ∃ B>L, B ≡ center [MOD 3^s] ∧ Node H B ∧ Residual4 B := by
  obtain ⟨B,high,⟨near,site⟩,res⟩:=OriginalCenteredReturnFamily.cofinal cz (by decide) transient seed_free
    (block H s) (rule H s) L
  exact ⟨B,high,near,site,res⟩

theorem cofinal (cz : CZRational23) (H L : ℕ) :
    ∃ B>L, B ≡ center [MOD 3^80] ∧ Node H B ∧ Residual4 B := cofinal_address cz H 80 L

private theorem off {B C A Q q : ℕ} (near : B ≡ center [MOD 3^19]) (deep : 3^19∣Q)
    (different : ¬q ≡ A*center [MOD 3^19]) : Q*C+q≠A*B := by
  intro edge
  have zero : Q*C ≡ 0 [MOD 3^19] := Nat.modEq_zero_iff_dvd.mpr (deep.mul_right C)
  have head : Q*C+q ≡ q [MOD 3^19] := by simpa using zero.add_right q
  exact different (head.symm.trans (edge ▸ near.mul_left A))

/-- Nineteen ternary digits already exclude all three old affine edges. -/
theorem no_edges {B : ℕ} (near : B ≡ center [MOD 3^19]) (C : ℕ) :
    ¬OriginalDisjointCycleChart.Edge B C ∧ ¬OriginalRepeatingMeetingChart.Edge B C ∧
      ¬OriginalTransientUpperCycleChart.Edge B C :=
  ⟨off near (pow_dvd_pow 3 (by decide : 19 ≤ 183)) (by decide +kernel),
   off near (pow_dvd_pow 3 (by decide : 19 ≤ 200)) (by decide +kernel),
   off near (pow_dvd_pow 3 (by decide : 19 ≤ 207)) (by decide +kernel)⟩

#print axioms seed_bound
#print axioms share
#print axioms cofinal
#print axioms no_edges
end CollatzConjecture.OriginalFourthUpperResidualBlock
