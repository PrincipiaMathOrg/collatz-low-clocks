import Collatz.Community.Ledger.OriginalRepeatingMeetingChart
import Collatz.Community.Ledger.OriginalCenteredReturnFamily
import Collatz.Community.Ledger.OriginalJointReturnResidual
import Collatz.Community.Ledger.OriginalRowZeroTemplateBlock

/-! # Actual row-zero survivors on the 301-step meeting cylinder

The initial raw-source slopes leave every ternary digit available for
the long odd lift. Center 10 gives jointly sparse and fourth-residual
parents at which the two original orbits already meet. -/
namespace CollatzConjecture.OriginalRepeatingMeetingResidual

open Filter Function FullHorizonOccupancy
open OriginalRepeatingMeetingChart (clock seed Phase meeting source_head)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSinglePairReduction (upper)
open OriginalCenteredReturnFamily (Block members)
open OriginalTwelveJointResidual (NoUpper)
open OriginalTransientShortPath (Transient SeedFree)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private block_bound from Collatz.Community.Ledger.OriginalRowZeroTemplateBlock
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600

def Physical (P : ℕ) : Prop := Phase P ∧ RowLive P

def Admitted (P : ℕ) : Prop := Physical P ∧ P%144=10

theorem large {P : ℕ} (phase : Phase P) : 154 ≤ P := by
  have value : P%2^clock=seed := Eq.trans (show P%2^clock=seed%2^clock from phase)
    (Nat.mod_eq_of_lt (by decide +kernel))
  exact (by decide +kernel : 154 ≤ seed).trans (value ▸ Nat.mod_le P (2^clock))

theorem profile {P : ℕ} (phase : Phase P) (ternary : P%9=1) : P%144=10 := by
  have low : P%16=10 := (phase.of_dvd (by decide +kernel : 16∣2^clock)).trans
    (by decide +kernel : seed ≡ 10 [MOD 16])
  omega

theorem sparse {P : ℕ} (good : Admitted P) : S P :=
  membership (large good.1.1) good.2 good.1.2

/-- The center is unrestricted. The same binary phase and every
original row-zero observation survive on the entire physical block. -/
theorem block (a : ℕ) : ∀ᶠ m in atTop, Block a Physical m := by
  filter_upwards [eventually_ge_atTop (10:ℕ)] with m hm
  let Q:=3^(10*m-1)
  let h:=clock+2
  let L:=1000*m+109-clock
  let q:=2^h*Q
  have qp : 0<Q := by dsimp only [Q];positivity
  have lp : clock+L=1000*m+109 := by dsimp only [L,clock];omega
  have cop : Q.Coprime (2^clock) := by dsimp only [Q];exact (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,rs,select⟩:=linear_class (b:=seed) (t:=a) qp cop
  have near:= (select r).mpr (Nat.ModEq.refl _)
  let B (s : ℕ) := seed+2^clock*(r+Q*s)
  let N:=rowSource (B 0)
  have p_line (s : ℕ) : B s=B 0+(2^clock*Q)*s := by dsimp only [B];ring
  have src (s : ℕ) : rowSource (B s)=N+q*s := by
    dsimp only [N,q,h];rw [p_line]
    have base : 0<4*B 0 := by dsimp [B];positivity
    have ord : 4*((2^clock*Q)*s)=2^(clock+2)*Q*s := by rw [pow_add];ring
    unfold rowSource;rw [Nat.mul_add,ord];omega
  have start : N<2*q := by
    have small : seed<2^clock := by decide +kernel
    have one : B 0<2^clock*Q := calc
      _ = seed+2^clock*r := by simp [B]
      _ < 2^clock+2^clock*r := Nat.add_lt_add_right small _
      _ = 2^clock*(r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rs
    have lim : 4*(2^clock*Q)=q := by dsimp only [q,h];rw [pow_add];ring
    have more := Nat.mul_lt_mul_of_pos_left one (by decide : 0<4)
    rw [lim] at more
    dsimp only [N,rowSource];omega
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q h Q L rfl (by dsimp only [Q];exact (by decide : Odd (3:ℕ)).pow)
  let A:=B l
  have high : 2^(1000*m)≤A := calc
    _ ≤ 2^(clock+L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^clock*2^L := pow_add ..
    _ ≤ 2^clock*l := Nat.mul_le_mul_left _ lo
    _ ≤ 2^clock*(Q*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ qp)
    _ ≤ A := by dsimp only [A];rw [p_line,←Nat.mul_assoc];exact Nat.le_add_left ..
  have address : A ≡ a [MOD Q] := by
    dsimp only [A];rw [p_line,show 2^clock*Q*l=Q*(2^clock*l) by ring]
    apply (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans
    simpa [B] using near
  have shift : (2^clock*Q)*2^L=stride m := by unfold stride;rw [←lp,pow_add];dsimp only [Q];ring
  have period : q*2^L=4*stride m := by rw [←shift];dsimp only [q,h];rw [pow_add];ring
  refine ⟨A,high,address,?_⟩
  intro t inside
  let s:=l+2^L*t
  have phys : A+stride m*t=B s := by dsimp only [A,s];rw [p_line,p_line,←shift];ring
  have phase : Phase (B s) := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have bound:=block_bound hm start period hi inside
  have value : rowSource (B s)<2^(1251*m) := (src s).trans_lt bound
  have bp : 0<B s := (by decide : 0<154).trans_le (large phase)
  have pos : 0<rowSource (B s) := by unfold rowSource;omega
  have cap := (Nat.log2_lt pos.ne').mpr value
  have bit : 2^L∣T^[h] (rowSource (B s))+1 := by
    rw [src]
    have split : N+q*s=(N+q*l)+2^h*(2^L*(Q*t)) := by dsimp only [s,q];ring
    rw [split,shortcutIterate_add_pow]
    have div : 2^L∣shortcutSlope h (N+q*l)*(2^L*(Q*t)) := (dvd_mul_right ..).mul_left _
    rw [show T^[h] (N+q*l)+shortcutSlope h (N+q*l)*(2^L*(Q*t))+1=
        (T^[h] (N+q*l)+1)+shortcutSlope h (N+q*l)*(2^L*(Q*t)) by omega]
    exact dvd_add tail div
  have live : Live (rowSource (B s)) := ⟨pos,full_horizon_of_odd_tail (C:=400*m) pos
    (source_head phase) bit (by dsimp only [h,L,clock] at *;omega) (gain (by dsimp only [L,clock];omega))⟩
  have old:=(live_iff_drops pos).mp live
  rw [←size_pos pos] at old
  rw [phys]
  refine ⟨?_,phase,old⟩
  apply (Nat.log2_lt bp.ne').mpr
  exact (by unfold rowSource at value;omega : B s<2^(1251*m))

theorem admitted_block {a : ℕ} (admit : a%9=1) : ∀ᶠ m in atTop, Block a Admitted m := by
  filter_upwards [block a,eventually_ge_atTop (10:ℕ)] with m run hm
  obtain ⟨A,largeA,near,rows⟩:=run
  have width : 9∣3^(10*m-1) := pow_dvd_pow 3 (by omega : 2≤10*m-1)
  have modulus : 9∣stride m := by unfold stride;exact width.trans (dvd_mul_left ..)
  refine ⟨A,largeA,near,?_⟩
  intro t ht
  obtain ⟨cap,phy⟩:=rows t ht
  have addr : A+stride m*t ≡ A [MOD 9] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr (by simpa using modulus.mul_right t) |>.symm
  have balance : (A+stride m*t)%9=1 := Eq.trans (show (A+stride m*t)%9=a%9 from addr.trans (near.of_dvd width)) admit
  exact ⟨cap,phy,profile phy.1 balance⟩

def Joint (P : ℕ) : Prop := Admitted P ∧ S P ∧ Residual4 P ∧ T^[clock] P=T^[clock] (upper P)

private theorem rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m →
    Admitted P → NoUpper P (2000*m) → Joint P := by
  filter_upwards with m P cap adm no
  exact ⟨adm,sparse adm,OriginalJointReturnResidual.scaled (large adm.1.1) le_rfl
    adm.2 adm.1.2 cap (D:=0) (by omega) rfl no,meeting adm.1.1⟩

private theorem transient : Transient (9*10-1) :=
  OriginalTransientShortPath.transient_of_reaches_one (by decide) (j:=21) (by decide +kernel)

private theorem free : SeedFree (9*10-1) := by
  intro z j pos fee
  omega

/-- The proportion is within these complete chosen physical blocks. -/
theorem share (cz : CZRational23) :
    Tendsto (fun m=>((members 10 Admitted Joint m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide) transient free (admitted_block (by decide)) rule

theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ P>L, Joint P :=
  OriginalCenteredReturnFamily.cofinal cz (by decide) transient free (admitted_block (by decide)) rule L

#print axioms block
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalRepeatingMeetingResidual
