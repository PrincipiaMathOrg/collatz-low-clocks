import Collatz.Community.Ledger.OriginalVariableBinaryTerminalBlock
import Collatz.Community.Ledger.OriginalCenteredReturnFamily
import Collatz.Community.Ledger.OriginalJointReturnResidual

/-! # Physical original-pair descents with independent clocks separated

A stationary affine balance transmits both original arms and preserves
a nonfalling raw-source prefix. A dyadic residue distinguishes the two
ordinary orbits up to the chosen depth. The positive terminal is
centered at 10 in the ternary coordinate at every depth. -/
namespace CollatzConjecture.OriginalSeparatedCycleBlocks

open Function Filter FullHorizonOccupancy
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalTwelveJointResidual (NoUpper)
open OriginalCenteredReturnFamily (Block members)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000

structure Parameters where
  period : ℕ
  odds : ℕ
  intercept : ℕ
  loss : ℕ

namespace Parameters
def den (f : Parameters) := 3^f.odds-2^f.period
def mass (f : Parameters) (Z : ℕ) := f.den*Z+f.intercept
def Near (f : Parameters) (n Z : ℕ) := 2^n∣f.mass Z
def Edge (f : Parameters) (P C : ℕ) := 3^f.odds*C+f.intercept=2^f.period*P
/-- The parent of an integral affine edge is automatically admitted when
its fixed ternary digits have the physical value one. -/
theorem admitted_of_residues (f : Parameters) (zero : 3^f.odds ≡ 0 [MOD 9])
    (same : f.intercept ≡ 2^f.period [MOD 9]) {P C : ℕ} (edge : f.Edge P C) : P%9=1 := by
  have left : 3^f.odds*C+f.intercept ≡ 2^f.period*1 [MOD 9] := by
    simpa using ((zero.mul_right C).add same)
  rw [show 3^f.odds*C+f.intercept=2^f.period*P from edge] at left
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right _) left
end Parameters

def Separate (B h : ℕ) : Prop := ∀ i ≤ h, ∀ j ≤ h, T^[i] B≠T^[j] (upper B)

structure Certified (f : Parameters) (lo : ℕ := 2) (up : ℕ := 0) : Prop where
  loss : 4 ≤ f.loss
  expands : 2^f.period<3^f.odds
  ceiling : 3^f.odds ≤ 2*2^f.period
  intercept_bound : f.intercept ≤ 154*2^f.period
  binary_unit : Nat.Coprime 2 f.den
  binary_ten : f.Near 4 10
  admitted : ∀ {P C}, f.Edge P C → P%9=1
  lower : ∀ {P C}, f.Edge P C → f.Near 4 P → T^[f.period+lo] C=T^[lo] P
  upper_return : ∀ {P C}, f.Edge P C → f.Near 4 P → T^[f.period+up] (upper C)=T^[up] (upper P)
  raw_prefix : ∀ {P n}, f.Near n P → ∀ i ≤ n+2, rowSource P ≤ T^[i] (rowSource P)
  separation : ∀ {P h}, 0<P → f.Near (h+f.loss) P → Separate P h

variable {lo up : ℕ}

private theorem narrow {f : Parameters} {d e Z : ℕ} (near : f.Near e Z) (le : d ≤ e) : f.Near d Z :=
  (pow_dvd_pow 2 le).trans near

private theorem dyadic_ten {f : Parameters} (cert : Certified f lo up) {Z} (near : f.Near 4 Z) : Z%16=10 := by
  have same : f.den*Z+f.intercept ≡ f.den*10+f.intercept [MOD 2^4] :=
    (Nat.modEq_zero_iff_dvd.mpr near).trans (Nat.modEq_zero_iff_dvd.mpr cert.binary_ten).symm
  exact Nat.ModEq.cancel_left_of_coprime (cert.binary_unit.pow_left 4) (Nat.ModEq.add_right_cancel' f.intercept same)

private theorem binary {f : Parameters} (cert : Certified f lo up) (e : ℕ) (enough : 4 ≤ e) :
    ∃ b<2^e, 0<b ∧ f.Near e b := by
  obtain ⟨b,small,sel⟩:=linear_class (b:=f.intercept) (t:=0) (by positivity) (cert.binary_unit.pow_left e)
  have eqn:=Nat.modEq_zero_iff_dvd.mp ((sel b).mpr (Nat.ModEq.refl _))
  have phase : f.Near e b := by simpa only [Parameters.Near,Parameters.mass,Nat.add_comm] using eqn
  have low:=dyadic_ten cert (narrow phase enough)
  exact ⟨b,small,by omega,phase⟩

private theorem parent {f : Parameters} (cert : Certified f lo up) {Z n : ℕ} (depth : f.Near (f.period+n) Z) :
    ∃ P, f.Edge P Z ∧ f.Near n P := by
  obtain ⟨v,eqn⟩:=depth
  let t:=2^n*v
  have scaled : f.mass Z=2^f.period*t := by rw [eqn,pow_add];dsimp only [t];ring
  have gain : f.den+2^f.period=3^f.odds := Nat.sub_add_cancel cert.expands.le
  let P:=Z+t
  have edge : f.Edge P Z := calc
    3^f.odds*Z+f.intercept = 2^f.period*Z+f.mass Z := by unfold Parameters.mass;rw [←gain];ring
    _ = 2^f.period*P := by rw [scaled];dsimp only [P];ring
  refine ⟨P,edge,3^f.odds*v,?_⟩
  calc
    f.mass P = f.mass Z+f.den*t := by dsimp only [P,Parameters.mass];ring
    _ = 3^f.odds*t := by rw [scaled,←gain];ring
    _ = _ := by dsimp only [t];ring

theorem bounds {f : Parameters} (cert : Certified f lo up) {P C : ℕ} (edge : f.Edge P C) (large : 154 ≤ C) :
    C<P ∧ P ≤ 4*C := by
  have ep : 0<(2:ℕ)^f.period := by positivity
  have cp : 0<C := by omega
  have fee := (cert.intercept_bound.trans (Nat.mul_le_mul_right _ large))
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^f.period)
    calc
      _ < 3^f.odds*C := Nat.mul_lt_mul_of_pos_right cert.expands cp
      _ ≤ _ := (Nat.le_add_right _ f.intercept).trans_eq edge
  · apply Nat.le_of_mul_le_mul_left _ ep
    calc
      2^f.period*P = 3^f.odds*C+f.intercept := edge.symm
      _ ≤ (2*2^f.period)*C+C*2^f.period := Nat.add_le_add (Nat.mul_le_mul_right _ cert.ceiling) fee
      _ ≤ 2^f.period*(4*C) := by nlinarith only [Nat.zero_le (2^f.period*C)]

/-- The separation square covers both requested clocks and one third
of this actual label's own bit length. -/
structure Node (f : Parameters) (H B : ℕ) : Prop where
  large : 154 ≤ B
  profile : B%144=10
  near : f.Near 4 B
  live : RowLive B
  separated : Separate B (max H ((B.log2+1)/3))
  address : f.Near (max H ((B.log2+1)/3)+f.loss) B

theorem Node.sparse {f H B} (node : Node f H B) : S B := membership node.large node.profile node.live
theorem Node.rank {f H B} (node : Node f H B) : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse node.sparse

inductive Run (f : Parameters) (H : ℕ) : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (last : Node f H Z) : Run f H 0 Z Z
  | succ {k P C Z} (first : Node f H P) (edge : f.Edge P C) (tail : Run f H k C Z) : Run f H (k+1) P Z

theorem Run.first {f H k P Z} (way : Run f H k P Z) : Node f H P := by cases way <;> assumption
theorem Run.last {f H k P Z} (way : Run f H k P Z) : Node f H Z := by induction way <;> assumption

theorem rank_step {f : Parameters} (cert : Certified f lo up) {H P C} (outer : Node f H P) (inner : Node f H C)
    (edge : f.Edge P C) : V C<V P := by rw [outer.rank,inner.rank];exact (bounds cert edge inner.large).1

theorem Run.ordered {f : Parameters} (cert : Certified f lo up) {H k P Z} (way : Run f H k P Z) : Z ≤ P := by
  induction way with
  | zero => rfl
  | succ root edge tail ih => exact ih.trans (bounds cert edge tail.first.large).1.le

theorem Run.strict_rank {f : Parameters} (cert : Certified f lo up) {H k P Z} (way : Run f H (k+1) P Z) :
    V Z<V P := by
  cases way with
  | succ root edge tail =>
    rw [tail.last.rank,root.rank]
    exact (tail.ordered cert).trans_lt (bounds cert edge tail.first.large).1

private theorem carry {f : Parameters} {H k P Z : ℕ} (way : Run f H k P Z) (arm : ℕ→ℕ) (offset : ℕ)
    (returns : ∀ {B C}, f.Edge B C → f.Near 4 B → T^[f.period+offset] (arm C)=T^[offset] (arm B)) :
    T^[f.period*k+offset] (arm Z)=T^[offset] (arm P) := by
  induction way with
  | zero => simp
  | @succ k P C Z root edge tail ih =>
    rw [show f.period*(k+1)+offset=f.period+(f.period*k+offset) by rw [Nat.mul_succ];omega,
      iterate_add_apply,ih,←iterate_add_apply,returns edge root.near]

theorem Run.upper_clock {f : Parameters} (cert : Certified f lo up) {H k P Z} (way : Run f H k P Z) :
    T^[f.period*k+up] (OriginalSinglePairReduction.upper Z)=T^[up] (OriginalSinglePairReduction.upper P) :=
  carry way OriginalSinglePairReduction.upper up cert.upper_return

theorem Run.lower_clock {f : Parameters} (cert : Certified f lo up) {H k P Z} (way : Run f H k P Z) :
    T^[f.period*k+lo] Z=T^[lo] P := carry way id lo cert.lower

theorem Run.upper {f : Parameters} (cert : Certified f) {H k P Z} (way : Run f H k P Z) :
    T^[f.period*k] (OriginalSinglePairReduction.upper Z)=OriginalSinglePairReduction.upper P :=
  way.upper_clock cert

theorem Run.lower {f : Parameters} (cert : Certified f) {H k P Z} (way : Run f H k P Z) :
    T^[f.period*k+2] Z=T^[2] P := way.lower_clock cert

private theorem append {f H k P C Z} (chain : Run f H k P C) (edge : f.Edge C Z) (endNode : Node f H Z) :
    Run f H (k+1) P Z := by
  induction chain with
  | zero c => exact .succ c edge (.zero endNode)
  | succ root earlier _ ih => exact .succ root earlier (ih edge)

private theorem raw_return {f : Parameters} (cert : Certified f lo up) {C Z} (edge : f.Edge C Z)
    (phase : f.Near 4 C) (n : ℕ) (enough : up ≤ n) :
    T^[(f.period+n)+2] (rowSource Z)=T^[n+2] (rowSource C) := by
  calc
    _ = T^[n-up] (T^[f.period+up] (T^[2] (rowSource Z))) := by
      rw [←iterate_add_apply,←iterate_add_apply]
      exact congrArg (fun j : ℕ=>T^[j] (rowSource Z)) (by omega)
    _ = T^[n-up] (T^[up] (upper C)) := by rw [source_upper,cert.upper_return edge phase]
    _ = T^[n-up] (T^[up] (T^[2] (rowSource C))) := by rw [source_upper]
    _ = _ := by
      rw [←iterate_add_apply,←iterate_add_apply]
      exact congrArg (fun j : ℕ=>T^[j] (rowSource C)) (by omega)

private theorem node {f : Parameters} (cert : Certified f lo up) {H Z h n e L C : ℕ}
    (requested : H ≤ h) (range : e ≤ 3*h) (address : h+f.loss ≤ n)
    (big : 154 ≤ Z) (admit : Z%9=1) (size : Z<2^e) (near : f.Near n Z)
    (tail : 2^L∣T^[n+2] (rowSource Z)+1)
    (horizon : e+2 ≤ n+2+L+C) (paid : 2^(L+C) ≤ 3^L) : Node f H Z := by
  have zp : 0<Z := by omega
  have rawpos : 0<rowSource Z := by unfold rowSource;omega
  have rawsize : rowSource Z<2^(e+2) := calc
    rowSource Z ≤ 4*Z := Nat.sub_le ..
    _ < 4*2^e := Nat.mul_lt_mul_of_pos_left size (by decide)
    _ = _ := by rw [pow_add];ring
  have rawbound := (Nat.log2_lt rawpos.ne').mpr rawsize
  have live : Live (rowSource Z) := ⟨rawpos,full_horizon_of_odd_tail rawpos (cert.raw_prefix near) tail
      (by omega) paid⟩
  have cash:=(live_iff_drops rawpos).mp live
  rw [←size_pos rawpos] at cash
  have tern:=cert.loss
  have phase : f.Near 4 Z := narrow near (by omega)
  have low:=dyadic_ten cert phase
  have zbound:=(Nat.log2_lt zp.ne').mpr size
  have sep:=cert.separation zp (narrow near address)
  exact ⟨big,by omega,phase,cash,(fun i hi j hj=>sep i (by omega) j (by omega)),narrow near (by omega)⟩

private theorem build {f : Parameters} (cert : Certified f lo up) (k H h e L C Z : ℕ)
    (requested : H ≤ h) (range : e+2*k ≤ 3*h)
    (big : 154 ≤ Z) (admit : Z%9=1) (size : Z<2^e) (near : f.Near (f.period*k+(h+max f.loss up)) Z)
    (tail : 2^L∣T^[f.period*k+(h+max f.loss up)+2] (rowSource Z)+1)
    (horizon : e+2*k+2 ≤ h+max f.loss up+2+L+C) (paid : 2^(L+C) ≤ 3^L) : ∃ P, Run f H k P Z := by
  induction k generalizing e Z with
  | zero =>
    refine ⟨Z,.zero (node cert requested (by omega) (Nat.add_le_add_left (Nat.le_max_left f.loss up) h)
      big admit size (by simpa using near) (by simpa using tail) (by omega) paid)⟩
  | succ k ih =>
    let n:=f.period*k+(h+max f.loss up)
    have next : f.period*(k+1)+(h+max f.loss up)=f.period+n := by dsimp only [n];rw [Nat.mul_succ];omega
    have enda:=node cert requested (by omega : e ≤ 3*h) (by omega : h+f.loss ≤ f.period*(k+1)+(h+max f.loss up)) big admit size near tail (by omega) paid
    obtain ⟨B,edge,bNear⟩:=parent cert (next ▸ near)
    obtain ⟨less,upperPrice⟩:=bounds cert edge big
    have sz : B<2^(e+2) := calc
      B ≤ 4*Z := upperPrice
      _ < 4*2^e := Nat.mul_lt_mul_of_pos_left size (by decide)
      _ = _ := by rw [pow_add];ring
    have digits:=cert.loss
    have phase : f.Near 4 B := narrow bNear (by dsimp only [n];omega)
    have longer:=raw_return cert edge phase n (by dsimp only [n];omega)
    rw [next,longer] at tail
    obtain ⟨P,previous⟩:=ih (e+2) B (by omega) (big.trans less.le) (cert.admitted edge) sz bNear tail (by omega)
    exact ⟨P,append previous edge enda⟩

def Family (f : Parameters) (k H Z : ℕ) : Prop := ∃ P, Run f H k P Z

def Joint (f : Parameters) (k H Z : ℕ) : Prop := Family f k H Z ∧ Residual4 Z

/-- The construction reserves 450m ordinary steps for separate lower
and upper orbits. The terminal ternary center stays 10 at every depth. -/
theorem block {f : Parameters} (cert : Certified f lo up) (k H : ℕ) :
    ∀ᶠ m in atTop, Block 10 (Family f k H) m := by
  filter_upwards [eventually_ge_atTop (f.period*k+k+H+max f.loss up+10)] with m room
  let h:=450*m
  let w:=f.period*k+(h+max f.loss up)
  let L:=1000*m+109-w
  have loss:=cert.loss
  have window : w ≤ 1000*m+109 := by dsimp only [w,h];omega
  obtain ⟨b,small,bp,binary⟩:=binary cert w (by dsimp only [w,h];omega)
  obtain ⟨A,high,near,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange w b 10 m bp small (by omega) window
  refine ⟨A,high,near,?_⟩
  intro t ht
  let Z:=A+stride m*t
  obtain ⟨size,bit,address,tail⟩:=positions t ht
  have zbit : Z ≡ b [MOD 2^w] := bit
  have depth : f.Near w Z := Nat.modEq_zero_iff_dvd.mp
    (((zbit.mul_left f.den).add_right f.intercept).trans (Nat.modEq_zero_iff_dvd.mpr binary))
  have phase : Z%9=1 := address.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))
  have wide : 154 ≤ Z := calc
    154 ≤ 2^8 := by decide
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ A := high
    _ ≤ Z := Nat.le_add_right .. 
  have scaled := build cert k H h (1251*m) L (265*m) Z (by dsimp only [h];omega)
    (by dsimp only [h];omega) wide phase size depth tail
    (by dsimp only [h,L,w];omega) (gain (by dsimp only [L,w,h];omega))
  exact ⟨(Nat.log2_lt (by omega : Z≠0)).mpr size,scaled⟩

private theorem rule {f : Parameters} (k H : ℕ) : ∀ᶠ m in atTop, ∀ Z : ℕ,
    Z.log2+1 ≤ 1251*m → Family f k H Z → NoUpper Z (2000*m) → Joint f k H Z := by
  filter_upwards with m Z cap ⟨P,way⟩ no
  have endNode:=way.last
  exact ⟨⟨P,way⟩,OriginalJointReturnResidual.scaled endNode.large le_rfl endNode.profile endNode.live
    cap (D:=0) (by omega) rfl no⟩

private theorem transient : OriginalTransientShortPath.Transient (9*10-1) :=
  OriginalTransientShortPath.transient_of_reaches_one (by decide) (j:=21) (by decide +kernel)

private theorem free : OriginalTransientShortPath.SeedFree (9*10-1) := by intro z j pos fee;omega

theorem share {f : Parameters} (cert : Certified f lo up) (cz : CZRational23) (k H : ℕ) :
    Tendsto (fun m=>((members 10 (Family f k H) (Joint f k H) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide) transient free (block cert k H) (rule k H)

theorem cofinal {f : Parameters} (cert : Certified f lo up) (cz : CZRational23) (k H L : ℕ) :
    ∃ P Z, L<Z ∧ Run f H k P Z ∧ Residual4 Z := by
  obtain ⟨Z,big,⟨P,way⟩,res⟩:=OriginalCenteredReturnFamily.cofinal cz (by decide) transient free
    (block cert k H) (rule k H) L
  exact ⟨P,Z,big,way,res⟩

#print axioms block
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalSeparatedCycleBlocks
