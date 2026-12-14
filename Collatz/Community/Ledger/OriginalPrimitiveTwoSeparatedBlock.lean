import Collatz.Community.Ledger.OriginalPrimitiveTwoMeetingBarrier
import Collatz.Community.Ledger.OriginalPrimitiveTwoResidual

/-! # Two consecutive reductions beyond all three independent clock squares

Every sufficiently large physical block retains the divisibility used to
establish the shared lower orbit's cycle through one. The upper visitor
estimate then gives the original fourth residual at all three parents.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoSeparatedBlock

open Function Filter FullHorizonOccupancy OriginalPrimitiveTwoContacts
open OriginalPrimitiveTwoCenter (center)
open OriginalPrimitiveTwoMeetingBarrier (Separated)
open OriginalCenteredReturnFamily (Block members)
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private c₁ n₀ source_line capped live from Collatz.Community.Ledger.OriginalPrimitiveTwoBlock
open private rule twice bound_terminal from Collatz.Community.Ledger.OriginalPrimitiveTwoResidual
local notation "T" => shortcutStep
set_option Elab.async false

/-- The physical construction retains the upper odd tower in its conclusion. -/
theorem block_from {a u k₀ m : ℕ} (seed : B u=a+3^16*k₀) (hm : 10 ≤ m)
    (start_index : u < 3^(10*m-17)) :
    ∃ A, 2^(1000*m)≤A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
      ∀ t<count m, let P:=A+stride m*t
        P.log2+1≤1251*m ∧ ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 ∧
          2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1 := by
  let M:=3^(10*m-17)
  let Q:=3^(10*m-1)
  let L:=1000*m+64
  let q:=2^47*Q
  have mp : 0<M := by dsimp only [M];positivity
  have scale : Q=3^16*M := by dsimp only [Q,M];rw [←pow_add];congr 1;omega
  have cp : M.Coprime (2^45) := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,sm,crt⟩:=linear_class (b:=k₀) (t:=0) mp cp
  obtain ⟨z,point⟩:=Nat.modEq_zero_iff_dvd.mp ((crt r).mpr Nat.ModEq.rfl)
  let param (s : ℕ):=u+(r+M*s)
  let N:=rowSource (B (u+r))
  have source (s : ℕ) : rowSource (B (param s))=N+q*s := by
    dsimp only [N,param,q]
    rw [source_line,source_line,scale]
    ring
  have parent (s : ℕ) : B (param s)=a+Q*(z+2^45*s) := by
    have line (v : ℕ) : B (u+v)=a+3^16*(k₀+2^45*v) := by
      rw [show B (u+v)=B u+(2^45*3^16)*v by unfold B;ring,seed];ring
    dsimp only [param]
    rw [line]
    rw [Nat.mul_add (2^45) r (M*s),←Nat.add_assoc,point,scale]
    ring
  have start : N<2*q := by
    have base : n₀<2^47*3^16 := by decide +kernel
    have start_small : u<M := start_index
    have price:=Nat.mul_le_mul_left (2^47*3^16) (show u+r+1≤2*M by omega)
    dsimp only [N,q]
    rw [source_line,scale]
    nlinarith only [base,price]
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q 47 Q L rfl (by dsimp only [Q];exact (by decide : Odd (3:ℕ)).pow)
  let A:=B (param l)
  have low : 2^(1000*m)≤A := calc
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by dsimp only [L];omega)
    _ ≤ l := lo
    _ ≤ 2^45*l := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ Q*(z+2^45*l) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by dsimp only [Q];positivity))
    _ ≤ A := by dsimp only [A];rw [parent];omega
  have near : A ≡ a [MOD Q] := by dsimp only [A];rw [parent];exact Nat.add_modulus_mul_modEq_iff.mpr rfl
  have step : stride m=(Q*2^45)*2^L := by
    unfold stride
    rw [show 1000*m+109=45+L by dsimp only [L];omega,pow_add]
    dsimp only [Q]
    ring
  refine ⟨A,low,near,?_⟩
  intro t inside
  let s:=l+2^L*t
  have eqn : A+stride m*t=B (param s) := by dsimp only [A,s];rw [parent,parent,step];ring
  have sz:=capped hm start rfl hi inside
  have sp : 0<rowSource (B (param s)) := by rw [source_line];unfold n₀;omega
  have size : (rowSource (B (param s))).log2+1≤1251*m :=
    (Nat.log2_lt sp.ne').mpr (by rw [source];exact sz)
  have bit : 2^L ∣ T^[47] (rowSource (B (param s)))+1 := by
    rw [source]
    have shift : N+q*s=(N+q*l)+2^47*(2^L*(Q*t)) := by dsimp only [s,q];ring
    rw [shift,shortcutIterate_add_pow]
    have dvd : 2^L ∣ shortcutSlope 47 (N+q*l)*(2^L*(Q*t)) := (dvd_mul_right ..).mul_left _
    rw [show T^[47] (N+q*l)+shortcutSlope 47 (N+q*l)*(2^L*(Q*t))+1=
      (T^[47] (N+q*l)+1)+shortcutSlope 47 (N+q*l)*(2^L*(Q*t)) by omega]
    exact dvd_add tail dvd
  rw [eqn]
  obtain ⟨first,second⟩:=edges _ (live bit size)
  refine ⟨?_,param s,rfl,first,second,bit⟩
  apply (Nat.log2_lt (by unfold B b₀;omega : B (param s)≠0)).mpr
  have bound : rowSource (B (param s))<2^(1251*m) := by rw [source];exact sz
  unfold rowSource at bound
  omega

theorem block_at {a k₀ m : ℕ} (seed : b₀=a+3^16*k₀) (hm : 10 ≤ m) :
    ∃ A, 2^(1000*m)≤A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
      ∀ t<count m, let P:=A+stride m*t
        P.log2+1≤1251*m ∧ ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 ∧
          2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1 :=
  block_from (u:=0) (by simpa only [B,Nat.mul_zero,Nat.add_zero] using seed) hm (by positivity)

theorem block_tail {m : ℕ} (hm : 10 ≤ m) :
    ∃ A, 2^(1000*m)≤A ∧ A ≡ center [MOD 3^(10*m-1)] ∧
      ∀ t<count m, let P:=A+stride m*t
        P.log2+1≤1251*m ∧ ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 ∧
          2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1 :=
  block_at (k₀:=c₁) (by decide +kernel) hm

def Squares (P : ℕ) : Prop :=
  ∀ v, P=B v → Separated (B v) ∧ Separated (C v) ∧ Separated (D v)

def Reserve (P : ℕ) : Prop := ∀ v, P=B v → ∃ g : ℕ,
  (B v).log2+1≤1251*g ∧ 2^(1000*g+64) ∣ T^[47] (rowSource (B v))+1

def Physical (P : ℕ) := OriginalPrimitiveTwoResidual.Physical P ∧ Squares P ∧ Reserve P

def Joint (P : ℕ) := OriginalPrimitiveTwoResidual.Joint P ∧ Squares P ∧ Reserve P

theorem blocks_from {a u k₀ : ℕ} (seed : B u=a+3^16*k₀) : ∀ᶠ m in atTop, Block a Physical m := by
  filter_upwards [eventually_ge_atTop (10:ℕ),eventually_ge_atTop u] with m hm hu
  have fits : u<3^(10*m-17) := (Nat.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : u ≤ 10*m-17))
  obtain ⟨A,large,address,all⟩:=block_from seed hm fits
  refine ⟨A,large,address,?_⟩
  intro t ht
  obtain ⟨cap,v,eqn,first,second,tail⟩:=all t ht
  have bv:=(eqn ▸ cap : (B v).log2+1≤1251*m)
  have same {w : ℕ} (hw : A+stride m*t=B w) : v=w := by
    have both:=eqn.symm.trans hw
    unfold B at both
    omega
  refine ⟨cap,⟨v,eqn,first,second⟩,?_,?_⟩
  · rintro w hw
    obtain rfl:=same hw
    exact OriginalPrimitiveTwoMeetingBarrier.triple bv first second tail
  · rintro w hw
    obtain rfl:=same hw
    exact ⟨m,bv,tail⟩

theorem blocks_at {a k₀ : ℕ} (seed : b₀=a+3^16*k₀) : ∀ᶠ m in atTop, Block a Physical m :=
  blocks_from (u:=0) (by simpa only [B,Nat.mul_zero,Nat.add_zero] using seed)

theorem blocks : ∀ᶠ m in atTop, Block center Physical m :=
  blocks_at (k₀:=c₁) (by decide +kernel)

private theorem apply_rule : ∀ᶠ m in atTop, ∀ P : ℕ,
    P.log2+1≤1251*m → Physical P → NoUpper P (2000*m) → Joint P := by
  filter_upwards [rule] with m use_rule
  intro P cap h no
  exact ⟨use_rule P cap h.1 no,h.2⟩

theorem share (cz : CZRational23) :
    Tendsto (fun m=>((members center Physical Joint m).card:ℝ)/count m) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide +kernel) OriginalPrimitiveTwoCenter.transient
    OriginalPrimitiveTwoCenter.seed_free blocks apply_rule

/-- All three genuine sparse original labels exceed any prescribed bound.
The two return edges still have short literal contacts between labels,
and every self-comparison misses its independent bit horizons. -/
theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ v,
    L<D v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 ∧
    Residual4 (B v) ∧ Residual4 (C v) ∧ Residual4 (D v) ∧
    Separated (B v) ∧ Separated (C v) ∧ Separated (D v) := by
  obtain ⟨P,big,⟨v,eqn,first,second,rb,rc,rd⟩,squares,_⟩:=
    OriginalCenteredReturnFamily.cofinal cz (a:=center) (W:=Physical) (G:=Joint)
      (by decide +kernel) OriginalPrimitiveTwoCenter.transient OriginalPrimitiveTwoCenter.seed_free
      blocks apply_rule (4*L)
  have small:=bound_terminal (eqn ▸ big) (twice first.balance first.large) (twice second.balance second.large)
  exact ⟨v,small,first,second,rb,rc,rd,squares v eqn⟩

/-- A meeting, whenever it occurs, has at least one clock strictly beyond
the bit length of the parent. -/
theorem beyond {P i j : ℕ} (square : Separated P)
    (hit : T^[i] P=T^[j] (upper P)) : P.log2 + 1 < max i j := by
  by_contra! early
  have left:=le_trans (le_max_left i j) early
  have right:=le_trans (le_max_right i j) early
  exact (square i left j right).ne hit

#print axioms block_from
#print axioms share
#print axioms cofinal
#print axioms beyond
end CollatzConjecture.OriginalPrimitiveTwoSeparatedBlock
