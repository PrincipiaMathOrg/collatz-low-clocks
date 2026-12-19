import Collatz.Community.Ledger.OriginalPrimitiveTwoCenter
import Collatz.Community.Ledger.OriginalPrimitiveTwoContacts
import Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock

/-! # Two literal cheaper-pair reductions on a complete physical block

The outer ternary center allows two consecutive primitive returns. The
binary cylinder fixes two funded lower meetings and appends an odd tower
to the live source after its first 47 ordinary steps.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoBlock
open Function FullHorizonOccupancy OriginalPrimitiveTwoContacts
open OriginalPrimitiveTwoCenter (center)
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private population_cap gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
local notation "T" => shortcutStep

private abbrev c₁ : ℕ := 14703
private abbrev n₀ : ℕ := 2531954862759

private theorem parent_line (v : ℕ) : B v=center+3^16*(c₁+2^45*v) := by
  unfold B b₀ center c₁
  omega

private theorem source_line (v : ℕ) : rowSource (B v)=n₀+2^47*(3^16*v) := by
  unfold B b₀ n₀ rowSource
  omega

private theorem live {m v : ℕ} (tail : 2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1)
    (clock : (rowSource (B v)).log2+1≤1251*m) : OriginalRowZeroPrimitiveChains.RowLive (B v) := by
  let n:=rowSource (B v)
  have pos : 0<n := by dsimp only [n];rw [source_line];unfold n₀;omega
  have ph : n ≡ rowSource binarySeed [MOD 2^47] := by
    dsimp only [n]
    rw [source_line]
    exact (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl n₀)).trans (by decide +kernel)
  have before (i : ℕ) (hi : i≤47) : n≤T^[i] n :=
    prefix_no_drop (ph.of_dvd (pow_dvd_pow 2 hi)) (head i hi)
  change n.log2+1≤1251*m at clock
  have active : Live n := ⟨pos,full_horizon_of_odd_tail (C:=400*m) pos before tail (by omega) (gain (by omega))⟩
  have eq:=(live_iff_drops pos).mp active
  rw [←size_pos pos] at eq
  exact eq

private theorem capped {m N q l t : ℕ} (hm : 10 ≤ m) (start : N<2*q)
    (width : q=2^47*3^(10*m-1)) (stop : l<2*2^(1000*m+64)) (index : t<count m) :
    N+q*(l+2^(1000*m+64)*t)<2^(1251*m) := by
  let L:=1000*m+64
  let R:=WidePaidProgression.modulus m
  have pos : 0<(2:ℕ)^L := by positivity
  have fits:=population_cap (by omega : 4 ≤ m) index
  have align : 243*(q*2^L)=2^(1000*m+7)*R := by
    dsimp only [L,R,WidePaidProgression.modulus]
    rw [width,show 10*m+4=(10*m-1)+5 by omega,pow_add 3 (10*m-1) 5,
      pow_add 2 (1000*m) 64,pow_add 2 (1000*m) 7]
    ring
  have rate : q*2^L≤2^(1000*m+7)*R := by rw [←align];omega
  change l<2*2^L at stop
  change N+q*(l+2^L*t)<2^(1251*m)
  calc
    _ < q*(2+l+2^L*t) := by nlinarith only [start]
    _ ≤ q*(2^L*(t+4)) := Nat.mul_le_mul_left _ (by nlinarith only [pos,stop])
    _ ≤ 2^(1000*m+7)*(R*(t+4)) := by simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (t+4) rate
    _ ≤ 2^(1000*m+7)*2^(250*m+2) := Nat.mul_le_mul_left _ fits.le
    _ = 2^((1000*m+7)+(250*m+2)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every index of the block lies on both certified ordinary meeting
rays. The smaller label of the first edge is the larger label of the second. -/
theorem block {m : ℕ} (hm : 10 ≤ m) :
    ∃ A, 2^(1000*m)≤A ∧ A ≡ center [MOD 3^(10*m-1)] ∧
      ∀ t<count m, let P:=A+stride m*t
        P.log2+1≤1251*m ∧ ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 := by
  let M:=3^(10*m-17)
  let Q:=3^(10*m-1)
  let L:=1000*m+64
  let q:=2^47*Q
  have mp : 0<M := by dsimp only [M];positivity
  have scale : Q=3^16*M := by dsimp only [Q,M];rw [←pow_add];congr 1;omega
  have cp : M.Coprime (2^45) := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,sm,crt⟩:=linear_class (b:=c₁) (t:=0) mp cp
  obtain ⟨z,point⟩:=Nat.modEq_zero_iff_dvd.mp ((crt r).mpr Nat.ModEq.rfl)
  let param (s : ℕ):=r+M*s
  let N:=rowSource (B r)
  have source (s : ℕ) : rowSource (B (param s))=N+q*s := by
    dsimp only [N,param,q]
    rw [source_line,source_line,scale]
    ring
  have parent (s : ℕ) : B (param s)=center+Q*(z+2^45*s) := by
    rw [parent_line]
    dsimp only [param]
    rw [Nat.mul_add (2^45) r (M*s),←Nat.add_assoc,point,scale]
    ring
  have start : N<2*q := by
    have base : n₀<2^47*3^16 := by decide +kernel
    have floor:=Nat.le_mul_of_pos_right (2^47*3^16) mp
    have price:=Nat.mul_lt_mul_of_pos_left sm (by positivity : 0<(2:ℕ)^47*3^16)
    dsimp only [N,q]
    rw [source_line,scale]
    nlinarith only [base,floor,price]
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q 47 Q L rfl (by dsimp only [Q];exact (by decide : Odd (3:ℕ)).pow)
  let A:=B (param l)
  have low : 2^(1000*m)≤A := calc
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by dsimp only [L];omega)
    _ ≤ l := lo
    _ ≤ 2^45*l := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ Q*(z+2^45*l) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by dsimp only [Q];positivity))
    _ ≤ A := by dsimp only [A];rw [parent];omega
  have near : A ≡ center [MOD Q] := by dsimp only [A];rw [parent];exact Nat.add_modulus_mul_modEq_iff.mpr rfl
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
  refine ⟨?_,param s,rfl,edges _ (live bit size)⟩
  apply (Nat.log2_lt (by unfold B b₀;omega : B (param s)≠0)).mpr
  have bound : rowSource (B (param s))<2^(1251*m) := by rw [source];exact sz
  unfold rowSource at bound
  omega

#print axioms block
end CollatzConjecture.OriginalPrimitiveTwoBlock
