import Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
import Collatz.Community.Ledger.WidePaidEnumeration

/-! # Full physical blocks on the paid twelve-step return

At every sufficiently large scale the entire published range of consecutive
indices can be put on the paid twelve-return cylinder. The first 58 source
steps never decrease the starting value. The next 1000m+53 steps are odd
for every index in the block and pay for all remaining halvings through
each individual binary horizon.
-/
namespace CollatzConjecture.OriginalRowZeroTwelvePaidBlock
open Function FullHorizonOccupancy
open OriginalRowZeroTwelveReturn (B)
open OriginalRowZeroTwelvePaired (paid Reduction paid_clock)
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private paid_head from Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
open private count_bound from Collatz.Community.Ledger.WidePaidProgression
local notation "T" => shortcutStep

private theorem parent_line (v : ℕ) :
    B (paid v)=8776+3^10*(63365781947179586+2^56*v) := by
  unfold B paid
  omega

private theorem source_line (v : ℕ) :
    rowSource (B (paid v))=14966744232796029529959+2^58*(3^10*v) := by
  unfold rowSource B paid
  omega

private theorem population_cap {t m : ℕ} (hm : 4 ≤ m) (ht : t<count m) :
    WidePaidProgression.modulus m*(t+4)<2^(250*m+2) := by
  have inside := (WidePaidEnumeration.term_lt_iff hm).mpr ht
  unfold WidePaidEnumeration.term WidePaidEnumeration.upper at inside
  have reserve:=count_bound hm
  unfold WidePaidProgression.firstBound at reserve
  have four : 4≤2^(200*m) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤200*m)
  have endcap:=(Nat.mul_le_mul_left (WidePaidProgression.modulus m) four).trans reserve
  rw [Nat.mul_add,show 250*m+2=(250*m+1)+1 by omega,pow_succ,pow_succ]
  rw [pow_succ] at inside
  omega

private theorem gain {h f : ℕ} (room : 2*f≤h) : 2^(h+f)≤3^h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [show 2*f+d+f=3*f+d by omega,pow_add,pow_mul,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^3≤3^2) f)
    (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) d)

private theorem all_live {m v : ℕ} (tail : 2^(1000*m+53) ∣ T^[58] (rowSource (B (paid v)))+1)
    (clock : (rowSource (B (paid v))).log2+1≤1300*m) : Live (rowSource (B (paid v))) := by
  let n:=rowSource (B (paid v))
  have pos : 0<n := by dsimp only [n]; rw [source_line]; omega
  have base : rowSource (B 3960361371698723)=14966744232796029529959 := by decide
  have near : n ≡ rowSource (B 3960361371698723) [MOD 2^58] := by
    dsimp only [n]
    rw [source_line,base]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have head (i : ℕ) (early : i≤58) : n≤T^[i] n :=
    prefix_no_drop (near.of_dvd (pow_dvd_pow 2 early)) (paid_head i early)
  exact ⟨pos,full_horizon_of_odd_tail (C:=400*m) pos head tail (by omega) (gain (by omega))⟩

private theorem source_bound {m N q l t : ℕ} (hm : 10 ≤ m) (start : N<2*q)
    (width : q=2^58*3^(10*m-1)) (head : l<2*2^(1000*m+53))
    (inside : t<count m) :
    N+q*(l+2^(1000*m+53)*t)<2^(1251*m) := by
  let L:=1000*m+53
  have p : 0<(2:ℕ)^L := by positivity
  let D:=WidePaidProgression.modulus m
  have fit := population_cap (by omega : 4 ≤ m) inside
  have align : 243*(q*2^L)=2^(1000*m+7)*D := by
    dsimp only [D,L,WidePaidProgression.modulus]
    rw [width,show 10*m+4=(10*m-1)+5 by omega,pow_add 3 (10*m-1) 5,
      pow_add 2 (1000*m) 53,pow_add 2 (1000*m) 7]
    ring
  have rate : q*2^L≤2^(1000*m+7)*D := by rw [←align]; omega
  change N+q*(l+2^L*t)<2^(1251*m)
  change l<2*2^L at head
  calc
    _ < q*(2+l+2^L*t) := by nlinarith only [start]
    _ ≤ q*(2^L*(t+4)) := Nat.mul_le_mul_left _ (by nlinarith only [p,head])
    _ ≤ 2^(1000*m+7)*(D*(t+4)) := by simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (t+4) rate
    _ ≤ 2^(1000*m+7)*2^(250*m+2) := Nat.mul_le_mul_left _ fit.le
    _ = 2^((1000*m+7)+(250*m+2)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every member has a genuine lower-rank original comparison and a live
row-zero source. The length and stride are exactly those of the published
wide block. -/
theorem block {m : ℕ} (hm : 10 ≤ m) :
    ∃ A, 2^(1000*m)≤A ∧ A ≡ 8776 [MOD 3^(10*m-1)] ∧
      ∀ t<count m, let P:=A+stride m*t
        P.log2+1≤1251*m ∧ ∃ v, P=B (paid v) ∧ Reduction (paid v) := by
  let M:=3^(10*m-11)
  let Q:=3^(10*m-1)
  let L:=1000*m+53
  let q:=2^58*Q
  have mp : 0<M := by dsimp only [M]; positivity
  have scale : Q=3^10*M := by dsimp only [Q,M]; rw [←pow_add]; congr 1; omega
  have cop : M.Coprime (2^56) := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,small,crt⟩ := linear_class (b:=63365781947179586) (t:=0) mp cop
  obtain ⟨z,point⟩ := Nat.modEq_zero_iff_dvd.mp ((crt r).mpr Nat.ModEq.rfl)
  let param (s : ℕ):=r+M*s
  let N:=rowSource (B (paid r))
  have source (s : ℕ) : rowSource (B (paid (param s)))=N+q*s := by
    dsimp only [N,param,q]
    rw [source_line,source_line,scale]
    ring
  have parent (s : ℕ) : B (paid (param s))=8776+Q*(z+2^56*s) := by
    rw [parent_line]
    dsimp only [param]
    rw [Nat.mul_add (2^56) r (M*s),←Nat.add_assoc,point,scale]
    ring
  have start : N<2*q := by
    have base : 14966744232796029529959 < 2^58*3^10 := by decide
    have floor:=Nat.le_mul_of_pos_right (2^58*3^10) mp
    have price:=Nat.mul_lt_mul_of_pos_left small (by positivity : 0<(2:ℕ)^58*3^10)
    dsimp only [N,q]
    rw [source_line,scale]
    nlinarith only [base,floor,price]
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q 58 Q L rfl (by dsimp only [Q]; exact (by decide : Odd (3:ℕ)).pow)
  let A:=B (paid (param l))
  have low : 2^(1000*m)≤A := calc
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by dsimp only [L];omega)
    _ ≤ l := lo
    _ ≤ 2^56*l := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ Q*(z+2^56*l) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by dsimp only [Q];positivity))
    _ ≤ A := by dsimp only [A]; rw [parent];omega
  have near : A ≡ 8776 [MOD Q] := by
    dsimp only [A]
    rw [parent]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have step : stride m=(Q*2^56)*2^L := by
    unfold stride
    rw [show 1000*m+109=56+L by dsimp only [L];omega,pow_add]
    dsimp only [Q]
    ring
  refine ⟨A,low,near,?_⟩
  intro t inside
  let s:=l+2^L*t
  have eqn : A+stride m*t=B (paid (param s)) := by
    dsimp only [A,s]
    rw [parent,parent,step]
    ring
  have capped:=source_bound hm start rfl hi inside
  have sp : 0<rowSource (B (paid (param s))) := by rw [source_line];omega
  have source_size : (rowSource (B (paid (param s)))).log2+1≤1251*m :=
    (Nat.log2_lt sp.ne').mpr (by rw [source]; exact capped)
  have bit : 2^L ∣ T^[58] (rowSource (B (paid (param s))))+1 := by
    rw [source]
    have expand : N+q*s=(N+q*l)+2^58*(2^L*(Q*t)) := by dsimp only [s,q]; ring
    rw [expand,shortcutIterate_add_pow]
    have divis : 2^L ∣ shortcutSlope 58 (N+q*l)*(2^L*(Q*t)) :=
      (dvd_mul_right ..).mul_left _
    rw [show T^[58] (N+q*l)+shortcutSlope 58 (N+q*l)*(2^L*(Q*t))+1 =
      (T^[58] (N+q*l)+1)+shortcutSlope 58 (N+q*l)*(2^L*(Q*t)) by omega]
    exact dvd_add tail divis
  have live:=all_live bit (by omega)
  obtain ⟨pb,pc⟩:=paid_clock (param s)
  rw [eqn]
  refine ⟨?_,param s,rfl,OriginalRowZeroTwelveReturn.of_live live,56,67,pb.trans pc.symm⟩
  apply (Nat.log2_lt (by unfold B;omega : B (paid (param s))≠0)).mpr
  have bound : rowSource (B (paid (param s)))<2^(1251*m) := by rw [source];exact capped
  unfold rowSource at bound
  omega

#print axioms block
end CollatzConjecture.OriginalRowZeroTwelvePaidBlock
