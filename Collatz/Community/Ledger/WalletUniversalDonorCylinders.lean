import Collatz.Community.Ledger.WalletUniversalAffineDonor
import Collatz.Community.Ledger.WalletJointTermination
import Collatz.Community.Ledger.WalletThickOrbitBasins
namespace CollatzConjecture.WalletUniversalDonorCylinders
open WalletPairedWords (Arm val)
open PairedWalk (armAfter after_val)
open WalletUniversalAffineDonor (span skip donor)
local notation "T" =>shortcutStep
set_option maxHeartbeats 800000

/-- Finite affine arms with slopes of the form s·3^e meet on a literal
dyadic subcylinder after one common number of ordinary clocks. -/
theorem affine (a s : ℕ) (sp : 0<s) (xs : List (ℕ×ℕ)) :
    ∃ d r i : ℕ,r<2^d ∧ ∀ p∈xs,∀ y : ℕ,
      let t:=r+2^d*y
      T^[i] (a+s*t)=T^[i] (p.1+3^p.2*s*t) :=by
  obtain ⟨k,u,odd,rfl⟩:=Nat.exists_eq_two_pow_mul_odd sp.ne'
  let f (p : ℕ×ℕ) : Arm :=armAfter k p.1 (3^p.2*u) (((show Odd (3:ℕ) by decide).pow).mul odd)
  let root:=armAfter k a u odd
  have comp (q : Arm) (mem : q∈xs.map f) : WalletPairedAll.Compatible root q :=by
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
    refine ⟨shortcutOddCount k p.1+p.2,shortcutOddCount k a,?_⟩
    dsimp [root,f,armAfter];rw [pow_add];ring
  obtain ⟨d,r,limit,all⟩:=WalletJointTermination.common root (xs.map f) comp 0 0
  refine ⟨d,r,d+k,limit,?_⟩
  intro p mem y
  have got:=all (f p) (List.mem_map_of_mem mem) y
  dsimp only at got ⊢
  simp only [Nat.zero_add,pow_zero,Nat.one_mul] at got
  change T^[d] (val (armAfter k a u odd) (r+2^d*y))=T^[d] (val (armAfter k p.1 (3^p.2*u) _) (r+2^d*y)) at got
  rw [after_val,after_val] at got
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  rwa [show 3^p.2*(2^k*u)=2^k*(3^p.2*u) by ring]

/-- Inside every prescribed arithmetic progression, arbitrarily far out,
a whole further progression has uniformly bounded four-port clocks and
the prescribed cheap price. -/
theorem every (a s j b h N : ℕ) (ap : 0<a) (sp : 0<s) (hp : 0<h) :
    ∃ r v i, 0<v ∧ N≤r ∧ ∀ y : ℕ,let n:=b+h*(r+v*y);let d:=donor a s j n
      3^j*d<n ∧ T^[i] n=T^[i] d ∧ T^[i] (9*n-1)=T^[i] d ∧ T^[i] (9*d-1)=T^[i] d :=by
  let M:=span s j
  let q:=skip a s
  let z:=N+M*q
  let o:=b+h*z
  let D:=a+s*(o/M-q)
  let S:=s*h
  have mp : 0<M :=by dsimp [M,span];positivity
  have qp : 0<q :=Nat.succ_pos _
  have op : 0<o :=by dsimp [o,z];positivity
  have dp : 0<D :=by dsimp [D];positivity
  have st : 0<S :=Nat.mul_pos sp hp
  have low : M*q≤o :=(Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left z hp).trans (Nat.le_add_left _ _))
  have enough : q≤o/M :=(Nat.le_div_iff_mul_le mp).mpr (by rwa [Nat.mul_comm q])
  obtain ⟨k,v,i,vr,all⟩:=affine D S st [(o,j),(9*o-1,j+2),(9*D-1,2)]
  refine ⟨z+M*v,M*2^k,i,Nat.mul_pos mp (by positivity),by dsimp [z];omega,?_⟩
  intro y
  let t:=v+2^k*y
  let n:=b+h*(z+M*v+M*2^k*y)
  have form : n=o+M*(h*t) :=by dsimp [n,o,t];ring
  have nd : donor a s j n=D+S*t :=by
    unfold donor;change a+s*(n/M-q)=_
    rw [form,Nat.add_mul_div_left _ _ mp]
    have cut : o/M+h*t-q=o/M-q+h*t :=by omega
    rw [cut];dsimp [D,S];ring
  have no : n=o+3^j*S*t :=by rw [form];dsimp [M,S,span];ring
  have upper : 9*n-1=(9*o-1)+3^(j+2)*S*t :=by
    have l : 9*n=9*o+3^(j+2)*S*t :=by rw [no,pow_add];ring
    rw [l];omega
  have highD : 9*donor a s j n-1=(9*D-1)+3^2*S*t :=by
    have l : 9*donor a s j n=9*D+3^2*S*t :=by rw [nd];ring
    rw [l];omega
  have one:=all (o,j) (by simp) y
  have two:=all (9*o-1,j+2) (by simp) y
  have three:=all (9*D-1,2) (by simp) y
  dsimp only at one two three
  change 3^j*donor a s j n<n ∧ _ ∧ _ ∧ _
  refine ⟨WalletUniversalAffineDonor.price sp (by change M*q≤n;rw [form];omega),?_,?_,?_⟩
  · change T^[i] n=T^[i] (donor a s j n);rw [nd,no];exact one.symm
  · change T^[i] (9*n-1)=T^[i] (donor a s j n);rw [upper,nd];exact two.symm
  · change T^[i] (9*donor a s j n-1)=T^[i] (donor a s j n);rw [highD,nd];exact three.symm
#print axioms affine
#print axioms every
end CollatzConjecture.WalletUniversalDonorCylinders

namespace CollatzConjecture.WalletDonorTargetBlocks
open WalletUniversalAffineDonor (span skip donor)
open WalletThickOrbitBasins (FirstAt)
local notation "T" =>shortcutStep

def During (a s n j i : ℕ) :=
  let d:=donor a s j n
  3^j*d<n ∧ T^[i] n=T^[i] d ∧ T^[i] (9*n-1)=T^[i] d ∧ T^[i] (9*d-1)=T^[i] d

private theorem later {x y i k : ℕ} (eq : T^[i] x=T^[i] y) (le : i≤k) : T^[k] x=T^[k] y :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [Nat.add_comm i v];exact (Function.iterate_add_apply T v i x).trans ((congrArg (T^[v]) eq).trans (Function.iterate_add_apply T v i y).symm)

theorem extend {a s n j i k : ℕ} (h : During a s n j i) (le : i≤k) : During a s n j k :=
  ⟨h.1,later h.2.1 le,later h.2.2.1 le,later h.2.2.2 le⟩

/-- A finite list of (offset, discount exponent) requests has one uniform
purchase clock on a whole subprogression of any prescribed progression. -/
theorem cylinder (a s : ℕ) (ap : 0<a) (sp : 0<s) (xs : List (ℕ×ℕ)) (b h : ℕ) (hp : 0<h) :
    ∃ r v i : ℕ,0<v ∧ ∀ p∈xs,∀ y : ℕ,During a s (b+h*(r+v*y)+p.1) p.2 i :=by
  induction xs with
  | nil => exact ⟨0,1,0,by decide,by simp⟩
  | cons p xs ih =>
    obtain ⟨r,v,i,vp,old⟩:=ih
    obtain ⟨u,w,k,wp,_,fresh⟩:=WalletUniversalDonorCylinders.every a s p.2 (b+h*r+p.1) (h*v) 0 ap sp (Nat.mul_pos hp vp)
    refine ⟨r+v*u,v*w,max i k,Nat.mul_pos vp wp,?_⟩
    intro q hq y
    rcases List.mem_cons.mp hq with rfl|prev
    · have addr : b+h*(r+v*u+v*w*y)+q.1=b+h*r+q.1+h*v*(u+w*y) :=by ring
      rw [addr];exact extend (fresh y) (le_max_right ..)
    · have addr : r+v*u+v*w*y=r+v*(u+w*y) :=by ring
      rw [addr];exact extend (old _ prev _) (le_max_left ..)

theorem donor_large (a s j Z n : ℕ) (sp : 0<s)
    (large : span s j*(skip a s+Z)≤n) : Z≤donor a s j n :=by
  have mp : 0<span s j :=by unfold span;positivity
  have co :=(Nat.le_div_iff_mul_le mp).mpr (by simpa only [Nat.mul_comm (skip a s+Z)] using large : (skip a s+Z)*span s j≤n)
  have pos :=Nat.le_mul_of_pos_left (n/span s j-skip a s) sp
  unfold donor;omega

private theorem transport {x y b i k : ℕ} (eq : T^[i] x=T^[i] y)
    (early : 2^i*b<y) (le : i≤k) (first : FirstAt x b k) : FirstAt y b k :=by
  refine ⟨(later eq le).symm.trans first.1,?_⟩
  intro t before
  by_cases small : t < i
  · by_contra! low
    exact (not_le_of_gt early) ((WalletWholeWindow.lower y t).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small.le) low))
  · rw [←later eq (by omega : i≤t)];exact first.2 t before

/-- Every target coprime to three has long windows in every prescribed
start congruence where both arms of each specified cheap donor and the
two caller arms *first* reach that exact target at one common clock. -/
theorem target (a s b m phase Z L : ℕ) (ap : 0<a) (sp : 0<s) (mp : 0 < m)
    (unit : ¬3∣b) (xs : List (ℕ×ℕ)) (within : ∀ p∈xs,p.1≤L) :
    ∃ n k : ℕ,Z≤n ∧ Z≤k ∧ n≡phase [MOD m] ∧
      (∀ t≤L,FirstAt (n+t) b k) ∧ ∀ p∈xs,
        let x:=n+p.1;let d:=donor a s p.2 x
        3^p.2*d<x ∧ FirstAt d b k ∧ FirstAt (9*d-1) b k ∧ FirstAt (9*x-1) b k :=by
  obtain ⟨r,v,i,vp,all⟩:=cylinder a s ap sp xs phase m mp
  let K:=2^i*b+1
  let cap (p : ℕ×ℕ):=span s p.2*(skip a s+K)
  let H:=Z+i+phase+m*r+K+(xs.map cap).sum
  obtain ⟨n,k,hn,hk,phaseN,block⟩:=WalletThickOrbitBasins.block_mod b unit L (m*v) (phase+m*r) H (Nat.mul_pos mp vp)
  have start : phase+m*r≤n :=by dsimp [H] at hn;omega
  obtain ⟨y,hy⟩:=(Nat.modEq_iff_dvd' start).mp phaseN.symm
  have addr : n=phase+m*(r+v*y) :=by
    have : n=phase+m*r+(m*v)*y :=by omega
    rw [this];ring
  refine ⟨n,k,by dsimp [H] at hn;omega,by dsimp [H] at hk;omega,by rw [addr];simp [Nat.ModEq],block,?_⟩
  intro p mem
  let x:=n+p.1
  let d:=donor a s p.2 x
  have cheap : During a s x p.2 i :=by dsimp [x];rw [addr];exact all p mem y
  have cp : cap p≤(xs.map cap).sum :=List.single_le_sum (fun _ _=>Nat.zero_le _) (cap p) (List.mem_map_of_mem mem)
  have big : K≤d :=donor_large a s p.2 K x sp (by change cap p≤n+p.1;dsimp [H] at hn;omega)
  have nx : K≤x :=by dsimp [x,H] at *;omega
  have first :=block p.1 (within p mem)
  have ik : i≤k :=by dsimp [H] at hk;omega
  change 3^p.2*d<x ∧ FirstAt d b k ∧ FirstAt (9*d-1) b k ∧ FirstAt (9*x-1) b k
  have floorD : 2^i*b<d :=big
  have floorX : 2^i*b<x :=nx
  have topD : 2^i*b<9*d-1 :=by omega
  have topX : 2^i*b<9*x-1 :=by omega
  exact ⟨cheap.1,transport cheap.2.1 floorD ik first,
    transport (cheap.2.1.trans cheap.2.2.2.symm) topD ik first,
    transport (cheap.2.1.trans cheap.2.2.1.symm) topX ik first⟩

/-- An upper port from any positive buyer cannot visit a multiple of three.
Thus the restriction on the target cannot be removed even for a single buyer. -/
theorem necessary {n b k : ℕ} (pos : 0 < n) (hit : T^[k] (9*n-1)=b) : ¬3∣b :=by
  intro div
  rw [←hit] at div
  have :=(WalletWholeWindow.endpoint k (9*n-1) div).1
  omega
#print axioms necessary
#print axioms cylinder
#print axioms target
end CollatzConjecture.WalletDonorTargetBlocks
