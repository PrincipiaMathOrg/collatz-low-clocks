import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletUniversalAffineDonor
open PairedWalk (Sparse sparse_affine)
local notation "T" =>shortcutStep
set_option maxHeartbeats 600000

def span (s j : ℕ) := s*3^j
def skip (a s : ℕ) := a/s+1
def donor (a s j n : ℕ) := a+s*(n/span s j-skip a s)
def Good (a s j n : ℕ) := ∃ i,
    T^[i] n=T^[i] (donor a s j n) ∧
    T^[i] (9*n-1)=T^[i] (donor a s j n) ∧
    T^[i] (9*donor a s j n-1)=T^[i] (donor a s j n)

private theorem later {a b j k : ℕ} (hit : T^[j] a=T^[j] b) (le : j≤k) : T^[k] a=T^[k] b :=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [Nat.add_comm j n]
  exact (Function.iterate_add_apply T n j a).trans ((congrArg (T^[n]) hit).trans (Function.iterate_add_apply T n j b).symm)

/-- Any positive caller and donor intercepts, with respective slopes
3^j*s and s, admit simultaneous merger of all four actual ports outside
a set of upper Banach density zero. -/
theorem synchronized (o a s j : ℕ) (op : 0<o) (ap : 0<a) (sp : 0<s) :
    Sparse (fun t=>¬∃ n,
      T^[n] (o+3^j*s*t)=T^[n] (a+s*t) ∧
      T^[n] (9*(o+3^j*s*t)-1)=T^[n] (a+s*t) ∧
      T^[n] (9*(a+s*t)-1)=T^[n] (a+s*t)) :=by
  let E (b k t : ℕ) := ¬∃ n,T^[n] (a+s*t)=T^[n] (b+3^k*s*t)
  have small (b k : ℕ) : Sparse (E b k) :=sparse_affine a b k s sp (fun _ fail n h=>fail ⟨n,h⟩)
  apply ((small o j).union ((small (9*o-1) (j+2)).union (small (9*a-1) 2))).subset
  intro t bad
  by_contra! no
  simp only [E,not_not] at no
  obtain ⟨⟨p,x⟩,⟨q,y⟩,r,z⟩:=no
  let k:=max p (max q r)
  have aa:=later x (show p≤k from le_max_left _ _)
  have bb:=later y (show q≤k from (le_max_left _ _).trans (le_max_right _ _))
  have cc:=later z (show r≤k from (le_max_right _ _).trans (le_max_right _ _))
  have b : 9*(o+3^j*s*t)-1=(9*o-1)+3^(j+2)*s*t :=by
    have eq : 9*(o+3^j*s*t)=9*o+3^(j+2)*s*t :=by rw [pow_add];ring
    rw [eq];omega
  have c : 9*(a+s*t)-1=(9*a-1)+3^2*s*t :=by
    have eq : 9*(a+s*t)=9*a+3^2*s*t :=by ring
    rw [eq];omega
  exact bad ⟨k,aa.symm,by rw [b];exact bb.symm,by rw [c];exact cc.symm⟩

private theorem residue (a s j e : ℕ) (ap : 0<a) (sp : 0<s) (phase : e<span s j) :
    Sparse (fun t=>¬Good a s j (e+span s j*skip a s+span s j*t)) :=by
  let M:=span s j
  have mp : 0<M :=by dsimp [M,span];positivity
  let q:=skip a s
  let o:=e+M*q
  have pos : 0<o :=by dsimp [o,q,skip];positivity
  apply (synchronized o a s j pos ap sp).subset
  rintro t bad ⟨n,x,y,z⟩
  have dv : (e+M*q+M*t)/M=q+t :=by
    rw [Nat.add_mul_div_left _ _ mp,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt phase,Nat.zero_add]
  have d : donor a s j (e+M*q+M*t)=a+s*t :=by
    change a+s*((e+M*q+M*t)/M-q)=_
    rw [dv,Nat.add_sub_cancel_left]
  have line : e+M*q+M*t=o+3^j*s*t :=by dsimp [o,M,span];ring
  apply bad;refine ⟨n,?_,?_,?_⟩
  · change T^[n] (e+M*q+M*t)=T^[n] (donor a s j (e+M*q+M*t));rw [d,line];exact x
  · change T^[n] (9*(e+M*q+M*t)-1)=T^[n] (donor a s j (e+M*q+M*t));rw [d,line];exact y
  · change T^[n] (9*donor a s j (e+M*q+M*t)-1)=T^[n] (donor a s j (e+M*q+M*t));rw [d];exact z

theorem large_density (a s j : ℕ) (ap : 0<a) (sp : 0<s) :
    Sparse (fun n=>span s j*skip a s≤n ∧ ¬Good a s j n) :=by
  let M:=span s j
  let q:=skip a s
  have mp : 0<M :=by dsimp [M,span];positivity
  let E (e n : ℕ):=∃ t,¬Good a s j (e+M*q+M*t) ∧ n=e+M*q+M*t
  have edge (e : ℕ) (he : e∈Finset.range M) : Sparse (E e) :=
    (residue a s j e ap sp (Finset.mem_range.mp he)).affine_image (e+M*q) M mp
  apply (Sparse.finite (Finset.range M) E edge).subset
  rintro n ⟨big,bad⟩
  have enough : q≤n/M :=(Nat.le_div_iff_mul_le mp).mpr (by simpa only [Nat.mul_comm q] using big)
  have sum : q+(n/M-q)=n/M :=by omega
  have addr : n%M+M*q+M*(n/M-q)=n :=by rw [Nat.add_assoc,←Nat.mul_add,sum,Nat.mod_add_div]
  exact ⟨n%M,Finset.mem_range.mpr (Nat.mod_lt _ mp),n/M-q,by rwa [addr],addr.symm⟩

theorem bounded (b : ℕ) : Sparse (fun n=> n<b) :=by
  apply (Sparse.finite (Finset.range b) (fun i n=>n=i) (fun i _=>Sparse.singleton i)).subset
  intro n h
  exact ⟨n,Finset.mem_range.mpr h,rfl⟩

/-- The clamped selector is defined at every n. Every sufficiently large
n with no simultaneous receipt lies in a uniformly sparse set. -/
theorem density (a s j : ℕ) (ap : 0<a) (sp : 0<s) : Sparse (fun n=>¬Good a s j n) :=by
  apply ((bounded (span s j*skip a s)).union (large_density a s j ap sp)).subset
  intro n no
  by_cases cmp : n<span s j*skip a s
  · exact .inl cmp
  · exact .inr ⟨Nat.le_of_not_gt cmp,no⟩

theorem price {a s j n : ℕ} (sp : 0<s) (big : span s j*skip a s≤n) :
    3^j*donor a s j n<n :=by
  let M:=span s j
  let q:=skip a s
  have mp : 0<M :=by dsimp [M,span];positivity
  have enough : q≤n/M :=(Nat.le_div_iff_mul_le mp).mpr (by simpa only [Nat.mul_comm q] using big)
  have step : a<s*q :=by
    have := Nat.mod_add_div a s
    have := Nat.mod_lt a sp
    dsimp [q,skip];rw [Nat.mul_add,Nat.mul_one];omega
  have grow:=Nat.mul_lt_mul_of_pos_left step (show 0<3^j by positivity)
  have sum : q+(n/M-q)=n/M :=by omega
  have used : M*q+M*(n/M-q)≤n :=by rw [←Nat.mul_add,sum];exact Nat.mul_div_le n M
  change 3^j*(a+s*(n/M-q))<n
  have split : 3^j*(a+s*(n/M-q))=3^j*a+M*(n/M-q) :=by dsimp [M,span];ring
  rw [split];change 3^j*a+M*(n/M-q)<n
  have sm : 3^j*a<M*q :=by dsimp [M,span];convert grow using 1 <;> ring
  omega
#print axioms synchronized
#print axioms density
#print axioms price
end CollatzConjecture.WalletUniversalAffineDonor
