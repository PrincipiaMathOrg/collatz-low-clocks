import Collatz.Community.Ledger.WalletDenseTritConsensus
namespace CollatzConjecture.WalletRoundedBlock
open PairedWalk (Sparse)
local notation "T" => shortcutStep
def Align (L h B D : ℕ) : Prop :=
  T^[h+L] B=T^[h] D ∧ T^[h+L] (9*B-1)=T^[h] (9*D-1)
def donor (c m g x i : ℕ) : ℕ := c+m*(x/(g*m)+i)

private theorem extend {L h k B D : ℕ} (hgle : h≤k) (haveh : Align L h B D) : Align L k B D := by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hgle
  have one:=congrArg (T^[v]) haveh.1
  have two:=congrArg (T^[v]) haveh.2
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at one two
  simpa only [Align,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using And.intro one two

private theorem common {L B : ℕ} (d : ℕ→ℕ) :
    ∀ N, (∀ i<N, ∃ h, Align L h B (d i)) → ∃ h, ∀ i<N, Align L h B (d i) := by
  intro N
  induction N with
  | zero => intro _;exact ⟨0,by omega⟩
  | succ N ih =>
    intro all
    obtain ⟨a,old⟩:=ih (fun i hi=>all i (by omega))
    obtain ⟨b,last⟩:=all N (by omega)
    refine ⟨max a b,?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact extend (le_max_left ..) (old i lt)
    · exact extend (le_max_right ..) last

private theorem scalar (a b L v m : ℕ) (pos : 0 < m) : Sparse (fun n=>
    ¬∃h,T^[h+L] (a+(2^L*3^v*m)*n)=T^[h] (b+m*n)) := by
  obtain ⟨w,s,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  apply WalletZerothLowerDensity.fixed_delay a b (L+w) w v 0 s odd
  intro n bad k hit
  apply bad
  refine ⟨k+w,?_⟩
  rw [eq]
  simpa only [pow_zero,one_mul,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hit

private theorem pair (a b L v m : ℕ) (ap : 0<a) (bp : 0<b) (mp : 0 < m) :
    Sparse (fun n=>¬∃h, Align L h (a+2^L*3^v*m*n) (b+m*n)) := by
  have s:=scalar a b L v m mp
  have t:=scalar (9*a-1) (9*b-1) L v (9*m) (by positivity)
  apply (s.union t).subset
  intro n bad
  by_contra! yes
  obtain ⟨⟨i,lo⟩,⟨j,hi⟩⟩:=yes
  have A : 9*(a+2^L*3^v*m*n)-1=9*a-1+2^L*3^v*(9*m)*n := by
    rw [Nat.mul_add,show 9*(2^L*3^v*m*n)=2^L*3^v*(9*m)*n by ring];omega
  have B : 9*(b+m*n)-1=9*b-1+9*m*n := by
    rw [Nat.mul_add,show 9*(m*n)=9*m*n by ring];omega
  rw [←A,←B] at hi
  obtain ⟨h,_,one,two⟩:=WalletZerothLowerDensity.simultaneous (i:=L) (j:=0)
    (k:=i) (by simpa using lo) (u:=j+L) (v:=j) hi (by omega)
  exact bad ⟨h,one,by simpa using two⟩

theorem sparse (a c m L v N : ℕ) (ap : 0<a) (cp : 0<c) (mp : 0 < m) :
    Sparse (fun x=>¬∃h,∀i<N,Align L h (a+x) (donor c m (2^L*3^v) x i)) := by
  let S:=2^L*3^v*m
  have sp : 0<S := by dsimp [S];positivity
  let E (r i n : ℕ):= ¬∃h, Align L h (a+r+S*n) (c+m*i+m*n)
  have ep (r i : ℕ) : Sparse (E r i) := pair (a+r) (c+m*i) L v m (by omega) (by omega) mp
  let F (r n : ℕ):= ∃ i∈Finset.range N,E r i n
  have fp (r : ℕ) : Sparse (F r) := Sparse.finite _ _ (fun i _=>ep r i)
  have big:=Sparse.finite (Finset.range S) (fun r x=>∃ n,F r n ∧ x=r+S*n)
    (fun r _=>(fp r).image r S)
  apply big.subset
  intro x bad
  refine ⟨x%S,Finset.mem_range.mpr (Nat.mod_lt _ sp),x/S,?_,(Nat.mod_add_div x S).symm⟩
  by_contra! all
  apply bad
  apply common
  intro i hi
  have there : ¬E (x%S) i (x/S) := fun h=>all ⟨i,Finset.mem_range.mpr hi,h⟩
  obtain ⟨k,ok⟩:=Classical.not_not.mp there
  refine ⟨k,?_⟩
  have B : a+x%S+S*(x/S)=a+x := by rw [Nat.add_assoc,Nat.mod_add_div]
  have D : c+m*i+m*(x/S)=donor c m (2^L*3^v) x i := by unfold donor;dsimp [S];ring
  rwa [B,D] at ok

#print axioms sparse
end CollatzConjecture.WalletRoundedBlock
