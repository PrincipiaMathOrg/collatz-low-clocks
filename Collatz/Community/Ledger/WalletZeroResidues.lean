import Collatz.Community.Ledger.WalletZeroParityCode
namespace CollatzConjecture.WalletZeroResidues
open WalletTernaryBasin (F Zero persistent)
open WalletZeroParityCode (one_digit odd3)
open Finset
def book : ℕ→ℕ→List ℤ
  | 0,_=>[0]
  | _+1,0=>[0]
  | d+1,k+1=>(book d (k+1)).map (2*·) ++ (book d k).map (fun m=>2*m-3^k)
def Same (d : ℕ) (n m : ℤ) :=∃ q : ℤ,n=m+2^d*q
private theorem integer {n : ℤ} (yes : Zero 1 n) : n=0 :=by
  by_contra empty
  exact WalletTernaryBasin.multiple (by decide : (1:ℤ)%2=1) empty (by simpa using yes)

theorem cover (d k : ℕ) (n : ℤ) (yes : Zero (3^k) n) : ∃ a∈book d k,Same d n a :=by
  induction d generalizing k n with
  | zero=>exact ⟨0,by simp [book],n,by simp⟩
  | succ d ih=>
    cases k with
    | zero=>have h:=integer (by simpa using yes);exact ⟨0,by simp [book],0,by simpa using h⟩
    | succ k=>
      by_cases even:n%2=0
      · have sub:Zero (3^(k+1)) (n/2) :=by simpa [F,even] using (persistent _ n).mp yes
        obtain ⟨a,mem,q,eq⟩:=ih _ _ sub
        refine ⟨2*a,List.mem_append_left _ (List.mem_map.mpr ⟨a,mem,rfl⟩),q,?_⟩
        calc n=2*(n/2):=by omega
             _=2*(a+2^d*q):=congrArg (2*·) eq
             _=_:=by ring
      · let m:=(n+3^k)/2
        have h:n=2*m-3^k :=by dsimp [m];have od:=odd3 k;omega
        have sub:Zero (3^k) m :=(one_digit k 0 m).mp (by simpa [←h] using yes)
        obtain ⟨a,mem,q,eq⟩:=ih _ _ sub
        refine ⟨2*a-3^k,List.mem_append_right _ (List.mem_map.mpr ⟨a,mem,rfl⟩),q,?_⟩
        calc n=2*m-3^k:=h
             _=2*(a+2^d*q)-3^k:=congrArg (fun x=>2*x-3^k) eq
             _=_:=by ring

theorem actual (d k : ℕ) (n : ℤ) (mem : n∈book d k) : Zero (3^k) n :=by
  induction d generalizing k n with
  | zero=>simp [book] at mem;subst n;exact ⟨0,rfl⟩
  | succ d ih=>
    cases k with
    | zero=>simp [book] at mem;subst n;exact ⟨0,rfl⟩
    | succ k=>
      rcases List.mem_append.mp mem with x|x <;> obtain ⟨a,ha,rfl⟩:=List.mem_map.mp x
      · apply (persistent _ _).mpr
        simpa [F] using ih _ _ ha
      · apply (one_digit k 0 a).mpr (ih _ _ ha) |> (by simpa using ·)

theorem length (d k : ℕ) : (book d k).length=∑ j∈range (k+1),d.choose j :=by
  induction d generalizing k with
  | zero=>
    cases k with
    | zero=>simp [book]
    | succ k=>rw [sum_range_succ'];simp [book]
  | succ d ih=>
    cases k with
    | zero=>simp [book]
    | succ k=>
      simp only [book,List.length_append,List.length_map,ih]
      conv_rhs=>rw [sum_range_succ']
      simp only [Nat.choose_succ_succ,Nat.choose_zero_right,sum_add_distrib]
      rw [sum_range_succ' (fun i=>d.choose i) (k+1)]; simp only [Nat.choose_zero_right,Nat.succ_eq_add_one];omega
private theorem cancel {d : ℕ} {x y a : ℤ} (s : Same (d+1) (2*x+a) (2*y+a)) : Same d x y :=by
  obtain ⟨q,h⟩:=s
  refine ⟨q,?_⟩
  rw [show (2:ℤ)^(d+1)*q=2*(2^d*q) by ring] at h
  omega

theorem independent (d k : ℕ) : (book d k).Pairwise (fun x y=>¬Same d x y) :=by
  induction d generalizing k with
  | zero=>simp [book]
  | succ d ih=>
    cases k with
    | zero=>simp [book]
    | succ k=>
      simp only [book,List.pairwise_append,List.pairwise_map]
      refine ⟨(ih (k+1)).imp ?_,(ih k).imp ?_,?_⟩
      · intro a b no eq;apply no;apply cancel (a:=0)
        simpa using eq
      · intro a b no eq;apply no;apply cancel (a:= -(3:ℤ)^k)
        simpa only [sub_eq_add_neg] using eq
      · intro x hx y hy eq
        obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
        obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
        obtain ⟨q,h⟩:=eq
        rw [show (2:ℤ)^(d+1)*q=2*(2^d*q) by ring] at h
        have od:=odd3 k;omega
#print axioms independent
#print axioms cover
#print axioms actual
#print axioms length
end CollatzConjecture.WalletZeroResidues
