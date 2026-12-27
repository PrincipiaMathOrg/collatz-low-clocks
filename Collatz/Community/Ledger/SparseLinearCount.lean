import Collatz.Community.Ledger.SparseLinearPurchase
namespace CollatzConjecture.SparseLinearCount
open Function SparseLinearPurchase SparseReverseBlocks
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open SparseReversePaid (Paid)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def Group (e N m : ℕ) := Fin (3^e) × Fin (3^(N-m))

def Good (N n k v : ℕ) : Prop := Fits N k ∧ Lane (buyer k) ∧ Paid (buyer k) ∧
  S (buyer k) ∧ S (buyer v) ∧ V (buyer v)<V (buyer k) ∧
  shortcutStep^[n] (9*buyer v-1)=9*buyer k-1

theorem counted (e N : ℕ) (room : 7*e+110≤N) :
    ∃ m n, m≤7*e+110 ∧ n≤11*e+173 ∧
      ∃ k v : Group e N m → ℕ, Injective k ∧ Injective v ∧
        ∀ x, k x%3^e=x.1.val ∧ Good N n (k x) (v x) := by
  obtain ⟨m,n,mb,nb,all⟩:=uniform e
  have cover : ∀ a : Fin (3^e), ∃ A v r, ∀ i : Fin (3^(N-m)),
      let j:=r+width N*i.val
      let k:=A+3^m*j
      k%3^e=a.val ∧ Good N n k (v+2^n*j) := by
    intro a
    obtain ⟨A,v,sm,h⟩:=all a.val a.isLt
    obtain ⟨r,fit⟩:=impose sm (mb.trans room)
    refine ⟨A,v,r,fun i => ?_⟩
    have f:=fit i.val i.isLt
    obtain ⟨tag,g⟩:=h (r+width N*i.val)
    exact ⟨tag,f,g N f⟩
  choose A v r proof using cover
  let j (x : Group e N m):=r x.1+width N*x.2.val
  let K (x : Group e N m):=A x.1+3^m*j x
  let C (x : Group e N m):=v x.1+2^n*j x
  have h (x : Group e N m) : K x%3^e=x.1.val ∧ Good N n (K x) (C x) := proof x.1 x.2
  have inj : Injective K := by
    intro x y eq
    have fst : x.1=y.1 := Fin.ext ((h x).1.symm.trans (by rw [eq,(h y).1]))
    have e1 : j x=j y := by
      unfold K at eq;rw [fst] at eq
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^m) (Nat.add_left_cancel eq)
    unfold j at e1;rw [fst] at e1
    have snd : x.2=y.2 := Fin.ext
      (Nat.eq_of_mul_eq_mul_left (by unfold width;positivity : 0<width N) (Nat.add_left_cancel e1))
    exact Prod.ext fst snd
  refine ⟨m,n,mb,nb,K,C,inj,?_,h⟩
  intro x y eq
  have get (z : Group e N m) :
      shortcutStep^[n] (9*buyer (C z)-1)=9*buyer (K z)-1 := (h z).2.2.2.2.2.2.2
  have both:=get x
  rw [eq,get y] at both
  apply inj
  unfold buyer at both;omega

#print axioms counted
end CollatzConjecture.SparseLinearCount
