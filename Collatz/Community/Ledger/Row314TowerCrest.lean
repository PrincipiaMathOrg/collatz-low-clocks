import Collatz.Community.Ledger.Row314FirstPaper
import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.OneFamilyTowerSupport
import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.SparseMixedGate

namespace CollatzConjecture.Row314TowerCrest
open Row314OrbitSource (Orbit)
open Row314FirstPaper (Raw)
open Row314SourcePrice (Tracked)
open OneFamilySourceDescentBypass (Support RawDescent)
open OneFamilyRetainedSource (step_odd live Keep)
open OneFamilyTowerSupport (threeRays retained_ray_mem_three)
open ForwardFreeHalving (iterate_pow_two two_meet)
open TriplingOneFamilySparseRequests (source parent RequestRay)
open private affine_run from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxHeartbeats 26000000
set_option maxRecDepth 70000
set_option exponentiation.threshold 9000

abbrev B (k : ℕ) := 10+144*k
abbrev E (a w : ℕ) := 2^a*w
abbrev G (a w : ℕ) := 3^a*w

structure Phase (k a w : ℕ) : Prop where
  depth : 20≤a
  address : 243*k+17=8*E a w
  crest : G a w%4=3
  inner : Orbit (81*G a w-1) (27*G a w-1)

variable {k a w n m g : ℕ}

theorem join187 (r : g%256=187) : Orbit (81*g-1) (27*g-1) := by
  let v:=g/256
  refine ⟨8,8,?_⟩
  rw [show 81*g-1=15146+20736*v by dsimp [v]; omega,
      show 27*g-1=5048+6912*v by dsimp [v]; omega,
      affine_run 8 15146 20736 v (by decide),
      affine_run 8 5048 6912 v (by decide),
      show shortcutStep^[8] 15146=533 by decide +kernel,
      show shortcutStep^[8] 5048=533 by decide +kernel,
      show shortcutSlope 8 15146*(20736/2^8)=729 by decide +kernel,
      show shortcutSlope 8 5048*(6912/2^8)=729 by decide +kernel]

theorem phase187 (h : 20≤a) (f : 243*k+17=8*E a w) (r : G a w%256=187) :
    Phase k a w := ⟨h,f,by omega,join187 r⟩

theorem tower (p : 0<w) (a i : ℕ) :
    Orbit (2^i*E a w-1) (3^i*G a w-1) := by
  refine ⟨i+a,0,?_⟩
  change shortcutStep^[i+a] (2^i*(2^a*w)-1)=3^i*(3^a*w)-1
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,iterate_pow_two _ _ p]

theorem steps (h : Phase k a w) :
    Orbit (32*E a w-1) (16*E a w-1) ∧
    Orbit (16*E a w-1) (8*E a w-1) ∧ Orbit (2*E a w-1) (E a w-1) := by
  have p : 0<w := by
    by_contra! no
    have e := h.address
    rw [show w=0 by omega] at e
    simp [E] at e <;> omega
  have f : (81*G a w)%4=3 := by have := h.crest; omega
  have big : Orbit (243*G a w-1) (81*G a w-1) := by
    refine ⟨2,2,?_⟩
    rw [show 243*G a w=3*(81*G a w) by omega]
    exact (two_meet _ f).symm
  have small : Orbit (3*G a w-1) (G a w-1) := ⟨2,2,(two_meet _ h.crest).symm⟩
  have one : Orbit (E a w-1) (G a w-1) := by simpa using tower p a 0
  exact ⟨((tower p a 5).chain big).chain (tower p a 4).rev,
    ((tower p a 4).chain h.inner).chain (tower p a 3).rev,
    ((tower p a 1).chain small).chain one.rev⟩

theorem three (h : Phase k a w) (call : Raw n (B k)) :
    n=576*k+39 ∨ n=16*E a w-1 ∨ n=2*E a w-1 := by
  have f := h.address
  have deep : 2^23 ∣ 243*k+17 := by
    rw [f,show 8*E a w=2^(3+a)*w by unfold E; rw [pow_add,mul_assoc]; rfl]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by have := h.depth; omega)) _
  obtain ⟨l,q,mem,t,rfl,addr⟩ := call
  have row := retained_ray_mem_three mem deep addr l
  simp only [threeRays,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl|rfl <;> dsimp [source,parent,B] at addr ⊢ <;> omega

theorem route (h : Phase k a w) (call : Raw n (B k)) :
    ∃ z, 0<z ∧ z<n ∧ z%3≠0 ∧ Orbit n z := by
  obtain ⟨upper,middle,lower⟩ := steps h
  have f := h.address
  rcases three h call with rfl|rfl|rfl
  · have hit : Orbit (576*k+39) (32*E a w-1) := by
      have a0 := (SparseMixedGate.source k).1
      have a1 := (SparseMixedGate.source k).2.1
      unfold SparseMixedGate.S0 SparseReverseBlocks.buyer at a0 a1
      unfold SparseReverseBlocks.tower at a1
      refine ⟨2+2,0,?_⟩
      rw [Function.iterate_add_apply,show 576*k+39=4*(10+144*k)-1 by omega,a0,a1]
      change 4*(17+243*k)-1=32*E a w-1
      omega
    exact ⟨8*E a w-1,by omega,by omega,by omega,(hit.chain upper).chain middle⟩
  · exact ⟨8*E a w-1,by omega,by omega,by omega,middle⟩
  have ev : 2 ∣ E a w := dvd_mul_of_dvd_left (dvd_pow_self _ (by have := h.depth; omega)) _
  have link : Orbit (E a w-1) (shortcutStep (E a w-1)) := ⟨1,0,rfl⟩
  have o : (E a w-1)%2=1 := by omega
  have eq := step_odd o
  exact ⟨shortcutStep (E a w-1),by omega,by omega,by omega,lower.chain link⟩

theorem descent (h : Phase k a w) (call : Raw n (B k)) : RawDescent n := by
  obtain ⟨z,p,l,u,i,j,eq⟩ := route h call
  exact ⟨z,i,j,p,l,.inr (.inl u),eq⟩

theorem removed (h : Phase k a w) : ¬Support (B k) := by
  rintro ⟨r,mem,t,_,eq,_,l,_,_,_,_,_,_,no⟩
  exact no (descent h ⟨l,r,mem,t,rfl,eq⟩)

theorem excluded (h : Phase k a w) : ¬Tracked (B k) :=
  fun t => removed h (Row314SourcePrice.retains t).1

#print axioms join187
#print axioms phase187
#print axioms tower
#print axioms steps
#print axioms three
#print axioms route
#print axioms descent
#print axioms removed
#print axioms excluded
end CollatzConjecture.Row314TowerCrest
