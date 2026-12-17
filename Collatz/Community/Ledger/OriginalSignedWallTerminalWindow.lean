import Collatz.Community.Ledger.OriginalSignedWallFixedCenterRigidity
import Collatz.Community.Ledger.OriginalSignedWallTerminalPrecision

/-! # Literal original returns in the terminal forward window

Among the 83 signed numerators the original affine relation modulo
2^14 identifies exactly the two starting numerators. The signed
positions therefore rule out every noninitial literal original return
on independently timed ordinary forward paths. -/
namespace CollatzConjecture.OriginalSignedWallTerminalWindow

open Function
open OriginalSignedWallIteration (centered ExactChain)
open OriginalSignedWallFixedCenterCycle (den start center visited)
open OriginalSignedWallMatchingPaths (arm)
open OriginalReturnClockBarrier (Barrier)
open private val from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem heads_table : visited.all (fun x=>visited.all (fun y=>
    decide ((y%16384=(9*x+den)%16384) → x=start false ∧ y=start true)))=true := by decide +kernel

/-- The starting numerators are the only directed original-pair relation
between any two visited signed states, even modulo fourteen bits. -/
theorem only_heads {x y : ℕ} (hx : x∈visited) (hy : y∈visited)
    (rel : y ≡ 9*x+den [MOD 2^14]) : x=start false ∧ y=start true :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp heads_table _ hx) _ hy)) rel

private theorem shadow {X d w i : ℕ} (a : Bool) (positive : 0<X)
    (mass : centered X=2^d*w) (room : i+14≤d) :
    den*T^[i] (arm a X)+center a i ≡ 0 [MOD 2^14] := by
  have p:=OriginalSignedWallFixedCenterRigidity.position a positive mass (by omega : i≤d)
  rw [p]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 14≤d-i)) _)

private theorem transfer {x y h k : ℕ}
    (left : den*x+h ≡ 0 [MOD 2^14]) (right : den*y+k ≡ 0 [MOD 2^14]) (hit : y+1=9*x) :
    k ≡ 9*h+den [MOD 2^14] := by
  apply Nat.ModEq.add_left_cancel' (den*y)
  have redo : den*y+(9*h+den)=9*(den*x+h) := calc
    _=den*(y+1)+9*h := by ring
    _=_ := by rw [hit];ring
  rw [redo]
  exact right.trans (left.mul_left 9).symm

/-- Either choice of arms in a physical affine relation recovers their
order and forces both independently selected clocks to be zero. -/
theorem original {X d w i j : ℕ} {a b : Bool} (positive : 0<X) (mass : centered X=2^d*w)
    (hi : i+14≤d) (hj : j+14≤d) (hit : T^[j] (arm b X)+1=9*T^[i] (arm a X)) :
    a=false ∧ i=0 ∧ b=true ∧ j=0 := by
  have hl:=shadow a positive mass hi
  have hr:=shadow b positive mass hj
  obtain ⟨first,second⟩:=only_heads (OriginalSignedWallFixedCenterCycle.center_mem a i)
    (OriginalSignedWallFixedCenterCycle.center_mem b j) (transfer hl hr hit)
  obtain ⟨ua,ti⟩:=OriginalSignedWallFixedCenterCycle.center_eq_start_iff.mp first
  obtain ⟨ub,tj⟩:=OriginalSignedWallFixedCenterCycle.center_eq_start_iff.mp second
  exact ⟨ua,ti,ub,tj⟩

/-- No two ordinary endpoints coincide, no reversed original relation
occurs, and the straight relation occurs only at the two starting clocks. -/
theorem barrier {X n : ℕ} (positive : 0<X) (room : n+14≤(centered X).factorization 2) :
    Barrier X n := by
  obtain ⟨d,w,odd,mass⟩:=Nat.exists_eq_two_pow_mul_odd (by unfold centered;omega : centered X≠0)
  have depth:=val odd mass
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    exact OriginalSignedWallFixedCenterRigidity.apart positive mass odd (by omega) (by omega)
  · intro i hi j hj hit
    have wrong:=original (a:=true) (b:=false) positive mass (by omega : j+14≤d) (by omega : i+14≤d) hit
    exact Bool.noConfusion wrong.1
  · intro i hi j hj hit
    have heads:=original (a:=false) (b:=true) positive mass (by omega : i+14≤d) (by omega : j+14≤d) hit
    exact ⟨heads.2.1,heads.2.2.2⟩

/-- Each stationary descent adds precisely 38 to the proven observation
window at its terminal parent. -/
theorem terminal {d k w B C Z : ℕ} (chain : ExactChain d k w B C Z) :
    Barrier Z (2+38*k) := by
  apply barrier (chain.run.positive chain.first.same_pair.positive)
  rw [OriginalSignedWallTerminalPrecision.terminal chain]
  omega

/-- A positive target in either orientation is literal inside the
terminal box exactly at the unaltered starting pair and zero clocks. -/
theorem literal_iff {d k w B C Z Y i j : ℕ} (chain : ExactChain d k w B C Z)
    (yp : 0<Y) (hi : i≤2+38*k) (hj : j≤2+38*k) :
    ((T^[i] Z=Y ∧ T^[j] (9*Z-1)=9*Y-1) ∨ (T^[i] Z=9*Y-1 ∧ T^[j] (9*Z-1)=Y)) ↔
      Y=Z ∧ i=0 ∧ j=0 := by
  have wall:=terminal chain
  constructor
  · rintro (⟨lo,up⟩|⟨lo,up⟩)
    · obtain ⟨ti,tj⟩:=wall.straight i hi j hj (by omega)
      subst i;subst j
      exact ⟨lo.symm,rfl,rfl⟩
    · exact (wall.reversed i hi j hj (by omega)).elim
  · rintro ⟨rfl,rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩

#print axioms only_heads
#print axioms barrier
#print axioms literal_iff
end CollatzConjecture.OriginalSignedWallTerminalWindow
