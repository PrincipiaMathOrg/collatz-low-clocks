import Collatz.Community.Ledger.WalletTernaryPowers
namespace CollatzConjecture.WalletJointTermination
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible every tailArm eval_prefix)
local notation "T" =>shortcutStep
/-- All arms in a finite compatible list merge on one full subcylinder. -/
theorem common (p : Arm) (xs : List Arm) (comp : ∀ q∈xs,Compatible p q) (D R : ℕ) :
    ∃ d r : ℕ,r<2^d ∧ ∀ q∈xs,∀ n : ℕ,
      let u:=R+2^D*(r+2^d*n)
      T^[D+d] (val p u)=T^[D+d] (val q u) :=by
  induction xs with
  | nil=>exact ⟨0,0,by decide,by simp⟩
  | cons x xs ih=>
    obtain ⟨k,r,rb,old⟩:=ih (fun q m=>comp _ (List.mem_cons_of_mem _ m))
    obtain ⟨j,v,vb,win⟩:=every (comp x (by simp)) (D+k) (R+2^D*r) 1 (by decide)
    refine ⟨k+j,r+2^k*v,?_,?_⟩
    · rw [pow_add];have room :=Nat.mul_le_mul_left (2^k) (show v+1≤2^j by omega)
      rw [Nat.mul_add,Nat.mul_one] at room;omega
    · intro q m n
      dsimp only
      rcases List.mem_cons.mp m with rfl|other
      · have found:=win n
        dsimp only at found
        simpa only [show D+(k+j)=j+(D+k) by omega,
          show R+2^D*(r+2^k*v+2^(k+j)*n)=R+2^D*r+2^(D+k)*1*(v+2^j*n) by rw [pow_add,pow_add];ring] using found
      · have found:=old q other (v+2^j*n)
        dsimp only at found
        rw [show D+(k+j)=j+(D+k) by omega,
          show R+2^D*(r+2^k*v+2^(k+j)*n)=R+2^D*(r+2^k*(v+2^j*n)) by rw [pow_add];ring]
        simpa only [Function.iterate_add_apply] using congrArg ((T)^[j]) found

/-- Every prescribed dyadic congruence class contains arbitrarily large
natural parameters on which all the indicated positive integral trajectories
actually reach one at a common time. -/
theorem cofinal (p : Arm) (e : ℕ) (primary : p.slope=3^e) (xs : List Arm)
    (comp : ∀ q∈xs,Compatible p q) (D R N : ℕ) :
    ∃ y ≥ N,∃ j : ℕ,T^[j] (val p (R+2^D*y))=1 ∧
      ∀ q∈xs,T^[j] (val q (R+2^D*y))=1 :=by
  obtain ⟨d,r,rb,hit⟩:=common p xs comp D R
  let A:=R+2^D*r
  let w:=tailArm p (D+d) A 1 (by decide)
  let f:=shortcutOddCount (D+d) (val p A)+e
  have price : w.slope=3^f :=by
    change shortcutSlope (D+d) (val p A)*p.slope*1=_
    rw [shortcutSlope_eq_three_pow,primary,Nat.mul_one,←pow_add]
  obtain ⟨n,ge,j,terminated⟩:=WalletTernaryPowers.terminating w.base f N
  have first:=eval_prefix p (D+d) A 1 n (by decide)
  have shape : A+2^(D+d)*1*n=R+2^D*(r+2^d*n) :=by unfold A;rw [pow_add];ring
  change w.base+w.slope*n=_ at first
  rw [price,shape] at first
  rw [first,←Function.iterate_add_apply] at terminated
  have larg : n≤2^d*n:=Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨r+2^d*n,by omega,j+(D+d),terminated,?_⟩
  intro q mem
  rw [Function.iterate_add_apply,←hit q mem n,←Function.iterate_add_apply]
  exact terminated
#print axioms common
#print axioms cofinal
end CollatzConjecture.WalletJointTermination
