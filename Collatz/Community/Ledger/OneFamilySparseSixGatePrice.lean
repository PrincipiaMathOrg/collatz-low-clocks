import Collatz.Community.Ledger.OneFamilySparseSixGateCensus
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.TriplingFullHorizonResidual
namespace CollatzConjecture.OneFamilySparseSixGate
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open private coeff affine label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
def r0 : RequestRay := ⟨642975,497664,6242671306,4831838208⟩
def r1 : RequestRay := ⟨642975,497664,1975220218,1528823808⟩
def r2 : RequestRay := ⟨642975,497664,2633626954,2038431744⟩
def r3 : RequestRay := ⟨642975,497664,9999552394,7739670528⟩
def r4 : RequestRay := ⟨642975,497664,3333184138,2579890176⟩
def r5 : RequestRay := ⟨642975,497664,1111061386,859963392⟩
def buy (v : ℕ) := 133834280842+247669456896*v
def n (v : ℕ) := 8605599+15925248*v
private def p := numericGroup11[7]'(by decide)
private theorem member {r : RequestRay} (i : ℕ) (get : (certifiedReader p.count p.start p.bits)[i]?=some r) : r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨p, List.mem_flatten.mpr ⟨numericGroup11, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]?=some numericGroup11 from rfl)
  · exact List.getElem_mem (n:=7) (by decide : 7<numericGroup11.length)
  · exact List.mem_of_getElem? (i:=i) get
theorem unique_live (v : ℕ) (outside : v%1024≠939) (hs : S (buy v)) : drops (n v) (Nat.size (n v)) (n v)=false := by
  obtain ⟨r,mem,t,_,eqn,_,live⟩ := sparse_iff.mp hs
  have ok := List.all_eq_true.mp catalogue r mem
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (rfl|rfl) | dd
  · have h : t=16+32*v := by dsimp [buy,mainRow,parent] at eqn; omega
    subst t
    have ident : source mainRow (16+32*v) = n v := by dsimp [n,source,mainRow]; omega
    rw [ident] at live
    exact live
  · dsimp [alternative,buy,parent] at eqn
    have relation : 939+1024*(370+803*t) = v+1024*(1715*v) := by omega
    have same := congrArg (fun z : ℕ => z%1024) relation
    simp only [Nat.add_mul_mod_self_left] at same
    exact False.elim (outside (by simpa using same.symm))
  · exact False.elim (by have z := OneFamilySparseDeadCylinder.sound (j:=v) dd eqn; simp_all)
private theorem affordable {r : RequestRay} (mem : r ∈ paperRequests) (v : ℕ) (outside : v%1024≠939)
    (src : source r (16+32*v)=n v) (ds : 0<r.parentStride)
    (pos : 0<parent r (16+32*v)) (profile : parent r (16+32*v)%144=10) (lt : parent r (16+32*v)<buy v)
    {P : ℕ → Prop} (below : TriplingAgreementBelowWith V P (buy v)) : Q P (parent r (16+32*v)) := by
  apply below _ pos (by omega)
  by_cases hs : S (buy v)
  · have h := unique_live v outside hs
    rw [←src] at h
    have sp := sparse_of_request (fuel:=Nat.size) (r:=r) (t:=16+32*v) mem ds profile h
    change sparse Nat.size paperRequests (buy v)=true at hs
    simp [V,rank,sp,hs,lt]
  · change ¬sparse Nat.size paperRequests (buy v)=true at hs
    have bb : V (buy v)=9*196609*buy v := by simp [V,rank,Bool.eq_false_iff.mpr hs]
    have ub : V (parent r (16+32*v))≤9*196609*parent r (16+32*v) := by unfold V rank; split <;> omega
    rw [bb]
    exact ub.trans_lt (by omega)
private theorem port {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a d h e s v : ℕ) (prec : 2^h ∣ d) (ok : coeff a d h=(e,s)) : P (a+d*v) ↔ P (e+s*v) := by
  have f := affine a d h v prec
  rw [ok] at f
  exact (label inv h _).trans (Iff.of_eq (congrArg P f))
set_option maxHeartbeats 2000000
theorem siblings_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) (outside : v%1024≠939)
    (below : TriplingAgreementBelowWith V P (buy v)) : Q P (buy v) := by
  have m0 := member (r:=r0) 2 (by decide +kernel)
  have q0 := affordable m0 v outside (by dsimp [r0,source,n]; omega) (by decide) (by dsimp [parent,r0]; omega) (by dsimp [parent,r0]; omega) (by dsimp [parent,r0,buy]; omega) below
  have l0 := port inv 83552082634 154618822656 34 23261357 43046721 v (by decide +kernel) (by decide +kernel)
  have u0 := port inv 751968743705 1391569403904 34 50872581500 94143178827 v (by decide +kernel) (by decide +kernel)
  have e0 : P (23261357+43046721*v) ↔ P (50872581500+94143178827*v) := by
    apply l0.symm.trans
    apply Iff.trans _ u0
    change P (parent r0 (16+32*v)) ↔ P (9*parent r0 (16+32*v)-1) at q0
    convert q0 using 2 <;> dsimp [parent,r0] <;> omega
  have m1 := member (r:=r1) 3 (by decide +kernel)
  have q1 := affordable m1 v outside (by dsimp [r1,source,n]; omega) (by decide) (by dsimp [parent,r1]; omega) (by dsimp [parent,r1]; omega) (by dsimp [parent,r1,buy]; omega) below
  have l1 := port inv 26436401146 48922361856 26 50872581512 94143178827 v (by decide +kernel) (by decide +kernel)
  have u1 := port inv 237927610313 440301256704 26 50872581500 94143178827 v (by decide +kernel) (by decide +kernel)
  have e1 : P (50872581512+94143178827*v) ↔ P (50872581500+94143178827*v) := by
    apply l1.symm.trans
    apply Iff.trans _ u1
    change P (parent r1 (16+32*v)) ↔ P (9*parent r1 (16+32*v)-1) at q1
    convert q1 using 2 <;> dsimp [parent,r1] <;> omega
  have m2 := member (r:=r2) 4 (by decide +kernel)
  have q2 := affordable m2 v outside (by dsimp [r2,source,n]; omega) (by decide) (by dsimp [parent,r2]; omega) (by dsimp [parent,r2]; omega) (by dsimp [parent,r2,buy]; omega) below
  have l2 := port inv 35248534858 65229815808 28 50872581512 94143178827 v (by decide +kernel) (by decide +kernel)
  have u2 := port inv 317236813721 587068342272 28 69784064 129140163 v (by decide +kernel) (by decide +kernel)
  have e2 : P (50872581512+94143178827*v) ↔ P (69784064+129140163*v) := by
    apply l2.symm.trans
    apply Iff.trans _ u2
    change P (parent r2 (16+32*v)) ↔ P (9*parent r2 (16+32*v)-1) at q2
    convert q2 using 2 <;> dsimp [parent,r2] <;> omega
  have l3 := port inv 133834280842 247669456896 22 69784064 129140163 v (by decide +kernel) (by decide +kernel)
  have u3 := port inv 1204508527577 2229025112064 22 1884169687 3486784401 v (by decide +kernel) (by decide +kernel)
  have m4 := member (r:=r4) 6 (by decide +kernel)
  have q4 := affordable m4 v outside (by dsimp [r4,source,n]; omega) (by decide) (by dsimp [parent,r4]; omega) (by dsimp [parent,r4]; omega) (by dsimp [parent,r4,buy]; omega) below
  have l4 := port inv 44611426954 82556485632 22 209352188 387420489 v (by decide +kernel) (by decide +kernel)
  have u4 := port inv 401502842585 743008370688 22 1884169687 3486784401 v (by decide +kernel) (by decide +kernel)
  have e4 : P (209352188+387420489*v) ↔ P (1884169687+3486784401*v) := by
    apply l4.symm.trans
    apply Iff.trans _ u4
    change P (parent r4 (16+32*v)) ↔ P (9*parent r4 (16+32*v)-1) at q4
    convert q4 using 2 <;> dsimp [parent,r4] <;> omega
  have m5 := member (r:=r5) 7 (by decide +kernel)
  have q5 := affordable m5 v outside (by dsimp [r5,source,n]; omega) (by decide) (by dsimp [parent,r5]; omega) (by dsimp [parent,r5]; omega) (by dsimp [parent,r5,buy]; omega) below
  have l5 := port inv 14870475658 27518828544 22 23261357 43046721 v (by decide +kernel) (by decide +kernel)
  have u5 := port inv 133834280921 247669456896 22 209352188 387420489 v (by decide +kernel) (by decide +kernel)
  have e5 : P (23261357+43046721*v) ↔ P (209352188+387420489*v) := by
    apply l5.symm.trans
    apply Iff.trans _ u5
    change P (parent r5 (16+32*v)) ↔ P (9*parent r5 (16+32*v)-1) at q5
    convert q5 using 2 <;> dsimp [parent,r5] <;> omega
  unfold Q
  apply l3.trans
  apply e2.symm.trans
  apply e1.trans
  apply e0.symm.trans
  apply e5.trans
  apply e4.trans
  apply u3.symm.trans
  apply Iff.of_eq
  congr 1
  unfold buy
  omega
theorem residual_on_siblings : OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ∃ v, b=buy v ∧ v%1024≠939) := by
  rintro P inv b _ _ ⟨_,v,rfl,hv⟩ below
  exact siblings_paid inv v hv below
#print axioms unique_live
#print axioms siblings_paid
#print axioms residual_on_siblings
end CollatzConjecture.OneFamilySparseSixGate
