import Collatz.Community.Ledger.OriginalSignedWallSharedLift
import Collatz.Community.Ledger.OriginalSignedWallSevenShadows
import Collatz.Community.Ledger.OriginalSignedWallChildSurvival
import Collatz.Community.Ledger.OriginalReturnUpperExit
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # A paid single child at every fixed binary grade

Both the original parent and the strictly smaller child pass actual paper
requests. The two crossed ordinary paths therefore pay the original
rank. At every fixed binary grade these parents occur arbitrarily far
out in every compatible ternary cofactor class.
-/
namespace CollatzConjecture.OriginalSignedWallJointRank

open Function
open OriginalSignedWallSingleChild (SingleChild Chart)
open OriginalSignedWallCofactors (Incidence)
open OriginalSinglePairReduction (upper Invariant)
open OriginalParentReturnWords (Meet)
open OriginalReturnClockBarrier (Barrier)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (source parent drops sparse_of_request rank_at_sparse)
open OriginalSignedWallChildSurvival (row source_window source_coordinates)
open OriginalSignedWallSevenShadows (seven_shadows second_window uniform_credit)
open private row_mem entrance Q P from Collatz.Community.Ledger.OriginalSignedWallChildSurvival
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
local notation "T" => shortcutStep

/-- Exact forward correspondences, including the price at the two
original sparse ranks. The lower clock has no dependence on the height. -/
structure Step (B C : ℕ) : Prop where
  parent_sparse : S B
  child_sparse : S C
  same_pair : SingleChild .profileTen B C
  paid : V C<V B

theorem Step.callback {B C : ℕ} (s : Step B C) {F : ℕ→Prop} (inv : Invariant F)
    (below : TriplingAgreementBelowWith V F B) : F B ↔ F (upper B) :=
  (s.same_pair.coupled.agreement inv).mpr (below C s.same_pair.positive s.same_pair.admitted s.paid)

theorem Step.meeting {B C : ℕ} (s : Step B C) :
    Meet B (upper B) ↔ Meet C (upper C) := s.same_pair.coupled.meeting

private theorem step {B C : ℕ} (sB : S B) (sC : S C) (child : SingleChild .profileTen B C) :
    Step B C := by
  refine ⟨sB,sC,child,?_⟩
  change TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 C <
    TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 B
  rw [rank_at_sparse sC,rank_at_sparse sB]
  exact child.smaller

/-- Every parent in the cofactor cone has the actual one-child payment. -/
theorem cone {B d w : ℕ} (deep : 244≤d) (mass : B+6=2^d*w) (wp : 0<w)
    (budget : w≤2^(d/2)) (inc : Incidence B) : ∃ C, Step B C := by
  obtain ⟨sB,C,link⟩:=OriginalSignedWallCofactors.resolve deep mass wp budget inc
  have sC:=OriginalSignedWallChildSurvival.child_survives deep wp mass budget inc link.equation
  exact ⟨C,step sB sC link⟩

private theorem child_second {B C d w H q r : ℕ} (deep : 244≤d) (mass : B+6=2^d*w)
    (wp : 0<w) (inc : Incidence B) (link : SingleChild .profileTen B C) (qp : 0<q) (bound : q≤2^r)
    (near : 3^(d-11)*w+7=2^H*q) (room : 2*(d+r)+108≤H) : S C := by
  obtain ⟨t,ct,form⟩:=source_coordinates deep wp mass inc link.equation
  let x:=source row t
  let n:=d-26
  change Q*x+P=2^63*(2^n*w) at form
  obtain ⟨_,_,head⟩:=entrance form
  have seed : T^[63] x=2^n*(14348907*w)-1 := by
    have alt : 14348907*(2^n*w)=2^n*(14348907*w) := by ring
    rw [alt] at head;omega
  have top : T^[63+n] x=3^(d-11)*w-1 := by
    have e : n+15=d-11 := by dsimp only [n];omega
    have coeff : 3^n*(14348907*w)=3^(d-11)*w := by
      rw [show 14348907=(3:ℕ)^15 by decide +kernel,←Nat.mul_assoc,←pow_add,e]
    rw [Nat.add_comm 63 n,iterate_add_apply,seed,TriplingProfile214ThickOriginalS.odd_run_endpoint n _ (by positivity),coeff]
  have tri := (seven_shadows (by omega : 36≤H) qp near).1
  have atp : T^[(63+n)+3] x=2^(H-3)*q-1 := by
    rw [Nat.add_comm (63+n) 3,iterate_add_apply,top];exact tri
  have room3 : 2^(63+n+3)≤3^42*3^n :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 63+n+3≤63+n+d/2)).trans
      (OriginalSignedWallChildSurvival.reserve deep)
  have first:=source_window form room3
  have yz : x+1≤2^d*w := by
    have ex : 63+n=37+d := by dsimp only [n];omega
    have scale : Q*x+P=2^37*(2^d*w) := calc
      _ = 2^63*(2^n*w) := form
      _ = 2^(63+n)*w := by rw [pow_add];ring
      _ = _ := by rw [ex,pow_add];ring
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^37)
    rw [←scale]
    change 137438953472*(x+1)≤7625597484987*x+10542738392771
    omega
  have wle : w≤2^H*q := by
    have fpos : 0<(3:ℕ)^(d-11) := by positivity
    exact (Nat.le_mul_of_pos_left _ fpos).trans ((Nat.le_add_right _ _).trans_eq near)
  have maxx : x+1≤2^(d+H)*q := calc
    _ ≤ 2^d*w := yz
    _ ≤ 2^d*(2^H*q) := Nat.mul_le_mul_left _ wle
    _ = _ := by rw [pow_add];ring
  have size : Nat.size x≤((63+n)+3)+(H-3)+r := by
    have z : Nat.size x≤d+H+r := Nat.size_le.mpr (by
      rw [pow_add (2:ℕ) (d+H) r]
      exact (Nat.lt_of_succ_le maxx).trans_le (Nat.mul_le_mul_left _ bound))
    dsimp only [n];omega
  have credit : 2^r*(x+1)≤3^(H-3)*q := calc
    _ ≤ 2^r*(2^(d+H)*q) := Nat.mul_le_mul_left _ maxx
    _ = 2^(d+H+r)*q := by rw [pow_add (2:ℕ) (d+H) r];ring
    _ ≤ 3^(H-36)*q := Nat.mul_le_mul_right _ (uniform_credit room)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega))
  rw [ct]
  apply sparse_of_request row_mem (by decide) (by change (32837626+26873856*t)%144=10;omega)
  exact (drops_false_iff_stays x (Nat.size x) x (by change 0<608103+497664*t;omega)).mpr
    (second_window qp first atp size credit)

/-- For every grade and every cofactor class compatible with the row
incidence, the actual paid reduction occurs arbitrarily far out in that
class. Every indicated parent retains the forward obstruction through d. -/
theorem cofinal {d s a : ℕ} (deep : 244≤d) (allow : 2^26*(2^d*a) ≡ 2264237915113009 [MOD 3^32])
    (N : ℕ) : ∃ w>N, Odd w ∧ w≡a [MOD 3^s] ∧
      ∃ B C, B+6=2^d*w ∧ Barrier B d ∧ Step B C := by
  obtain ⟨w,large,odd,modulo,H,q,r,qp,small,near,room⟩:=OriginalSignedWallSharedLift.lift d (max 32 s) a N
  let B:=2^d*w-6
  have floor : 6≤2^d*w := (by decide : 6≤2^3).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤d by omega)).trans (Nat.le_mul_of_pos_right _ odd.pos))
  have mass : B+6=2^d*w := Nat.sub_add_cancel floor
  have nonzero : 0<B := by
    have t : 7≤2^d*w := (by decide : 7≤2^3).trans
      ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤d by omega)).trans (Nat.le_mul_of_pos_right _ odd.pos))
    dsimp only [B];omega
  have inc : Incidence B := by
    unfold Incidence
    rw [mass]
    exact (((modulo.of_dvd (pow_dvd_pow 3 (le_max_left 32 s))).mul_left (2^d)).mul_left (2^26)).trans allow
  obtain ⟨_,_,_,C,link⟩:=OriginalSignedWallCofactors.row_and_child deep mass odd.pos inc
  have sB:=OriginalSignedWallSevenShadows.parent_sparse deep mass odd.pos inc qp small near room
  have sC:=child_second deep mass odd.pos inc link qp small near room
  exact ⟨w,large,odd,modulo.of_dvd (pow_dvd_pow 3 (le_max_right 32 s)),B,C,mass,
    OriginalReturnClockBarrier.full nonzero deep odd mass,step sB sC link⟩

/-- There is a compatible ternary cofactor class at every grade. -/
theorem every_grade {d : ℕ} (deep : 244≤d) (N : ℕ) :
    ∃ w>N, Odd w ∧ ∃ B C, B+6=2^d*w ∧ Barrier B d ∧ Step B C := by
  obtain ⟨a,_,_,allow⟩:=OriginalSignedWallCofactors.seed d
  obtain ⟨w,big,odd,_,tail⟩:=cofinal (s:=0) deep allow N
  exact ⟨w,big,odd,tail⟩

/-- The original pure-power signed-wall subfamily has a paid original
child even though its direct forward obstruction fills its binary horizon. -/
theorem pure (k : ℕ) : let d:=OriginalSignedWallChildSurvival.depth k; let B:=2^d-6
    B.log2+1=d ∧ Barrier B (B.log2+1) ∧ ∃ C, Step B C := by
  let d:=OriginalSignedWallChildSurvival.depth k
  let B:=2^d-6
  have deep : 244≤d := by dsimp only [d,OriginalSignedWallChildSurvival.depth];omega
  obtain ⟨t,_,form,_,size,bar⟩:=SparseReturnClockBarrier.progression (OriginalSignedWallChildSurvival.index k)
  let x:=TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row t
  change x+6=2^d at form
  change x.log2+1=d at size
  change Barrier x (x.log2+1) at bar
  have id : x=B := by dsimp only [B];omega
  have mass : B+6=2^d*1 := by simpa only [Nat.mul_one,id] using form
  have inc : Incidence B := by
    unfold Incidence
    rw [mass,Nat.mul_one]
    exact OriginalSignedWallChildSurvival.pure_incidence k
  rw [id] at size bar
  change B.log2+1=d ∧ Barrier B (B.log2+1) ∧ ∃ C, Step B C
  exact ⟨size,bar,cone deep mass (by decide) (Nat.succ_le_of_lt (by positivity : 0<(2:ℕ)^(d/2))) inc⟩

/-- At every sufficiently large grade there is a paid original child
even while the upper alone avoids both starting points of every cheaper
admitted pair during the parent's entire physical observation window. -/
theorem physical {d : ℕ} (deep : 6534≤d) : ∃ w<2*3^32, Odd w ∧ ∃ B C,
    B+6=2^d*w ∧ Step B C ∧ ∀ c j, 0<c → c<B → c%9=1 → j≤B.log2+1 →
      T^[j] (upper B)≠c ∧ T^[j] (upper B)≠upper c := by
  have floor : 244≤d := (by decide : 244≤6534).trans deep
  obtain ⟨w,small,odd,B,C,mass,inc,sB,link⟩:=OriginalSignedWallCofactors.every_grade d floor
  have budget : w≤2^(d/2) := small.le.trans ((by decide : 2*3^32≤2^52).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)))
  have sC:=OriginalSignedWallChildSurvival.child_survives floor odd.pos mass budget inc link.equation
  have enough : 121*((2*3^32:ℕ).size+2)≤d := (by decide +kernel : 121*((2*3^32:ℕ).size+2)≤6534).trans deep
  exact ⟨w,small,odd,B,C,mass,step sB sC link,fun _ _ => OriginalReturnUpperExit.bounded_cofactors mass small.le enough⟩

#print axioms cone
#print axioms cofinal
#print axioms every_grade
#print axioms pure
#print axioms physical
end CollatzConjecture.OriginalSignedWallJointRank
