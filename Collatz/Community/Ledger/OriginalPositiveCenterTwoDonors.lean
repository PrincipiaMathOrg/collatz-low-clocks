import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlock
import Collatz.Community.Ledger.OriginalSignedWallInverseClocks

/-! # Two affordable ordinary donors on the same terminal pair

Two successive ternary refinements prescribe independent odd blocks and
halving tails into the two arms of a single original terminal. The lower
starts of the donors form an equivalent ordinary meeting problem. Both
starts are admitted and their upper endpoints have residue eight modulo nine.
-/
namespace CollatzConjecture.OriginalPositiveCenterTwoDonors

open Function
open OriginalPositiveCenterTwoBlock (Return word_counts even_clock address_class at_cofactor)
open OriginalSinglePairReduction (upper Invariant)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingPhysicalBitHorizonWords (itinerary)
open private sym trans of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
local notation "T" => shortcutStep

/-- Divide a refined ternary class by the exact fixed factor in X+off=3^e*Y.
The resulting class retains all original digits of Y. -/
theorem pullback {p s e off a x u : ℕ} (depth : p ≤ s) (base : x+off=3^e*a)
    (near : u ≡ x [MOD 3^(e+p)]) :
    ∃ z<3^s, z ≡ a [MOD 3^p] ∧ ∀ {Y X}, Y ≡ z [MOD 3^s] → X+off=3^e*Y →
      X ≡ u [MOD 3^(e+s)] := by
  have shifted:=near.add_right off
  rw [base,pow_add] at shifted
  have divides : 3^e∣u+off := Nat.modEq_zero_iff_dvd.mp
    ((shifted.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨v,ev⟩:=divides
  rw [ev] at shifted
  have classV:=Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^e≠0) shifted
  have rep:=Nat.mod_modEq v (3^s)
  refine ⟨v%3^s,Nat.mod_lt _ (by positivity),(rep.of_dvd (pow_dvd_pow 3 depth)).trans classV,?_⟩
  intro Y X ph eqn
  have lifted:=(ph.trans rep).mul_left' (3^e)
  rw [←eqn,←ev,←pow_add] at lifted
  exact Nat.ModEq.add_right_cancel' off lifted

private theorem order {k m X C D : ℕ} (h : Return k m X C D) : C≤D := by
  obtain ⟨v,_,_,rfl,rfl⟩:=h.cofactor
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_right
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem price_mul {k m X C D M : ℕ} (h : Return k m X C D) (kp : 0<k)
    (rate : M*tariff*2^m≤3^k) : M*tariff*C<X ∧ M*tariff*D<X := by
  obtain ⟨v,vp,mass,_,hD⟩:=h.cofactor
  have label : 3^k*(D+1)=2^m*X+1 := calc
    _=3^k*(3^(2*k)*v) := by rw [hD,Nat.sub_add_cancel (by positivity : 0<3^(2*k)*v)]
    _=3^(3*k)*v := by rw [show 3*k=k+2*k by omega,pow_add];ring
    _=_ := mass
  have gain : 1<3^k := Nat.one_lt_pow kp.ne' (by decide)
  rw [Nat.mul_add,Nat.mul_one] at label
  have paid : M*tariff*D<X := Nat.lt_of_mul_lt_mul_left (a:=2^m) <| calc
    _=(M*tariff*2^m)*D := by ring
    _≤3^k*D := Nat.mul_le_mul_right _ rate
    _<2^m*X := by omega
  exact ⟨(Nat.mul_le_mul_left _ (order h)).trans_lt paid,paid⟩

/-- A unit target class can be refined to supply any fixed multiple of the
tariff. The even clock and subsequent odd length can each exceed any bound. -/
theorem refine_unit (p b M F t : ℕ) (precision : 0<p) (unit : ¬3∣b)
    (factor : F*tariff≤2^t) :
    ∃ m>max M p, ∀ k≥m+max 21 t, ∃ u<3^(3*k+2), u ≡ b [MOD 3^p] ∧
      ∀ X, X ≡ u [MOD 3^(3*k+2)] → ∃ C D, Return k m X C D ∧
        F*tariff*C<X ∧ F*tariff*D<X := by
  obtain ⟨m,big,base⟩:=even_clock p b (max M p) precision unit
  refine ⟨m,big,?_⟩
  intro k room
  have prec := (le_max_right M p).trans_lt big
  have baseRoom := le_max_left 21 t
  have scaleRoom := le_max_right 21 t
  obtain ⟨u,small,near,all⟩:=address_class (n:=3*k) (by omega) base
  refine ⟨u,small,near,?_⟩
  intro X addr
  obtain ⟨v,vp,eqn,ad⟩:=all X addr
  have h:=at_cofactor (k:=k) (by omega) vp eqn ad
  have rate : F*tariff*2^m≤3^k := calc
    _≤2^t*2^m := Nat.mul_le_mul_right _ factor
    _=2^(t+m) := (pow_add ..).symm
    _≤3^(t+m) := Nat.pow_le_pow_left (by decide) _
    _≤3^k := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨_,_,h,price_mul h (by omega) rate⟩

structure Donors (k m l n Y A D C E : ℕ) : Prop where
  lower : Return k m Y A D
  upper_donor : Return l n (OriginalSinglePairReduction.upper Y) C E
  upper_price : tariff*C<Y
  upper_aux_price : tariff*E<Y

/-- The second address is pulled back through 9Y−1. It has precisely 3l
digits after the two fixed ternary places are cancelled. -/
theorem addresses (H b M N : ℕ) (hp : 0<H) (unit : ¬3∣b) :
    ∃ m>M, ∀ k≥m+21, ∃ n>N, ∀ l≥n+24, ∃ a<3^(3*l), a ≡ b [MOD 3^H] ∧
      ∀ Y>0, Y ≡ a [MOD 3^(3*l)] → ∃ A D C E, Donors k m l n Y A D C E := by
  obtain ⟨m,mb,first⟩:=refine_unit H b M 1 21 hp unit (by decide)
  refine ⟨m,(le_max_left ..).trans_lt mb,?_⟩
  intro k kroom
  obtain ⟨u,_,near,first⟩:=first k (by simpa only [max_self] using kroom)
  let p:=3*k+2
  let top:=u+3^p
  have topPos : 0<top := by dsimp only [top];positivity
  have shifted : top ≡ u [MOD 3^p] := by dsimp only [top];simp [Nat.ModEq]
  have base : upper top+1=3^2*top := by unfold upper;omega
  have topUnit : ¬3∣upper top := by unfold upper;omega
  obtain ⟨n,nb,second⟩:=refine_unit (2+p) (upper top) N 9 24 (by omega) topUnit (by decide)
  refine ⟨n,(le_max_left ..).trans_lt nb,?_⟩
  intro l lroom
  obtain ⟨v,_,above,second⟩:=second l (by simpa only [show max 21 24=24 by decide] using lroom)
  have np:=(le_max_right N (2+p)).trans_lt nb
  obtain ⟨a,small,orig,good⟩:=pullback (s:=3*l) (by omega) base above
  have under : a ≡ u [MOD 3^p] := orig.trans shifted
  have hp' : H≤p := by
    have := (le_max_right M H).trans_lt mb
    dsimp only [p];omega
  refine ⟨a,small,(under.of_dvd (pow_dvd_pow 3 hp')).trans near,?_⟩
  intro Y yp place
  obtain ⟨A,D,left,_,_⟩:=first Y ((place.of_dvd (pow_dvd_pow 3 (by omega : p≤3*l))).trans under)
  have physical : upper Y+1=3^2*Y := by unfold upper;omega
  have addr:=good place physical
  rw [Nat.add_comm 2] at addr
  obtain ⟨C,E,right,cost,aux⟩:=second (upper Y) addr
  unfold upper at cost aux
  rw [Nat.mul_assoc 9] at cost aux
  exact ⟨A,D,C,E,left,right,by omega,by omega⟩

private theorem clock {k m Y A D : ℕ} (h : Return k m Y A D) : T^[3*k+m] A=Y := by
  rw [←(word_counts (3*k) m).1]
  exact (itinerary h.lower).1

theorem Donors.meeting {k m l n Y A D C E : ℕ} (h : Donors k m l n Y A D C E) :
    Meet Y (upper Y) ↔ Meet A C := by
  have left : Meet A Y := ⟨3*k+m,0,clock h.lower⟩
  have right : Meet C (upper Y) := ⟨3*l+n,0,clock h.upper_donor⟩
  exact ⟨fun hit=>trans left (trans hit (sym right)),fun hit=>trans (sym left) (trans hit right)⟩

theorem Donors.original_meeting {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : ExactChain d k₀ w B C₀ Z) (terminal : TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) : Meet B (upper B) ↔ Meet A C :=
  (terminal.original start).1.meeting.trans h.meeting

theorem Donors.different_arms {k m l n Y A D C E : ℕ} (h : Donors k m l n Y A D C E) :
    C≠upper A ∧ A≠upper C := by
  have l:=h.lower.admitted
  have r:=h.upper_donor.admitted
  unfold upper
  omega

/-- Independent-clock separation transfers to the two individual donors.
The required reserve is the larger of their ordinary route lengths. -/
theorem Donors.apart {k m l n Y A D C E N : ℕ} (h : Donors k m l n Y A D C E)
    (late : Apart Y (N+max (3*k+m) (3*l+n))) :
    ∀ i≤N, ∀ j≤N, T^[i] A≠T^[j] C := by
  let t:=3*k+m
  let u:=3*l+n
  have lt : T^[t] A=Y := clock h.lower
  have ut : T^[u] C=upper Y := clock h.upper_donor
  intro i hi j hj hit
  apply late (i+u) (by exact Nat.add_le_add hi (le_max_right ..)) (j+t)
    (by exact Nat.add_le_add hj (le_max_left ..))
  change T^[i+u] Y=T^[j+t] (upper Y)
  rw [←ut,←lt,←iterate_add_apply,←iterate_add_apply]
  have adv:=congrArg (T^[t+u]) hit
  simp only [←iterate_add_apply] at adv
  simpa only [show i+u+t=t+u+i by omega,show j+t+u=t+u+j by omega] using adv

/-- Both donor labels and both auxiliary labels fit the original sparse rank. -/
theorem Donors.original_prices {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : ExactChain d k₀ w B C₀ Z) (terminal : TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) : V A<V B ∧ V D<V B ∧ V C<V B ∧ V E<V B := by
  have smaller : Y<B := (terminal.run.le.trans start.run.le).trans_lt start.first.same_pair.smaller
  have rankB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse start.first.parent_sparse
  have paid {x : ℕ} (cost : tariff*x<Y) : V x<V B :=
    (rank_bounds x).2.trans_lt ((cost.trans smaller).trans_eq rankB.symm)
  exact ⟨paid h.lower.lower_price,paid h.lower.auxiliary_price,paid h.upper_price,paid h.upper_aux_price⟩

/-- Both admitted donors invoke the literal callback at the original sparse
rank. The resulting comparison uses the upper endpoints of their two
auxiliary labels. -/
theorem Donors.original_agreement {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : ExactChain d k₀ w B C₀ Z) (terminal : TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P (upper B)) ↔ (P (upper D) ↔ P (upper E)) := by
  obtain ⟨pa,_,pc,_⟩:=h.original_prices start terminal
  have paid {x : ℕ} (cost : V x<V B) (adm : x%9=1) : P x ↔ P (upper x) :=
    below x (by omega) adm cost
  have left : P Y ↔ P (upper D) :=
    (of_meet inv (show Meet Y A from ⟨0,3*k+m,(clock h.lower).symm⟩)).trans
      ((paid pa h.lower.admitted).trans
        (of_meet inv (show Meet (upper A) (upper D) from ⟨3*k,0,h.lower.upper_arm⟩)))
  have right : P (upper Y) ↔ P (upper E) :=
    (of_meet inv (show Meet (upper Y) C from ⟨0,3*l+n,(clock h.upper_donor).symm⟩)).trans
      ((paid pc h.upper_donor.admitted).trans
        (of_meet inv (show Meet (upper C) (upper E) from ⟨3*l,0,h.upper_donor.upper_arm⟩)))
  exact ((terminal.original start).1.agreement inv).trans (iff_congr left right)

private theorem large_donor {k m X A D L : ℕ} (h : Return k m X A D)
    (source : 3^(3*k)*(L+1)<X) : L<A := by
  obtain ⟨v,_,mass,rfl,_⟩:=h.cofactor
  by_contra! small
  have vpos:=Nat.le_mul_of_pos_left v (by positivity : 0<(2:ℕ)^(3*k))
  have bound:=Nat.mul_le_mul_left (3^(3*k)) (by omega : v≤L+1)
  have xpos:=Nat.le_mul_of_pos_left X (by positivity : 0<(2:ℕ)^m)
  omega

/-- At every prescribed depth near either center, one genuine two-run
terminal carries both donors at once. The outer pair, terminal pair and
donor pair can all be forced past the prescribed independent-clock delay. -/
theorem cofinal (d k₀ r H b N M₁ M₂ : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ m>M₁, ∀ k≥m+21, ∃ n>M₂, ∀ l≥n+24, ∃ a<3^(3*l), a ≡ b [MOD 3^H] ∧
      ∀ L, ∃ w>L, Odd w ∧ ∃ B C₀ Z Y A D C E, L<B ∧ S B ∧ S C₀ ∧
        ExactChain d k₀ w B C₀ Z ∧ Apart B (N+max (3*k+m) (3*l+n)+52) ∧
        TerminalRun r Z Y ∧ L<Y ∧ L<A ∧ L<C ∧ Y ≡ a [MOD 3^(3*l)] ∧
        Donors k m l n Y A D C E ∧ Apart Y (N+max (3*k+m) (3*l+n)) ∧
        ∀ i≤N, ∀ j≤N, T^[i] A≠T^[j] C := by
  let h:=max H 3
  have minH : 3≤h := le_max_right ..
  have unit : ¬3∣b := by rcases sector with rfl|rfl <;> decide
  obtain ⟨m,mb,first⟩:=addresses h b M₁ M₂ (by omega) unit
  refine ⟨m,mb,?_⟩
  intro k room
  obtain ⟨n,nb,second⟩:=first k room
  refine ⟨n,nb,?_⟩
  intro l next
  obtain ⟨a,small,near,use⟩:=second l next
  refine ⟨a,small,near.of_dvd (pow_dvd_pow 3 (le_max_left ..)),?_⟩
  intro L
  let cut:=L+3^(3*k)*(L+1)+3^(3*l)*(L+1)
  have floor : L≤cut := by dsimp only [cut];omega
  have grade:=grade_of_class minH (grade_centers sector) near
  obtain ⟨w,big,odd,B,C₀,Z,Y,outer,start,late,terminal,far,phase⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k₀ r (3*l) a
      (N+max (3*k+m) (3*l+n)+52) cut deep (by omega) grade
  have yp : 0<Y := by omega
  obtain ⟨A,D,C,E,donors⟩:=use Y yp phase
  have firstSize : 3^(3*k)*(L+1)<Y := by dsimp only [cut] at far;omega
  have nextSize : 3^(3*l)*(L+1)<upper Y := by dsimp only [cut] at far;unfold upper;omega
  have delay:=(prefix_replay start terminal).apart late
  exact ⟨w,floor.trans_lt big,odd,B,C₀,Z,Y,A,D,C,E,floor.trans_lt outer,start.first.parent_sparse,
    start.first.child_sparse,start,late,terminal,floor.trans_lt far,large_donor donors.lower firstSize,
    large_donor donors.upper_donor nextSize,phase,donors,delay,donors.apart delay⟩

#print axioms addresses
#print axioms Donors.meeting
#print axioms Donors.apart
#print axioms Donors.original_agreement
#print axioms cofinal
end CollatzConjecture.OriginalPositiveCenterTwoDonors
