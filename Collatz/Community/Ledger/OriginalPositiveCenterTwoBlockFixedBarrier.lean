import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier

/-! # The two-block obstruction at every fixed physical grade

An explicit binary lift keeps the last term within twelve times the ternary
precision in bits, while ensuring full survival of both original sparse
sources. This permits the physical binary grade, both prior run lengths,
and the independent ordinary meeting delay to be prescribed together.
-/
namespace CollatzConjecture.OriginalPositiveCenterTwoBlockFixedBarrier

open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockSparseBarrier (clear_precision)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route)
open private possible_of_donor first_chain final_binary from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private child_second step from Collatz.Community.Ledger.OriginalSignedWallJointRank
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class entrance from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization
open private outer_ok from Collatz.Community.Ledger.OriginalSignedWallTerminalClass
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks

/-- The height 7H binary refinement gives a terminal cofactor at most 2^(3H).
The original parents are then sparse and their binary sizes remain bounded
in terms of H, irrespective of the chosen ternary residue. -/
private theorem bounded_start {d H s a : ℕ} (deep : 244≤d) (small : a<3^s) (width : 32 ≤ s)
    (room : 2*(d+s+5)≤3*H) (initial : 2*d+108≤H)
    (allow : 2^26*(2^d*a) ≡ 2264237915113009 [MOD 3^32]) :
    ∃ w B C, Odd w ∧ w ≡ a [MOD 3^s] ∧ H<w ∧ B+6=2^d*w ∧
      OriginalReturnClockBarrier.Barrier B d ∧ OriginalSignedWallJointRank.Step B C ∧
      Apart B H ∧ B≤2^(12*H) := by
  let F:=3^(d-11)
  let M:=3^s
  let P:=2^(7*H)
  have pp : 0<P := by dsimp only [P];positivity
  have mp : 0<M := by dsimp only [M];positivity
  have cop : P.Coprime (F*M) := by
    dsimp only [P,F,M];rw [←pow_add];exact (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨v,cut,select⟩:=linear_class (p:=P) (a:=F*M) (b:=F*a+7) (t:=0) pp cop
  let w:=a+M*(v+P)
  have addr : w ≡ a [MOD 3^s] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl a)
  have same : v+P ≡ v [MOD P] := by simp [Nat.ModEq]
  obtain ⟨q,eqn⟩:=Nat.modEq_zero_iff_dvd.mp ((select (v+P)).mpr same)
  have near : F*w+7=P*q := calc
    _=F*a+7+(F*M)*(v+P) := by dsimp only [w];ring
    _=_ := eqn
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,Nat.mul_zero] at near;omega
  have wmax : w≤(3*M)*P := calc
    _≤M*P+M*(2*P) := Nat.add_le_add (small.le.trans (Nat.le_mul_of_pos_right _ pp))
      (Nat.mul_le_mul_left _ (by omega : v+P≤2*P))
    _=_ := by ring
  have qmax : q≤F*(3*M)+7 := by
    apply Nat.le_of_mul_le_mul_left _ pp
    calc
      P*q=F*w+7 := near.symm
      _≤F*((3*M)*P)+7*P := Nat.add_le_add (Nat.mul_le_mul_left _ wmax) (Nat.le_mul_of_pos_right _ pp)
      _=_ := by ring
  have ternary : 3*M≤2^(2*(s+1)) := calc
    _=3^(s+1) := (pow_succ' ..).symm
    _≤(2^2)^(s+1) := Nat.pow_le_pow_left (by decide) _
    _=_ := (pow_mul ..).symm
  have baseBound : F*(3*M)≤2^(2*(d+s+1)) := calc
    _≤3^d*3^(s+1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) (pow_succ' ..).ge
    _=3^(d+s+1) := by rw [←pow_add, Nat.add_assoc]
    _≤(2^2)^(d+s+1) := Nat.pow_le_pow_left (by decide) _
    _=_ := (pow_mul ..).symm
  have fp : 0<F*(3*M) := by dsimp only [F];positivity
  have qsize : q≤2^(3*H) := calc
    _≤8*(F*(3*M)) := by omega
    _≤8*2^(2*(d+s+1)) := Nat.mul_le_mul_left _ baseBound
    _=2^(3+2*(d+s+1)) := (pow_add (2:ℕ) 3 (2*(d+s+1))).symm
    _≤_ := Nat.pow_le_pow_right (by decide) (by omega)
  have pw : P≤w := (Nat.le_add_left P v).trans ((Nat.le_mul_of_pos_left _ mp).trans (Nat.le_add_left _ a))
  have long : H<w := ((Nat.lt_two_pow_self (n:=H)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : H≤7*H))).trans_le pw
  have even : 2∣F*w+7 := near ▸ ((dvd_pow_self 2 (by omega : 7*H≠0)).trans (dvd_mul_right P q))
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra bad
    obtain ⟨i,eqw⟩:=Nat.dvd_of_mod_eq_zero (by omega : w%2=0)
    rw [eqw,show F*(2*i)=2*(F*i) by ring] at even
    omega
  let B:=2^d*w-6
  have four:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤d)
  change 8≤2^d at four
  have head:=Nat.mul_le_mul_right w four
  have wp : 0<w := by omega
  have wb : w≤B := by dsimp only [B];omega
  have mass : B+6=2^d*w := Nat.sub_add_cancel (by omega)
  have inc : OriginalSignedWallCofactors.Incidence B := by
    unfold OriginalSignedWallCofactors.Incidence;rw [mass]
    exact (((addr.of_dvd (pow_dvd_pow 3 width)).mul_left (2^d)).mul_left (2^26)).trans allow
  obtain ⟨_,_,_,C,link⟩:=OriginalSignedWallCofactors.row_and_child deep mass wp inc
  have credit : 2*(d+3*H)+108≤7*H := by omega
  have parent:=OriginalSignedWallSevenShadows.parent_sparse deep mass wp inc qp qsize near credit
  have child:=child_second deep mass wp inc link qp qsize near credit
  have wall:=OriginalReturnClockBarrier.full (wp.trans_le wb) deep odd mass
  have maxSize : B≤2^(12*H) := calc
    _≤2^d*w := by dsimp only [B];omega
    _≤2^d*((3*M)*P) := Nat.mul_le_mul_left _ wmax
    _≤2^d*(2^(2*(s+1))*P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P ternary)
    _=2^(d+2*(s+1)+7*H) := by dsimp only [P];rw [←pow_add,←pow_add,Nat.add_assoc]
    _≤_ := Nat.pow_le_pow_right (by decide) (by omega)
  have wide : 2*3^H<B := calc
    _≤2*(2^2)^H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _=2^(1+2*H) := by rw [←pow_mul,pow_add];rfl
    _<P := Nat.pow_lt_pow_right (by decide) (by omega)
    _≤B := pw.trans wb
  refine ⟨w,B,C,odd,addr,long,mass,wall,step parent child link,?_,maxSize⟩
  intro i hi j hj hit
  have sub:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (max_le hi hj))
  have same:=(OriginalMeetingClockDichotomy.short_meeting (sub.trans_lt wide) hit).1
  subst j
  by_cases early : i≤d
  · exact wall.apart i early i early hit
  · have strict:=OriginalSignedWallFixedGradeDelay.post_exit deep (wp.trans_le wb) wp mass
      (by omega : 36≤7*H) qp near (i-d) (by omega)
    rw [show d+(i-d)=i by omega] at strict
    exact strict.ne hit.symm

/-- Every fixed physical grade d, both prior lengths and the ordinary
meeting delay are retained. Arbitrarily large genuine terminals on either
center miss all direct positive admitted smaller OⁿEᵐ donors on both arms. -/
theorem genuine (d k r N L h₀ b : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ H≥h₀, ∃ w B C Z Y, Odd w ∧ L<w ∧ L<B ∧ L<Y ∧ 3^(H+2)≤Y ∧ B≤2^(12*H) ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B (N+52) ∧ TerminalRun r Z Y ∧ Apart Y N ∧
      Y ≡ 328092159 [MOD 2^30] ∧ Y ≡ b [MOD 3^(H+2)] ∧
      ∀ {c X n m : ℕ}, 0<c → c%9=1 → c<Y → (X=Y ∨ X=upper Y) → ¬Route (word n m) c X := by
  let h:=244+2*(d+N+L+h₀+24*(k+1)+19*(r+1))
  obtain ⟨H,oneOf,noL,noU⟩:=clear_precision h b (by dsimp only [h];omega) sector
  have room : 244+2*(d+N+L+h₀+24*(k+1)+19*(r+1))≤H := by change h≤H;omega
  let s:=H+2
  let p:=19*(r+1)+s
  let S₀:=24*(k+1)+p
  have prec : 3 ≤ s := by dsimp only [s];omega
  have wide : 11≤p := by dsimp only [p];omega
  obtain ⟨a,_,selG⟩:=OriginalSignedWallExitTerminalClass.address_class (r+1) s b
  obtain ⟨y,tmp,ph⟩:=OriginalSignedWallExitTerminalClass.exact_iff.mp ((selG a).mpr (Nat.ModEq.refl a))
  have g10:=ten (entrance tmp (grade_of_class prec (grade_centers sector) ph))
  obtain ⟨t,small,selF⟩:=OriginalSignedWallTerminalClass.address_class d k p a
  have allow:=outer_ok wide g10 ((selF t).mpr (Nat.ModEq.refl t))
  obtain ⟨w,B,C,odd,phase,far,mass,wall,first,late,size⟩:=bounded_start (s:=S₀) (H:=H) deep small
    (by dsimp only [S₀,p,s];omega) (by dsimp only [S₀,p,s];omega) (by omega) allow
  obtain ⟨Z,chain,source⟩:=first_chain wide g10 mass wall first ((selF w).mpr phase)
  obtain ⟨Y,terminal,near⟩:=(OriginalSignedWallExitTerminalClass.terminal_iff prec
    (grade_centers sector) (dyadic chain.run chain.dyadic)).mp ((selG Z).mpr source)
  have Ysmall : Y<B := (terminal.run.le.trans chain.run.le).trans_lt first.same_pair.smaller
  have smallB : b<3^s := by
    have highPow:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) prec
    change 27≤3^s at highPow;omega
  have minY : 3^s≤Y := by
    by_contra! low
    have eq:=near.eq_of_lt_of_lt low smallB
    have prof:=terminal.profile
    omega
  have HL : H<3^s := (H.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp only [s];omega))
  have delayed : Apart B (N+52) := fun i hi j hj=>late i (by omega) j (by omega)
  refine ⟨H,by omega,w,B,C,Z,Y,odd,by omega,by omega,by omega,minY,size,first.parent_sparse,first.child_sparse,
    chain,delayed,terminal,(prefix_replay chain terminal).apart delayed,final_binary terminal,near,?_⟩
  intro c X n m positive admitted cheaper arm path
  have scope : b≤Y := smallB.le.trans minY
  rcases arm with arm|arm
  · exact noL (possible_of_donor sector scope near (Ysmall.le.trans size) positive admitted cheaper (.inl ⟨arm,rfl⟩) path)
  · exact noU (possible_of_donor sector scope near (Ysmall.le.trans size) positive admitted cheaper (.inr ⟨arm,rfl⟩) path)

#print axioms genuine
end CollatzConjecture.OriginalPositiveCenterTwoBlockFixedBarrier
