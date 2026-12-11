import Collatz.Community.Ledger.OriginalTwoDonorUniformBridge

/-! # The uniform two-callback bridge on genuine sparse input pairs

One fixed ternary class of Y supplies the lower donor. The class can be
refined to retain an arbitrarily long independent upper scalar donor.
Every choice of original binary grade and both earlier run lengths has
cofinally many genuine sparse realizations.
-/
namespace CollatzConjecture.OriginalTwoDonorUniformRealization

open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalTwoDonorUniformBridge (Bridge)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
set_option exponentiation.threshold 1024
set_option Elab.async false

/-- A single ternary class works for every terminal in the physical binary profile. -/
theorem address : ∃ a<3^146, a ≡ 82 [MOD 243] ∧
    ∀ Y, Y ≡ a [MOD 3^146] → ∃ A D, Return 48 27 Y A D := by
  obtain ⟨a,small,near,use⟩:=OriginalPositiveCenterTwoBlock.address_class
    (m:=27) (n:=144) (H:=5) (b:=82) (by decide) (by decide +kernel)
  refine ⟨a,small,near,?_⟩
  intro Y phase
  obtain ⟨v,vp,mass,ad⟩:=use Y phase
  exact ⟨_,_,OriginalPositiveCenterTwoBlock.at_cofactor (k:=48) (m:=27) (by decide) vp mass ad⟩

private theorem upper_form {Y : ℕ} (positive : 0<Y) : upper Y+1=3^2*Y ∧ ¬3∣upper Y := by
  unfold upper
  omega

private theorem trim {Y C : ℕ} (cost : 9*tariff*C<upper Y) : tariff*C<Y := by
  rw [Nat.mul_assoc 9] at cost
  exact Nat.lt_of_mul_lt_mul_left (cost.trans_le (Nat.sub_le (9*Y) 1))

/-- The independent second scalar donor can be retained at any prescribed depth. -/
theorem addresses (M : ℕ) : ∃ n>M, ∀ l≥n+24, ∃ a<3^(3*l), a ≡ 82 [MOD 243] ∧
    ∀ Y>0, Y ≡ a [MOD 3^(3*l)] → ∃ A D C E, Donors 48 27 l n Y A D C E := by
  obtain ⟨u,_,near,first⟩:=address
  let top:=u+3^146
  have tp : 0<top := by dsimp only [top];positivity
  have shifted : top ≡ u [MOD 3^146] := by dsimp only [top];simp [Nat.ModEq]
  obtain ⟨base,unit⟩:=upper_form tp
  obtain ⟨n,big,second⟩:=OriginalPositiveCenterTwoDonors.refine_unit 148 (upper top) M 9 24
    (by decide) unit (by decide)
  refine ⟨n,(le_max_left ..).trans_lt big,?_⟩
  intro l room
  obtain ⟨v,_,above,next⟩:=second l (by simpa using room)
  have large:=(le_max_right M 148).trans_lt big
  have depth : 146≤3*l := by omega
  obtain ⟨a,small,orig,put⟩:=OriginalPositiveCenterTwoDonors.pullback (s:=3*l) (p:=146) (e:=2)
    depth base above
  have under:=orig.trans shifted
  refine ⟨a,small,(under.of_dvd (by decide +kernel : 243∣3^146)).trans near,?_⟩
  intro Y yp phase
  obtain ⟨A,D,lower⟩:=first Y ((phase.of_dvd (pow_dvd_pow 3 depth)).trans under)
  have addr:=put phase (upper_form yp).1
  rw [Nat.add_comm 2] at addr
  obtain ⟨C,E,high,paid,more⟩:=next (upper Y) addr
  exact ⟨A,D,C,E,lower,high,trim paid,trim more⟩

/-- For every grade from 244 and both arbitrary earlier run lengths, a
single refined class has the uniform bridge above every size, with both
outer sources sparse and independent original meetings delayed past N. -/
theorem cofinal (d k r N M : ℕ) (deep : 244≤d) :
    ∃ n>M, ∀ l≥n+24, ∃ a<3^(3*l), a ≡ 82 [MOD 243] ∧
    ∀ L, ∃ w>L, Odd w ∧ ∃ B C Z Y A D A' E H,
      L<B ∧ L<Y ∧ S B ∧ S C ∧ ExactChain d k w B C Z ∧ TerminalRun r Z Y ∧
      Y ≡ a [MOD 3^(3*l)] ∧ Apart B (N+52) ∧ Apart Y N ∧
      Donors 48 27 l n Y A D A' E ∧ Bridge Y A D H ∧ V A<V B ∧ V H<V B := by
  obtain ⟨n,large,pick⟩:=addresses M
  refine ⟨n,large,?_⟩
  intro l room
  obtain ⟨a,small,near,choose⟩:=pick l room
  refine ⟨a,small,near,?_⟩
  intro L
  have close : a ≡ 1 [MOD 27] := (near.of_dvd (by decide : 27∣243)).trans (by decide)
  have grade:=grade_of_class (s:=3) (by decide) (grade_centers (b:=1) (Or.inl rfl)) close
  have depth : 3≤3*l := by omega
  obtain ⟨w,wb,odd,B,C,Z,Y,big,chain,delay,terminal,yp,phase⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k r (3*l) a (N+52) L deep depth grade
  obtain ⟨A,D,A',E,donors⟩:=choose Y ((Nat.zero_le L).trans_lt yp) phase
  obtain ⟨H,h⟩:=OriginalTwoDonorUniformBridge.at_terminal terminal donors.lower
  obtain ⟨pA,pH⟩:=h.prices chain terminal
  exact ⟨w,wb,odd,B,C,Z,Y,A,D,A',E,H,big,yp,chain.first.parent_sparse,chain.first.child_sparse,
    chain,terminal,phase,delay,(prefix_replay chain terminal).apart delay,donors,h,pA,pH⟩

#print axioms address
#print axioms addresses
#print axioms cofinal
end CollatzConjecture.OriginalTwoDonorUniformRealization
