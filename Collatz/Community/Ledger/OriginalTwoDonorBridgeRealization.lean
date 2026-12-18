import Collatz.Community.Ledger.OriginalTwoDonorBridge

/-! # Cofinal sparse original parents supporting the third donor bridge

The shared sparse lift supplies the extra 31 binary digits. Independent
ternary refinement keeps the second scalar donor and can make its clocks
as large as prescribed.
-/
namespace CollatzConjecture.OriginalTwoDonorBridgeRealization

open Function
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalTwoDonorBridge (third)
open OneFamilyChainEndToEnd (V)
open private child_second step from Collatz.Community.Ledger.OriginalSignedWallJointRank
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private entrance from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization
open private cost grade_congr from Collatz.Community.Ledger.OriginalSignedWallIteratedDelay
open private outer_ok from Collatz.Community.Ledger.OriginalSignedWallTerminalClass
open private shifted_nine from Collatz.Community.Ledger.OriginalSignedWallIteration
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private outer_mass from Collatz.Community.Ledger.OriginalTwoDonorBridge
set_option exponentiation.threshold 1024
set_option Elab.async false

private theorem sparse_seed {s a : ℕ} (large : 32 ≤ s)
    (allow : 2^26*(2^245*a) ≡ 2264237915113009 [MOD 3^32]) (L : ℕ) :
    ∃ w>L, Odd w ∧ w ≡ a [MOD 3^s] ∧ 2^31∣3^234*w+7 ∧
      ∃ B C, B+6=2^245*w ∧ OriginalReturnClockBarrier.Barrier B 245 ∧
        OriginalSignedWallJointRank.Step B C := by
  obtain ⟨w,big,odd,phase,H,q,r,qp,small,near,room⟩ := OriginalSignedWallSharedLift.lift 245 s a L
  let B := 2^245*w-6
  have wp := odd.pos
  have floor : 6<2^245*w :=
    (by decide +kernel : 6<2^245).trans_le (Nat.le_mul_of_pos_right _ wp)
  have mass : B+6=2^245*w := Nat.sub_add_cancel floor.le
  have bp : 0<B := Nat.sub_pos_of_lt floor
  have inc : OriginalSignedWallCofactors.Incidence B := by
    unfold OriginalSignedWallCofactors.Incidence
    rw [mass]
    exact (((phase.of_dvd (pow_dvd_pow 3 large)).mul_left (2^245)).mul_left (2^26)).trans allow
  obtain ⟨_,_,_,C,link⟩ := OriginalSignedWallCofactors.row_and_child (by decide : 244≤245)
    mass wp inc
  have sB := OriginalSignedWallSevenShadows.parent_sparse (by decide : 244≤245)
    mass wp inc qp small near room
  have sC := child_second (by decide : 244≤245) mass wp inc link qp small near room
  have low : 2^31∣3^234*w+7 := by
    rw [show 3^234*w+7=2^H*q from near]
    have length : 31≤H := (by decide : 31≤108).trans ((Nat.le_add_left _ _).trans room)
    exact (pow_dvd_pow 2 length).trans (dvd_mul_right _ _)
  exact ⟨w,big,odd,phase,low,B,C,mass,OriginalReturnClockBarrier.full bp (by decide) odd mass,
    step sB sC link⟩

private theorem spine {s b : ℕ} (prec : 3 ≤ s) (val : OriginalSignedWallExitIteration.grade b=2)
    (L : ℕ) :
    ∃ w>L, Odd w ∧ 2^31∣3^234*w+7 ∧ ∃ B C Z Y, ExactChain 245 0 w B C Z ∧
      TerminalRun 0 Z Y ∧ Y ≡ b [MOD 3^s] := by
  obtain ⟨z,_,chooseG⟩ := OriginalSignedWallExitTerminalClass.address_class 1 s b
  obtain ⟨y,run,phase⟩ := OriginalSignedWallExitTerminalClass.exact_iff.mp
    ((chooseG z).mpr (Nat.ModEq.refl z))
  have grade := ten (entrance run (grade_of_class prec val phase))
  obtain ⟨a,_,chooseF⟩ := OriginalSignedWallTerminalClass.address_class 245 0 (19+s) z
  have wide : 11≤19+s := (by decide : 11≤19).trans (Nat.le_add_right _ _)
  have allow := outer_ok wide grade ((chooseF a).mpr (Nat.ModEq.refl a))
  obtain ⟨w,big,odd,address,low,B,C,mass,wall,first⟩ :=
    sparse_seed (s:=24+19+s) ((by decide : 32≤24+19).trans (Nat.le_add_right _ _)) allow L
  have pa : OriginalSignedWallTerminalClass.Address 245 0 (19+s) z w :=
    (chooseF w).mpr (by
      change w ≡ a [MOD 3^(24+(19+s))]
      rw [←Nat.add_assoc 24 19 s]
      exact address)
  obtain ⟨Z,F,ph⟩ := (OriginalSignedWallTerminalClass.exact_iff mass first).mp pa
  have residue : OriginalSignedWallIteration.centered Z ≡ OriginalSignedWallIteration.centered z
      [MOD 3^(10+1)] :=
    ((ph.of_dvd (pow_dvd_pow 3 wide)).mul_left 7551629537).add_right 1747985061190
  have gradeZ := grade_congr residue grade
  have admitted : Z%9=1 := (shifted_nine Z).mp ((cost Z 2).mpr
    ((by decide : 2≤10).trans_eq gradeZ.symm))
  have stop : ¬∃ U, OriginalSignedWallIteration.Edge Z U := by
    rintro ⟨U,edge⟩
    have m := (show OriginalSignedWallIteration.Run 1 Z U from .succ edge (.zero U)).grade_balance
    have more : 24≤OriginalSignedWallIteration.grade Z :=
      (Nat.le_add_right (24*1) _).trans_eq m
    rw [gradeZ] at more
    exact (by decide : ¬24≤10) more
  have cv := OriginalSignedWallChildGrade.chart_grade first.same_pair
  have bin : 2^8∣C+6 := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.add_pos_right C (by decide : 0<6)).ne').mpr
    ((by decide : 8≤23).trans_eq cv.symm)
  have ch : ExactChain 245 0 w B C Z := ⟨mass,wall,first,bin,F,admitted,gradeZ,stop⟩
  obtain ⟨Y,term,final⟩ := (OriginalSignedWallExitTerminalClass.terminal_iff prec val (dyadic F bin)).mp
    ((chooseG Z).mpr ph)
  exact ⟨w,big,odd,low,B,C,Z,Y,ch,term,final⟩

private theorem upper_form {Y : ℕ} (positive : 0<Y) : upper Y+1=3^2*Y ∧ ¬3∣upper Y := by
  unfold upper
  omega

private theorem enough {n l : ℕ} (large : 181<n) (room : n+24≤l) : 179≤3*l := by omega

private theorem trim {Y C : ℕ} (cost : 9*OriginalSignedWallIterationTariff.tariff*C<upper Y) :
    OriginalSignedWallIterationTariff.tariff*C<Y := by
  rw [Nat.mul_assoc 9] at cost
  exact Nat.lt_of_mul_lt_mul_left (cost.trans_le (Nat.sub_le (9*Y) 1))

private theorem both_addresses (M : ℕ) :
    ∃ n>M, ∀ l≥n+24, ∃ a, a ≡ 1 [MOD 27] ∧ ∀ Y>0, Y ≡ a [MOD 3^(3*l)] →
      ∃ A D C E, Donors 59 9 l n Y A D C E := by
  obtain ⟨u,_,near,first⟩ := OriginalPositiveCenterTwoBlock.address_class
    (m:=9) (n:=177) (H:=3) (b:=1) (by decide) (by decide)
  let top := u+3^179
  have tp : 0<top := by dsimp only [top]; positivity
  have shifted : top ≡ u [MOD 3^179] := by dsimp only [top]; simp [Nat.ModEq]
  obtain ⟨base,unit⟩ := upper_form tp
  obtain ⟨n,big,second⟩ := OriginalPositiveCenterTwoDonors.refine_unit 181 (upper top) M 9 24
    (by decide) unit (by decide)
  refine ⟨n,(le_max_left ..).trans_lt big,?_⟩
  intro l room
  obtain ⟨v,_,above,next⟩ := second l (by simpa using room)
  have np := (le_max_right M 181).trans_lt big
  have depth := enough np room
  obtain ⟨a,_,orig,put⟩ := OriginalPositiveCenterTwoDonors.pullback (s:=3*l) (p:=179) (e:=2)
    depth base above
  have under := orig.trans shifted
  refine ⟨a,(under.of_dvd (by decide +kernel : 27∣3^179)).trans near,?_⟩
  intro Y yp ph
  obtain ⟨v0,vp,eqn,ad⟩ := first Y ((ph.of_dvd (pow_dvd_pow 3 depth)).trans under)
  have low := OriginalPositiveCenterTwoBlock.at_cofactor (k:=59) (m:=9) (by decide) vp eqn ad
  have actual := (upper_form yp).1
  have addr := put ph actual
  rw [Nat.add_comm 2] at addr
  obtain ⟨C,E,high,paid,more⟩ := next (upper Y) addr
  exact ⟨_,_,C,E,low,high,trim paid,trim more⟩

private theorem sizes {L w B Y : ℕ} (big : L+3614857638803357691259<w)
    (first : B+6=2^245*w) (last : 3^43*Y+3614857638803357691259=2^313*w) :
    L<w ∧ L<B ∧ L<Y := by
  have wp : L<w := (Nat.le_add_right ..).trans_lt big
  have big6 : L+6<w :=
    (Nat.add_le_add_left (by decide : 6≤3614857638803357691259) L).trans_lt big
  have wb : w≤B+6 := (Nat.le_mul_of_pos_left w (by positivity : 0<2^245)).trans_eq first.symm
  refine ⟨wp,Nat.lt_of_add_lt_add_right (big6.trans_le wb),?_⟩
  by_contra! bad
  have high : 3^43*Y≤2^313*L := (Nat.mul_le_mul_left _ bad).trans
    (Nat.mul_le_mul_right L (by decide +kernel : 3^43≤2^313))
  have extra : 3614857638803357691259≤2^313*3614857638803357691259 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have opp := Nat.add_le_add high extra
  rw [last,←Nat.mul_add] at opp
  exact (Nat.mul_lt_mul_of_pos_left big (by positivity : 0<2^313)).not_ge opp

/-- Genuine sparse original parents carrying both scalar donors and the
third cheaper callback occur above every size. The second clock bound M
and every sufficiently large second donor height remain free. -/
theorem cofinal (M : ℕ) : ∃ n>M, ∀ l≥n+24, ∀ L, ∃ w>L, Odd w ∧
    ∃ B C Z Y A D A' E, L<B ∧ L<Y ∧ ExactChain 245 0 w B C Z ∧
      TerminalRun 0 Z Y ∧ Y ≡ 1 [MOD 27] ∧ Donors 59 9 l n Y A D A' E ∧
      2^31∣3^234*w+7 ∧ V A<V B ∧ V (third D)<V B ∧
      shortcutStep^[9] (third D)=upper D ∧
      shortcutStep^[362] (upper (third D))=shortcutStep^[344] (upper Y) := by
  obtain ⟨n,big,select⟩ := both_addresses M
  refine ⟨n,big,?_⟩
  intro l room L
  obtain ⟨a,phase,donors⟩ := select l room
  have grade := grade_of_class (s:=3) (by decide) (grade_centers (b:=1) (Or.inl rfl)) phase
  have prec : 3≤3*l := by omega
  obtain ⟨w,wp,odd,near,B,C,Z,Y,ch,term,addr⟩ := spine (s:=3*l) prec grade
    (L+3614857638803357691259)
  obtain ⟨bigW,bigB,bigY⟩ := sizes wp ch.mass (outer_mass ch term)
  obtain ⟨A,D,A',E,don⟩ := donors Y ((Nat.zero_le _).trans_lt bigY) addr
  have pa := (don.original_prices ch term).1
  obtain ⟨_,_,_,pb,lo,hi⟩ := OriginalTwoDonorBridge.third_data ch term near don.lower
  exact ⟨w,bigW,odd,B,C,Z,Y,A,D,A',E,bigB,bigY,ch,term,
    (addr.of_dvd (pow_dvd_pow 3 prec)).trans phase,don,near,pa,pb,lo,hi⟩

#print axioms cofinal
end CollatzConjecture.OriginalTwoDonorBridgeRealization
