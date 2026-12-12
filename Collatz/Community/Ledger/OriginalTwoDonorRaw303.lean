import Collatz.Community.Ledger.OriginalTwoDonorUniformRealization
import Collatz.Community.Ledger.ThreeSaturated303ResidueRank
import Collatz.Community.Ledger.SparsePhysicalTernary
import Collatz.Community.Ledger.OriginalSignedWallResidualRefinement
import Collatz.Community.Ledger.OriginalSignedWallResidualChain
import Collatz.Community.Ledger.OneFamilyResidual

/-! # A two-gate payment on raw row 303

A single ternary class supplies a terminating run of the second original-pair
rule directly from the row-303 parent. The last ordinary pair is bridged by
two earlier W303 comparisons. Every admitted member of the intervening run
has rank strictly above the original parent.
-/
namespace CollatzConjecture.OriginalTwoDonorRaw303

open OriginalSinglePairReduction (Coupled Invariant upper)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallExitIteration (Run Edge A Q G centered grade)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private root_class from Collatz.Community.Ledger.OriginalSignedWallExitIteration
open private accepted from Collatz.Community.Ledger.OriginalSignedWallResidualRefinement
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open OriginalTwoDonorUniformBridge (Bridge)
open ThreeSaturated303ResidueRank (W303)
open TriplingNineStackedThree (rank weight tier Free residueRank residueMultiplier)
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

set_option Elab.async false
set_option exponentiation.threshold 20000
set_option maxRecDepth 6000

/-- The two paid gates close a coupled original pair at any supplied rank. -/
theorem close {B Y D U H : ℕ} (coupling : Coupled B Y) (bridge : Bridge Y U D H)
    {W : ℕ → ℕ} (pU : W U<W B) (pH : W H<W B) {P : ℕ → Prop}
    (hp : Invariant P) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (upper B) := by
  apply (coupling.agreement hp).mpr
  have adm := bridge.lower.admitted
  calc
    P Y ↔ P U := of_meet hp ⟨0,_,(clock bridge.lower).symm⟩
    _ ↔ P (upper U) := below U (by omega) adm pU
    _ ↔ P (upper D) := of_meet hp ⟨3*48,0,bridge.lower.upper_arm⟩
    _ ↔ P (upper H) := of_meet hp ⟨0,132,bridge.to_residual.symm⟩
    _ ↔ P H := (below H bridge.positive bridge.admitted pH).symm
    _ ↔ P (upper Y) := of_meet hp ⟨162,3,bridge.to_terminal⟩

/-- Both older single-child signed charts require an input congruent to 19
modulo 27. Their equations already exclude a raw G input. -/
theorem older_charts_disjoint {B C : ℕ} (phase : B%27=10)
    (chart : OriginalSignedWallSingleChild.Chart) :
    ¬OriginalSignedWallSingleChild.SingleChild chart B C := by
  intro child
  have eq := child.equation
  let v:=chart.data
  have left : 3^v.degree*C+v.intercept ≡ v.intercept [MOD 27] := by
    have div : 27∣3^v.degree := by cases chart <;> decide +kernel
    simpa only [zero_mul,zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr div).mul_right C).add_right v.intercept
  have right := ((show B ≡ 10 [MOD 27] from phase).add_right 6).mul_left (2^v.shift)
  have impossible : v.intercept ≡ 2^v.shift*(10+6) [MOD 27] := by
    apply left.symm.trans
    exact eq ▸ right
  cases chart <;> revert impossible <;> decide +kernel

private theorem source_phase {x y n : ℕ} (run : Run (n+1) x y) : x%27=10 := by
  cases run with
  | succ e _ =>
    have hs:=congrArg (fun v : ℕ=>v%27) e.shape.1
    change x ≡ 10 [MOD 27]
    apply Nat.ModEq.trans (b:=355140190+Q*(x/Q)) hs
    have term := ((by decide : Q ≡ 0 [MOD 27]).mul_right (x/Q)).add_left 355140190
    simpa only [zero_mul,add_zero] using term.trans (by simp only [zero_mul,add_zero];decide)

private theorem final_phase {Y a : ℕ} (phase : Y ≡ a [MOD 3^146]) (near : a ≡ 82 [MOD 243]) :
    Y%9=1 ∧ grade Y=2 := by
  have center : Y ≡ 1 [MOD 3^3] :=
    (((phase.of_dvd (pow_dvd_pow 3 (by decide : 5≤146))).trans near).of_dvd
      (by decide : 3^3 ∣ 3^5)).trans (by decide +kernel : 82 ≡ 1 [MOD 3^3])
  exact ⟨center.of_dvd (by decide : 9 ∣ 3^3),
    grade_of_class (s:=3) (by decide) (grade_centers (b:=1) (.inl rfl)) center⟩

private theorem eight {Y : ℕ} (h : Y%16=15) : Y%8=7 := by omega

/-- The parent congruence constructs the actual run and both donor gates. -/
theorem address (n : ℕ) : ∃ b<3^(19*(n+1)+146), b%27=10 ∧
    ∀ B, B ≡ b [MOD 3^(19*(n+1)+146)] →
      ∃ Y U D H, Run (n+1) B Y ∧ Y%9=1 ∧ grade Y=2 ∧ Bridge Y U D H := by
  obtain ⟨a,_,near,donor⟩:=OriginalTwoDonorUniformRealization.address
  obtain ⟨b,small,select⟩:=OriginalSignedWallExitTerminalClass.address_class (n+1) 146 a
  have get (B : ℕ) (h : B ≡ b [MOD 3^(19*(n+1)+146)]) :
      ∃ Y, Run (n+1) B Y ∧ Y ≡ a [MOD 3^146] :=
    (OriginalSignedWallExitTerminalClass.exact_iff (n:=n+1) (s:=146) (b:=a) (z:=B)).mp ((select B).mpr h)
  obtain ⟨y,run,_⟩:=get b (Nat.ModEq.refl _)
  refine ⟨b,small,source_phase run,?_⟩
  intro B h
  obtain ⟨Y,run,phase⟩:=get B h
  obtain ⟨U,D,rd⟩:=donor Y phase
  obtain ⟨H,bridge⟩:=OriginalTwoDonorUniformBridge.of_return rd (eight run.last.2.2)
  have last:=final_phase phase near
  exact ⟨Y,U,D,H,run,last.1,last.2,bridge⟩

private abbrev cap : ℕ := 134911638267629915467776

private theorem rank_cap (x : ℕ) : W303 x ≤ cap*x := by
  have w : weight (tier x)≤weight 5 := by unfold tier;split_ifs <;> decide
  have r : rank x≤(152*weight 5)*x := by
    unfold rank
    split
    · apply Nat.mul_le_mul_right
      exact w.trans (Nat.le_mul_of_pos_left _ (by decide))
    · exact le_of_eq (by ring)
  have m : W303 x≤384*rank x := by
    unfold W303
    split
    · exact le_rfl
    · exact TriplingNineStackedThree.residueRank_cap x
  calc
    W303 x≤384*rank x := m
    _≤384*((152*weight 5)*x) := Nat.mul_le_mul_left _ r
    _=cap*x := by rw [←Nat.mul_assoc];rfl

private theorem rank303 {B : ℕ} (row : B%144=91) : B≤W303 B ∧ W303 B≤384*B := by
  have free : Free B := by
    refine ⟨?_,by omega⟩
    intro c hc
    simp only [TriplingClockTwoNine.marks,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h|h|h|h|h|h|h|h|h|h <;> subst c <;> dsimp <;> omega
  have level : tier B=0 := by unfold tier;split_ifs <;> omega
  have r : rank B=B := by simp [rank,free,level,weight]
  unfold W303
  split
  · rw [r];omega
  · unfold residueRank
    rw [r]
    have m : 1≤residueMultiplier B ∧ residueMultiplier B≤384 := by
      unfold residueMultiplier TriplingNineStackedThree.weight224
      split_ifs <;> decide
    exact ⟨Nat.le_mul_of_pos_left _ m.1,Nat.mul_le_mul_right _ m.2⟩

private theorem rank_child {y : ℕ} (nine : y%9=1) (binary : y%16=15) : W303 y=cap*y := by
  have lost : ¬Free y := by
    intro free
    apply free.1 (72,55) (by decide) (by dsimp;omega)
  have off : ¬TriplingNineStackedThree.Bottom y := by
    unfold TriplingNineStackedThree.Bottom;omega
  have same : W303 y=384*rank y := by
    unfold W303
    split
    · rfl
    · exact TriplingNineStackedThree.residueRank_off_bottom off
  rw [same,rank,ite_eq_right lost]
  simp only [←Nat.mul_assoc]
  rfl

private theorem geometric {r B Y : ℕ} (run : Run r B Y) (positive : 0<Y) :
    Q^r*Y≤A^r*B ∧ A^r*B≤17*Q^r*Y := by
  have bal := run.balance
  have power : A^r≤Q^r := Nat.pow_le_pow_left (by decide) _
  have const := Nat.mul_le_mul_right G power
  have capY : centered Y≤17*88519643*Y := by
    unfold centered G
    omega
  have lower : 88519643*B≤centered B := Nat.le_add_right ..
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<(88519643:ℕ))
    unfold centered at bal
    nlinarith only [bal,const]
  · refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<(88519643:ℕ))
    have result := (Nat.mul_le_mul_left (A^r) lower).trans (bal.symm.le.trans (Nat.mul_le_mul_left (Q^r) capY))
    nlinarith only [result]

private theorem rates : cap*A^512≤tariff*Q^512 ∧ 384*17*Q^512<cap*A^512 := by decide +kernel

private theorem paid {B Y c : ℕ} (run : Run 512 B Y) (yp : 0<Y) (cheap : tariff*c<Y) :
    cap*c<B := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A^512)
  calc
    A^512*(cap*c)=(cap*A^512)*c := by ac_rfl
    _≤(tariff*Q^512)*c := Nat.mul_le_mul_right _ rates.1
    _=Q^512*(tariff*c) := by ac_rfl
    _<Q^512*Y := Nat.mul_lt_mul_of_pos_left cheap (by positivity)
    _≤A^512*B := (geometric run yp).1

private theorem still_expensive {B Y : ℕ} (run : Run 512 B Y) (yp : 0<Y) :
    384*B<cap*Y := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A^512)
  calc
    A^512*(384*B)=384*(A^512*B) := by ac_rfl
    _≤384*(17*Q^512*Y) := Nat.mul_le_mul_left 384 (geometric run yp).2
    _=(384*17*Q^512)*Y := by ac_rfl
    _<(cap*A^512)*Y := Nat.mul_lt_mul_of_pos_right rates.2 yp
    _=A^512*(cap*Y) := by ac_rfl

private theorem prefix_le {s n B Z Y : ℕ} (start : Run s B Z) (whole : Run n B Y)
    (short : s≤n) : Y≤Z := by
  induction start generalizing n Y with
  | zero => exact whole.le
  | succ first tail ih =>
    cases whole with
    | zero => omega
    | succ next rest =>
      cases first.unique next
      exact ih rest (by omega)

/-- Both original donor gates pay at W303. Every admitted intermediate child
of this run costs more than B, and the last child has no further G edge. -/
theorem payment {B Y U D H : ℕ} (row : B%144=91) (run : Run 512 B Y)
    (grade2 : grade Y=2) (bridge : Bridge Y U D H) :
    W303 U<W303 B ∧ W303 H<W303 B ∧
    (∀ j Z, Run (j+1) B Z → Z%9=1 → W303 B<W303 Z) ∧
    (∀ Z, ¬Edge Y Z) ∧
    (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith W303 P B → (P B ↔ P (upper B))) := by
  have yp:=run.last.1
  have pu := (rank_cap U).trans_lt ((paid run yp bridge.lower.lower_price).trans_le (rank303 row).1)
  have ph := (rank_cap H).trans_lt ((paid run yp bridge.price).trans_le (rank303 row).1)
  refine ⟨pu,ph,?_,?_,fun _ hp below=>close (run.coupled (.inr (by omega))) bridge pu ph hp below⟩
  · intro j Z start nine
    have wholeGrade:=run.grade_balance
    have prefixGrade:=start.grade_balance
    have limit : j+1≤512 := by omega
    rw [rank_child nine start.last.2.2]
    exact (rank303 row).2.trans_lt ((still_expensive run yp).trans_le (Nat.mul_le_mul_left _ (prefix_le start run limit)))
  · intro Z next
    have loss := (Run.succ next (.zero Z)).grade_balance
    omega

private theorem one_expensive {B Y : ℕ} (run : Run 1 B Y) (live : S B) : V B<V Y := by
  have edge : Edge B Y := by
    cases run with
    | succ first tail => cases tail;exact first
  have xy (t : ℕ) : 355140190+1162261467*t<1769481*(328092159+1073741824*t) := by omega
  have bounds:=xy (B/Q)
  obtain ⟨hb,hy⟩:=edge.shape
  change B=355140190+1162261467*(B/Q) at hb
  change Y=328092159+1073741824*(B/Q) at hy
  rw [←hb,←hy] at bounds
  have source : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
  simpa only [source,(OriginalSignedWallExitIteration.outside run.last.2.2).2] using bounds

private theorem profile16 {B : ℕ} (phase : B%144=10) : B%16=10 := by omega

private theorem release {b : ℕ} (h : b%27=10) : 1+9*(b/9)=b := by omega

/-- The middle parent of the published three-parent residual example agrees
with the G entrance through ten ternary digits and first differs at digit
eleven. The full first G step cannot be used on this parent. -/
theorem residual_prefix :
    let C:=OriginalSignedWallResidualChain.C
    S C ∧ Residual4 C ∧ C ≡ 355140190 [MOD 3^10] ∧ ¬C ≡ 355140190 [MOD 3^11] ∧ ∀ Z, ¬Edge C Z := by
  dsimp only
  obtain ⟨step,_,_,old,_⟩:=OriginalSignedWallResidualChain.chain
  have miss : ¬OriginalSignedWallResidualChain.C ≡ 355140190 [MOD 3^11] := by decide +kernel
  refine ⟨step.child_sparse,old,by decide +kernel,miss,?_⟩
  intro Z edge
  exact miss ((root_class.mp (OriginalSignedWallExitIteration.edge_exists.mp ⟨Z,edge⟩)).of_dvd
    (pow_dvd_pow 3 (by decide : 11≤19)))

/-- Every ternary index prefix and primary height have cofinally many
genuine row-zero parents that pass the historical full inverse search. -/
theorem historically_accepted (h s k₀ L : ℕ) :
    ∃ k>L, ∃ w, Odd w ∧ 243*k+17=2^h*w ∧ k ≡ k₀ [MOD 3^s] ∧
      S (10+144*k) ∧ ¬Residual4 (10+144*k) := by
  obtain ⟨r,l,u,parent,_,_,both⟩:=TriplingUniformOriginalArms.uniform_joint s k₀
  obtain ⟨k,w,e,big,_,odd,_,row,_,matched,live⟩:=
    SparsePhysicalTernary.parameter_class h (36*s+332) r (L+2^(l.length+u.length))
  obtain ⟨lower,upper⟩:=both k matched
  have full:=accepted (B:=10+144*k) (k:=k) rfl (by omega) lower upper
  exact ⟨k,(Nat.le_add_right L _).trans_lt big,w,odd,row,(matched.of_dvd (pow_dvd_pow 3 (by omega : s≤36*s+332))).trans parent,live,full⟩

/-- At the actual sparse rank a single G step suffices. Its admitted child
is more expensive than the parent, both older signed charts are excluded,
and both donor gates are strictly cheaper. Genuine sparse parents occur
in this class at every exact primary height. -/
theorem sparse : ∃ b<3^165, b%27=10 ∧
    (∀ B, S B → B ≡ b [MOD 3^165] →
      ∃ Y U D H, Run 1 B Y ∧ Y%9=1 ∧ grade Y=2 ∧ Bridge Y U D H ∧
        V B<V Y ∧ V U<V B ∧ V H<V B ∧
        (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P B → (P B ↔ P (upper B)))) ∧
    (∀ h L, ∃ k>L, ∃ w, Odd w ∧ 243*k+17=2^h*w ∧ S (10+144*k) ∧ ¬Residual4 (10+144*k) ∧
      10+144*k ≡ b [MOD 3^165]) := by
  obtain ⟨b,small,bc,select⟩:=address 0
  refine ⟨b,small,bc,?_,?_⟩
  · intro B live hit
    obtain ⟨Y,U,D,H,run,nine,last,bridge⟩:=select B hit
    have profile := TriplingOneFamilySparseRequests.sparse_profile live
    have expensive:=one_expensive run live
    have u := (rank_bounds U).2.trans_lt (bridge.lower.lower_price.trans (run.last.2.1.trans_le (rank_bounds B).1))
    have h := (rank_bounds H).2.trans_lt (bridge.price.trans (run.last.2.1.trans_le (rank_bounds B).1))
    exact ⟨Y,U,D,H,run,nine,last,bridge,expensive,u,h,
      fun _ hp below=>close (run.coupled (.inl (profile16 profile))) bridge u h hp below⟩
  · intro h L
    obtain ⟨k₀,_,pick⟩:=linear_class (p:=3^165) (a:=16) (b:=1) (t:=b/9) (by positivity)
      ((by decide : Nat.Coprime 3 16).pow_left _)
    obtain ⟨k,big,w,odd,row,kphase,live,old⟩:=historically_accepted h 165 k₀ L
    have matchB:=((pick k).mpr kphase).mul_left 9 |>.add_left 1
    have eqb:=release bc
    have eqk : 1+9*(1+16*k)=10+144*k := by omega
    rw [eqb,eqk] at matchB
    exact ⟨k,big,w,odd,row,live,old,matchB⟩

/-- The literal sparse induction on any domain can drop this cylinder. In
particular this applies to the published full-horizon Residual4 domain. -/
theorem restrict_step : ∃ b<3^165, b%27=10 ∧ ∀ R : ℕ→Prop,
    OneFamilyResidual.StepOn R ↔ OneFamilyResidual.StepOn (fun B=>R B ∧ ¬B ≡ b [MOD 3^165]) := by
  obtain ⟨b,small,phase,pay,_⟩:=sparse
  refine ⟨b,small,phase,fun R=>⟨fun all P hp B pos live guard below=>all P hp B pos live guard.1 below,?_⟩⟩
  intro rest P hp B pos live guard below
  by_cases hit : B ≡ b [MOD 3^165]
  · obtain ⟨Y,U,D,H,_,_,_,_,_,_,_,done⟩:=pay B live hit
    exact done P hp below
  · exact rest P hp B pos live ⟨guard,hit⟩ below

/-- One ternary class pays uniformly on row 303, with both original helpers
and the precise end of the unpayable G run retained. -/
theorem row303 : ∃ b<3^9874, b%27=10 ∧
    ∀ B, B%144=91 → B ≡ b [MOD 3^9874] →
      ∃ Y U D H, Run 512 B Y ∧ grade Y=2 ∧ Bridge Y U D H ∧
        W303 U<W303 B ∧ W303 H<W303 B ∧
        (∀ j Z, Run (j+1) B Z → Z%9=1 → W303 B<W303 Z) ∧
        (∀ Z, ¬Edge Y Z) ∧
        (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith W303 P B → (P B ↔ P (upper B))) := by
  obtain ⟨b,small,phase,use⟩:=address 511
  refine ⟨b,small,phase,?_⟩
  intro B row h
  obtain ⟨Y,U,D,H,run,_,last,bridge⟩:=use B h
  exact ⟨Y,U,D,H,run,last,bridge,payment row run last bridge⟩

/-- Every dyadic class of the actual row index intersects the designated
ternary class cofinally, including the dyadic classes in the remaining guard. -/
theorem cofinal_index {s b : ℕ} (admit : b%9=1) (f i₀ L : ℕ) :
    ∃ i>L, i ≡ i₀ [MOD 2^f] ∧ 91+144*i ≡ b [MOD 3^s] := by
  let m:=3^s
  let d:=2^f
  have mp : 0 < m := by dsimp [m];positivity
  have dp : 0<d := by dsimp [d];positivity
  have cp : m.Coprime (16*d) := ((by decide : Nat.Coprime 3 16).pow_left s).mul_right
    ((by decide : Nat.Coprime 3 2).pow s f)
  obtain ⟨a,_,select⟩:=linear_class (p:=m) (a:=16*d) (b:=10+16*i₀) (t:=b/9) mp cp
  let t:=a+(L+1)*m
  let i:=i₀+t*d
  have lift : t ≡ a [MOD m] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have data:=((select t).mpr lift).mul_left 9 |>.add_left 1
  have eqb : 1+9*(b/9)=b := by omega
  have eqi : 1+9*((10+16*i₀)+(16*d)*t)=91+144*i := by dsimp [i];ring
  rw [eqb,eqi] at data
  have large : L < i := by
    have h1:=Nat.le_mul_of_pos_right (L+1) mp
    have h2:=Nat.le_mul_of_pos_right t dp
    dsimp only [i,t] at *;omega
  exact ⟨i,large,Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _),data⟩

/-- This is the literal row-303 guard in ThreeRemainingAtW303. -/
def Remaining (i : ℕ) : Prop :=
  ¬(2^37 ∣ 272+432*i ∨ (2^31 ∣ 272+432*i ∧ ¬2^32 ∣ 272+432*i) ∨
    (2^33 ∣ 272+432*i ∧ ¬2^34 ∣ 272+432*i) ∨ (2^35 ∣ 272+432*i ∧ ¬2^36 ∣ 272+432*i))

theorem remaining_zero : Remaining 0 := by unfold Remaining;decide

/-- The row-303 callback in the current Three equivalence can be restricted
to the complement of this class at exactly the same W303 rank. -/
theorem restrict_row303 : ∃ b<3^9874, b%27=10 ∧ ∀ P : ℕ→Prop, Invariant P →
    ((∀ i, Remaining i → TriplingAgreementBelowWith W303 P (91+144*i) → (P (91+144*i) ↔ P (upper (91+144*i)))) ↔
      (∀ i, Remaining i → ¬91+144*i ≡ b [MOD 3^9874] → TriplingAgreementBelowWith W303 P (91+144*i) →
        (P (91+144*i) ↔ P (upper (91+144*i))))) := by
  obtain ⟨b,small,bc,select⟩:=row303
  refine ⟨b,small,bc,fun P hp=>⟨fun all i low _ below=>all i low below,?_⟩⟩
  intro rem i low below
  by_cases hit : 91+144*i ≡ b [MOD 3^9874]
  · obtain ⟨Y,U,D,H,_,_,_,_,_,_,_,done⟩:=select (91+144*i) (by omega) hit
    exact done P hp below
  · exact rem i low hit below

private theorem same_remaining {i j : ℕ} (h : i ≡ j [MOD 2^37]) : Remaining i ↔ Remaining j := by
  have eq:=(h.mul_left 432).add_left 272
  have low (e : ℕ) (lim : e≤37) : 2^e ∣ 272+432*i ↔ 2^e ∣ 272+432*j := eq.dvd_iff (pow_dvd_pow 2 lim)
  simp only [Remaining,low 37 (by decide),low 31 (by decide),low 32 (by decide),low 33 (by decide),
    low 34 (by decide),low 35 (by decide),low 36 (by decide)]

/-- In each individual dyadic class of a remaining row-303 input there are
cofinally many actual callbacks that close at the published W303 rank. -/
theorem cofinal_remaining (i₀ f L : ℕ) (remaining : Remaining i₀) :
    ∃ i>L, i ≡ i₀ [MOD 2^f] ∧ Remaining i ∧
      (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith W303 P (91+144*i) →
        (P (91+144*i) ↔ P (upper (91+144*i)))) := by
  obtain ⟨b,_,admit,select⟩:=row303
  obtain ⟨i,big,eq,inside⟩:=cofinal_index (s:=9874) (b:=b) (by omega) (max f 37) i₀ L
  have rem:=(same_remaining (eq.of_dvd (pow_dvd_pow 2 (le_max_right ..)))).mpr remaining
  obtain ⟨Y,U,D,H,run,last,bridge,pU,pH,expensive,stop,paid⟩:=select (91+144*i) (by omega) inside
  exact ⟨i,big,eq.of_dvd (pow_dvd_pow 2 (le_max_left ..)),rem,paid⟩

#print axioms residual_prefix
#print axioms historically_accepted
#print axioms restrict_step
#print axioms restrict_row303
#print axioms sparse
#print axioms row303
#print axioms cofinal_remaining

end CollatzConjecture.OriginalTwoDonorRaw303
