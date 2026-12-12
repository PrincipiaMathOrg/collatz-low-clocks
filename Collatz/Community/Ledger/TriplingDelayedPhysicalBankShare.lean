import Collatz.Community.Ledger.TriplingDelayedVisitorStrictShare
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! On the five-step class the full original one-block bank also misses a
positive share. The remaining R4 query on these parents is the upper ancestor test. -/
namespace CollatzConjecture.DelayedPhysicalBankShare
open Finset FullHorizonOccupancy FullHorizonShare TriplingForwardEndpointResidual
open private Address address_unique delay from Collatz.Community.Ledger.TriplingDelayedVisitorStrictShare
open private A Q W lower span from Collatz.Community.Ledger.TriplingDelayedVisitorStrictShare
open private N M J row paid_ray from Collatz.Community.Ledger.TriplingDelayedVisitorShare
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
open private iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private reverse_run_order from Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- An enlarged exceptional set recording the common ternary address once for each clock. -/
def Charged (n : ℕ) := ∃ x d : ℕ, 2*x=3*n+1 ∧ 2184≤d ∧ d≤(x+1).log2 ∧ 3^(d+2) ∣ 2^d*x+1

private theorem word_charges {n x : ℕ} (shape : 2*x=3*n+1) (ph : x ≡ 32 [MOD 3^9])
    (w : wordTest x) : Charged n := by
  obtain ⟨d,clock,law⟩ := w
  exact ⟨x,d,shape,delay ph law,clock,(Nat.pow_dvd_pow 3 (by omega : d+2≤2*d+35)).trans law⟩

private theorem bank_charges {n B x : ℕ} (bp : 10≤B) (base : x=6*B-1)
    (shape : 2*x=3*n+1) (ph : x ≡ 32 [MOD 3^9])
    (paid : TriplingExactWordDecision.Buys B x) : Charged n := by
  obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := paid
  have rect := TriplingExactWordDecision.bounds (by omega : B≤x) up yp dy ter fee
  have nine : 9≤h := by
    by_contra! small
    have p := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show h≤8 by omega)
    have lim := Nat.mul_le_mul_right u p
    have ub : u≤y+1 := dy ▸ Nat.le_mul_of_pos_left _ (by positivity)
    have xb : x≤2^d*x := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at lim
    omega
  have height : d+2≤h := by
    by_contra! small
    have power : 3^h≤2^h*(2^d*2) := calc
      3^h ≤ 4^h := Nat.pow_le_pow_left (by decide) _
      _ = 2^h*2^h := by rw [←mul_pow]; norm_num
      _ ≤ 2^h*(2^d*2) := by
        rw [←pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have lower : 2^h*(2^d*x) < 2^h*(2^d*(2*(y+1))) := calc
      _ < 2^h*(2^d*x+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^h*(y+1) := by rw [←ter,dy]; ring
      _ ≤ 2^h*(2^d*2)*(y+1) := Nat.mul_le_mul_right _ power
      _ = _ := by ring
    have short := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left lower)
    omega
  have legal : 3^h∣2^d*x+1 := ⟨u,ter.symm⟩
  have sm := (Nat.pow_dvd_pow 3 nine).trans legal
  have cg := ((ph.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr sm)
  have dvd : 3^9 ∣ 2^(d+5)+1 := by
    simpa only [pow_add,show (2:ℕ)^5=32 by decide] using Nat.modEq_zero_iff_dvd.mp cg
  have cash := Nat.le_of_dvd (by omega : 0<d+5) (reverse_run_order (by decide : 0<9) dvd).2
  norm_num at cash
  have bx : (B+1).log2≤(x+1).log2 := (Nat.le_log2 (by omega : x+1≠0)).mpr
    ((Nat.log2_self_le (by omega : B+1≠0)).trans (by omega))
  exact ⟨x,d,shape,by omega,by omega,(Nat.pow_dvd_pow 3 height).trans legal⟩

private theorem charged_shell (j : ℕ) [DecidablePred Live] [DecidablePred Charged] :
    ((Ico (2^j) (2^(j+1))).filter (fun n => Live n ∧ Charged n)).card ≤
      6*tot dyadicBarrier (j-3276)+2*(j+3) := by
  classical
  let S := Ico (2^j) (2^(j+1))
  let D := Ico 2184 (j+3)
  let A := fun d : ℕ => S.filter fun n => Live n ∧ Address d n
  have sub : (S.filter (fun n => Live n ∧ Charged n)) ⊆ D.biUnion A := by
    intro n hn
    obtain ⟨hs,hl,hbad⟩ := mem_filter.mp hn
    obtain ⟨x,d,shape,late,cap,legal⟩ := (hbad : Charged n)
    have up := (mem_Ico.mp hs).2
    have bound : x+1<2^(j+3) := by rw [show j+3=(j+1)+2 by omega,pow_add]; omega
    have hd := (Nat.log2_lt (by omega : x+1≠0)).mpr bound
    exact mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨late,by omega⟩,mem_filter.mpr ⟨hs,hl,x,shape,legal⟩⟩
  have term (d : ℕ) (hd : d∈D) : (A d).card ≤ tot dyadicBarrier (j-1092-d) := by
    by_cases emp : A d=∅
    · simp [emp]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
    have one : A d ⊆ S.filter (fun n => Live n ∧ n ≡ x [MOD 3^(d+1)]) := by
      intro n hn
      obtain ⟨hs,hl,addr⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hs,hl,address_unique addr (mem_filter.mp hx).2.2⟩
    have ub := live_odd_modulus_ballot j (3^(d+1)) x
      ((by decide : Nat.Coprime 2 3).pow_right _) (by positivity)
    have bits := (Nat.le_log2 (by positivity : (3:ℕ)^(d+1)≠0)).mpr
      (SymmetricShare.three_pow_bits d (mem_Ico.mp hd).1)
    exact (card_le_card one).trans (ub.trans (totV_mono_le (by omega)))
  have sum := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum term))
  dsimp only [D] at sum
  rw [Finset.sum_Ico_eq_sum_range] at sum
  have shift := totV_shift_sum (j-1092) 2184 (j+3-2184)
  rw [show j-1092-2184=j-3276 by omega] at shift
  exact sum.trans (shift.trans (by omega))

private theorem tax (m : ℕ) [DecidablePred Live] [DecidablePred Charged] :
    ((W m).filter Charged).card ≤ 12*tot dyadicBarrier (m+226-3276)+4*(m+229) := by
  let shell := fun i : ℕ => (Ico (2^i) (2^(i+1))).filter (fun n => Live n ∧ Charged n)
  have sub : (W m).filter Charged ⊆ shell (m+225) ∪ shell (m+226) := by
    intro n hn
    obtain ⟨hw,hb⟩ := mem_filter.mp hn
    have live := (mem_filter.mp hw).2.2
    obtain ⟨lo,up⟩ := span hw
    by_cases first : n<2^(m+226)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,first⟩,live,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,up⟩,live,hb⟩)
  have sum := (card_le_card sub).trans (card_union_le _ _)
  have l : (shell (m+225)).card ≤ 6*tot dyadicBarrier (m+225-3276)+2*(m+225+3) := charged_shell _
  have u : (shell (m+226)).card ≤ 6*tot dyadicBarrier (m+226-3276)+2*(m+226+3) := charged_shell _
  have mono : tot dyadicBarrier (m+225-3276)≤tot dyadicBarrier (m+226-3276) := totV_mono_le (by omega)
  omega

private theorem clean (m : ℕ) (hm : 3050≤ m) [DecidablePred Live] [DecidablePred Charged] :
    tot dyadicBarrier m ≤ 8*((W m).filter (fun n => ¬Charged n)).card := by
  have hC := lower m
  have hP := tax m
  have split : (W m).card ≤ ((W m).filter Charged).card+((W m).filter (fun n => ¬Charged n)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro n hn
    by_cases h : Charged n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  rw [show m+226-3276=m-3050 by omega] at hP
  have grow := totV_pow (m-3050) 9
  norm_num at grow
  have head : tot dyadicBarrier (m-3050+27) ≤ tot dyadicBarrier m := totV_mono_le (by omega)
  have linear := linear_le_two_pow (m/3) (by omega)
  have small := two_pow_le_totV (m/3)
  have last : tot dyadicBarrier (3*(m/3)) ≤ tot dyadicBarrier m := totV_mono_le (by omega)
  omega

noncomputable def recovered (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun k => 10+144*k≤X ∧ TriplingMersenneSupport.S (10+144*k) ∧
    TwentyOneVisitor.Remaining k ∧ DelayedTwentyOneVisitor.Paid k ∧ TriplingExactWordDecision.improved k=false

private theorem count (m X : ℕ) (hm : 3050≤ m) (bound : 2^(m+227)≤X) :
    tot dyadicBarrier m ≤ 8*(recovered X).card := by
  classical
  apply (clean m hm).trans
  apply Nat.mul_le_mul_left
  have witness {n : ℕ} (h : n∈W m) : ∃ v, n=A+Q*v := by
    have res := (mem_filter.mp h).2.1
    change n%Q=A%Q at res
    rw [show A%Q=A by decide +kernel] at res
    refine ⟨n/Q,(Nat.mod_add_div n Q).symm.trans ?_⟩
    rw [res]
  apply card_le_card_of_injOn (fun n => (n-39)/576)
  · intro n hn
    obtain ⟨hw,hbad⟩ := mem_filter.mp hn
    obtain ⟨v,shape⟩ := witness hw
    let y := 472+729*v
    let k := 2*(J+2^180*y)
    let B := 10+144*k
    have rel : n=N+M*y := by rw [shape]; dsimp only [y]; norm_num [A,N,M,Q]; ring
    have en : n=39+576*k := by rw [rel]; dsimp only [k]; norm_num [N,M,J]; ring
    have ix : (n-39)/576=k := by omega
    change (n-39)/576∈recovered X
    rw [ix]
    have ls := row rel (mem_filter.mp hw).2.2
    have ex := excludes_two (J+2^180*y)
    have source : 2*(6*B-1)=3*n+1 := by dsimp only [B]; omega
    have phase : (6*B-1) ≡ 32 [MOD 3^9] := by
      change (6*B-1)%19683=32
      dsimp only [B,k,J,y]
      norm_num
      omega
    have old : ¬good k := by
      intro g
      change (_ ∨ _) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)) at g
      obtain f|b := g.2
      · exact ls.2 f
      · exact hbad (word_charges source phase b)
    have improved : TriplingExactWordDecision.improved k=false := by
      cases eq : TriplingExactWordDecision.improved k with
      | false => rfl
      | true =>
        change (_ && (ResistantTwoBlockNative.forwardCheck B (9*B-1) ||
          TriplingExactWordDecision.bank B (6*B-1)))=true at eq
        obtain f|bk := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp eq).2
        · exact False.elim (ls.2 ((ResistantTwoBlockNative.forwardCheck_true ..).mp f))
        · have pay := (@TriplingExactWordDecision.bank_iff B (6*B-1) (by dsimp only [B]; omega)).mp bk
          exact False.elim (hbad (bank_charges (B:=B) (by dsimp only [B]; omega) rfl source phase pay))
    have nb := (span hw).2.le.trans bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ls.1,⟨⟨old,ex.2⟩,ex.1⟩,paid_ray y,improved⟩
  · intro a ha b hb eq
    obtain ⟨v,hv⟩ := witness (mem_filter.mp ha).1
    obtain ⟨w,hw⟩ := witness (mem_filter.mp hb).1
    change (a-39)/576=(b-39)/576 at eq
    norm_num [A,Q] at hv hw
    omega

/-- At every large cutoff a positive fraction of the entire original sparse set is
recovered beyond the sufficient word test and the exact original one-block bank. -/
theorem physical_positive_share (X : ℕ) (hX : 2^3277≤X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*48*2^232*(recovered X).card := by
  classical
  have nx : X≠0 := (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^3277) hX).ne'
  have logx : 3277≤X.log2 := (Nat.le_log2 nx).mpr hX
  let m := X.log2-227
  have em : m+227=X.log2 := by dsimp only [m]; omega
  have hm : 3050≤ m := by dsimp only [m]; omega
  have hx : 2^(m+227)≤X := em ▸ Nat.log2_self_le nx
  have w := count m X hm hx
  have s := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046≤2^3277).trans hX)
  have mult := tot_add_le dyadicBarrier m 232
  rw [show m+232=X.log2+5 by omega] at mult
  calc
    _ ≤ 18822*(6*(2^232*(8*(recovered X).card))) :=
      s.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mult.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring


theorem lower_forward {k : ℕ} (p : DelayedTwentyOneVisitor.Paid k) :
    ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k)=true := by
  obtain ⟨j,r,w,t,z,_,_,_,_,lb⟩ := p
  clear * - lb
  have size : 2^61≤10+144*k := calc
    (2:ℕ)^61 ≤ 3833582616141285418 := by decide
    _ ≤ 3833582616141285418+2^62*z := Nat.le_add_right _ _
    _ = _ := lb.symm
  have bp : 0<10+144*k := Nat.add_pos_left (by decide) _
  have logB : 61≤(10+144*k).log2 := (Nat.le_log2 bp.ne').mpr size
  have low : 196609*shortcutStep^[62] (10+144*k)≤10+144*k := by
    rw [lb]; exact (DelayedTwentyOneVisitor.lower_sixty_two z).le
  exact (@ResistantTwoBlockNative.forwardCheck_true (10+144*k) (10+144*k)).mpr
    ⟨62,Nat.succ_le_succ logB,iter_pos 62 (10+144*k) bp,low⟩

/-- Once the exact bank and forward tests miss a delayed paid input, all three
subsequent recognizers agree with the single unrestricted upper-ancestor query. -/
theorem remaining_recognizers {k : ℕ} (p : DelayedTwentyOneVisitor.Paid k)
    (bankMiss : TriplingExactWordDecision.improved k=false) :
    let B := 10+144*k
    let upper := TriplingShortAncestorResidual.shortAncestor B (9*B-1)
    TriplingShortAncestorResidual.extended k=upper ∧
      TriplingSymmetricResidual.test k=upper ∧ TriplingFullHorizonResidual.test4 k=upper := by
  intro B upper
  have lo := lower_forward p
  have ext : TriplingShortAncestorResidual.extended k=upper := by
    change (TriplingExactWordDecision.improved k || (ResistantTwoBlockNative.forwardCheck B B && upper))=upper
    rw [bankMiss,lo]
    rfl
  have symEq : TriplingSymmetricResidual.test k =
      (TriplingShortAncestorResidual.extended k || TriplingSymmetricResidual.pairSearch k) := rfl
  have fullEq : TriplingFullHorizonResidual.test4 k =
      (TriplingSymmetricResidual.test k || TriplingFullHorizonResidual.fullPair k) := rfl
  have subs {t : ℕ} (ht : t≤B.log2+1)
      (h : TriplingShortAncestorResidual.search B t (9*B-1)=true) : upper=true := by
    obtain ⟨y,j,yp,price,clock,visit⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    exact (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr ⟨y,j,yp,price,clock.trans ht,visit⟩
  cases u : upper with
  | true =>
    rw [u] at ext
    exact ⟨ext,by simp only [symEq,ext,Bool.true_or],by
      simp only [fullEq,symEq,ext,Bool.true_or]⟩
  | false =>
    rw [u] at ext
    have pair : TriplingSymmetricResidual.pairSearch k=false := by
      cases h : TriplingSymmetricResidual.pairSearch k with
      | false => rfl
      | true =>
        have hit := (Bool.and_eq_true_iff.mp h).2
        have v := subs (Nat.min_le_left _ _) hit
        simp [u] at v
    have full : TriplingFullHorizonResidual.fullPair k=false := by
      cases h : TriplingFullHorizonResidual.fullPair k with
      | false => rfl
      | true =>
        have hit := (Bool.and_eq_true_iff.mp h).2
        have v := subs le_rfl hit
        simp [u] at v
    exact ⟨ext,by simp only [symEq,ext,pair,Bool.false_or],by
      simp only [fullEq,symEq,ext,pair,full,Bool.false_or]⟩

#print axioms physical_positive_share
#print axioms remaining_recognizers
end CollatzConjecture.DelayedPhysicalBankShare
