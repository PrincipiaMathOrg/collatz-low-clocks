import Collatz.Community.Ledger.Row314OffRaySelectiveBridge
import Collatz.Community.Ledger.Row314SuccessorTieBreak

namespace CollatzConjecture.Row314IteratedTranspose
open Row314OffRayTwoGate (step odds iterate_shift buyer upper leftHelper rightHelper)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live rank)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

theorem base :
    (step^[14]) 4914=73 ∧ odds 14 4914=5 ∧
    (step^[14]) (9*4914-1)=656 ∧ odds 14 (9*4914-1)=5 := by decide +kernel

theorem matched (k : ℕ) :
    (step^[14]) (4914+16384*k)=73+243*k ∧
      (step^[14]) (9*(4914+16384*k)-1)=9*(73+243*k)-1 := by
  constructor
  · have shifted := iterate_shift 14 4914 k
    rw [base.1,base.2.1] at shifted
    exact shifted
  · have input : 9*(4914+16384*k)-1=44225+16384*(9*k) := by omega
    have expanded : 9*(73+243*k)-1=656+243*(9*k) := by omega
    rw [input,expanded]
    have shifted := iterate_shift 14 44225 (9*k)
    rw [show 44225=9*4914-1 by decide,base.2.2.1,base.2.2.2] at shifted
    exact shifted

theorem one {buyer q : ℕ} (size : 82 ≤ buyer) (phase : buyer%9=1)
    (qPhase : 9 ∣ q) (eq : 16141*buyer=1930+243*q) :
    let c := buyer+q
    64*buyer ≤ c ∧ c%9=1 ∧ c%16384=4914 ∧
      (step^[14]) c=buyer ∧ (step^[14]) (9*c-1)=9*buyer-1 := by
  dsimp only
  let c := buyer+q
  have growth : 64*buyer ≤ c := by dsimp [c]; omega
  have rewrite : 16384*buyer=243*c+1930 := by dsimp [c]; omega
  have difference : 16384 ∣ 243*(c-4914) := by
    refine ⟨buyer-73,?_⟩
    omega
  have co : Nat.Coprime 16384 243 := by decide
  obtain ⟨k,kEq⟩ := co.dvd_of_dvd_mul_left difference
  have cFloor : 4914 ≤ c := (by decide : 4914 ≤ 64*82).trans
    ((Nat.mul_le_mul_left 64 size).trans growth)
  have cShape : c=4914+16384*k := by
    calc
      c=(c-4914)+4914 := (Nat.sub_add_cancel cFloor).symm
      _=4914+16384*k := by rw [kEq, Nat.add_comm]
  have bShape : buyer=73+243*k := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16384)
    calc
      16384*buyer=243*c+1930 := rewrite
      _=16384*(73+243*k) := by rw [cShape]; ring
  have phaseC : c%9=1 := by
    have qZero : q%9=0 := Nat.mod_eq_zero_of_dvd qPhase
    simp [c,Nat.add_mod,phase,qZero]
  have rem : c%16384=4914 := by rw [cShape,Nat.add_mul_mod_self_left]
  have orbit := matched k
  rw [← cShape, ← bShape] at orbit
  exact ⟨growth,phaseC,rem,orbit⟩

theorem iterated (m : ℕ) {buyer u : ℕ} (size : 82 ≤ buyer) (phase : buyer%9=1)
    (lift : 16141*buyer=1930+9*243^m*u) :
    ∃ c, 64^m*buyer ≤ c ∧ c%9=1 ∧ (m ≠ 0 → c%16384=4914) ∧
      (step^[14*m]) c=buyer ∧ (step^[14*m]) (9*c-1)=9*buyer-1 := by
  induction m generalizing buyer u with
  | zero =>
    refine ⟨buyer,by simp,phase,by simp,?_⟩
    simp
  | succ m ih =>
    let q := 9*243^m*u
    let next := buyer+q
    have multiple : 9 ∣ q := ⟨243^m*u,by dsimp [q]; ring⟩
    have prevEq : 16141*buyer=1930+243*q := by
      rw [lift]
      dsimp [q]
      rw [pow_succ]
      ring
    obtain ⟨grows,nextPhase,nextResidue,low,high⟩ := one size phase multiple prevEq
    have nextEq : 16141*next=1930+9*243^m*(16384*u) := by
      calc
        16141*next=16141*buyer+16141*q := by dsimp [next]; ring
        _=1930+16384*q := by rw [prevEq]; ring
        _=1930+9*243^m*(16384*u) := by dsimp [q]; ring
    have nextSize : 82 ≤ next := by change 64*buyer ≤ next at grows; omega
    obtain ⟨c,margin,unit,residue,yL,yU⟩ := ih nextSize nextPhase nextEq
    refine ⟨c,?_,unit,?_,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ grows).trans margin
    · intro _
      by_cases zero : m = 0
      · subst m
        have back : c=next := by simpa only [Nat.mul_zero, Function.iterate_zero, id_eq] using yL
        exact back.symm ▸ nextResidue
      · exact residue zero
    · have clock : 14*(m+1)=14+14*m := by omega
      rw [clock,Function.iterate_add_apply,yL]
      exact low
    · have clock : 14*(m+1)=14+14*m := by omega
      rw [clock,Function.iterate_add_apply,yU]
      exact high

theorem external_guard {c : ℕ} (size : 82 ≤ c) (unit : c%9=1)
    (tail : c%16384=4914) :
    c%576=370 ∧ ∃ h, c=82+288*h ∧ h%128=31 ∧
      Row314SeedContraction.Live314 h := by
  have phase : c%576=370 := by omega
  let h := (c-82)/288
  have address : c=82+288*h := by dsimp [h]; omega
  have index : h%128=31 := by omega
  refine ⟨phase,h,address,index,?_⟩
  unfold Row314SeedContraction.Live314
  change ¬(2^6 ∣ 46+162*h ∨ 2^7 ∣ 56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)
  rw [← address]
  rintro (first|second|⟨g,w,eq,_⟩)
  · obtain ⟨z,hz⟩ := first
    omega
  · obtain ⟨z,hz⟩ := second
    omega
  · have div : (256:ℕ) ∣ 4^(g+11)*w := by
      rw [pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : (256:ℕ) ∣ 4^11) _) _
    obtain ⟨s,hs⟩ := div
    rw [hs] at eq
    omega

theorem buyer_address (t : ℕ) : parent (2^24*t) = buyer t := by
  unfold parent buyer
  omega

private theorem step_eq : step = shortcutStep := by
  funext n
  exact TriplingProfile214.stepN_eq n

private theorem transfer {b c k : ℕ} (low : (step^[k]) c=b)
    (high : (step^[k]) (9*c-1)=9*b-1) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P c ↔ Q P b := by
  have label (j n : ℕ) : P n ↔ P ((step^[j]) n) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (by simpa only [step_eq] using inv ((step^[j]) n))
  exact iff_congr (low ▸ label k c) (high ▸ label k (9*c-1))

private theorem previous_ceiling {h : ℕ} (source : Source h) :
    previous (parent h) ≤ 2^360*parent h := by
  refine (Row314PrepaidRank.le_old old (parent h)).trans ?_
  by_cases mark : Thin43Transport.Mark (parent h)
  · rw [Thin43Transport.marked mark]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < (2:ℕ)))
  · rw [(Thin43Transport.source_price source mark).2.2, ← Nat.mul_assoc]
    have bound : Row314CostedPointed.K ≤ (2:ℕ)^330 := by decide +kernel
    rw [show (2:ℕ)^360 = 2^330*2^30 by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)

/-- The sixty simultaneous transposes would create an external purchase
    at exactly the prior budget of the original source. -/
theorem no_previous_support {t : ℕ} (source : Source (2^24*t))
    (divisor : (3:ℕ)^302 ∣ 16141*buyer t-1930) :
    ¬Supports previous (buyer t) (previous (buyer t)) := by
  intro supported
  have size : 82 ≤ buyer t := Nat.le_add_right _ _
  have unit : buyer t%9=1 := by
    rw [show buyer t=82+9*(64*2^23*t) by unfold buyer; ring,
      Nat.add_mul_mod_self_left]
  have enough : 1930 ≤ 16141*buyer t :=
    (by decide : 1930 ≤ 16141*82).trans (Nat.mul_le_mul_left _ size)
  obtain ⟨u,eq⟩ := divisor
  have lift : 16141*buyer t = 1930+9*243^60*u := by
    calc
      16141*buyer t = (16141*buyer t-1930)+1930 := (Nat.sub_add_cancel enough).symm
      _ = 1930+9*243^60*u := by
        have power : (3:ℕ)^302=9*243^60 := by
          change (3:ℕ)^302=3^2*(3^5)^60
          rw [← pow_mul, ← pow_add]
        rw [eq,power,Nat.add_comm]
  obtain ⟨c,growth,cu,tail,lo,hi⟩ := iterated 60 size unit lift
  have mul : (64:ℕ)^60 = 2^360 := by
    change ((2:ℕ)^6)^60=2^360
    rw [← pow_mul]
  rw [mul] at growth
  have cSize : 82 ≤ c := size.trans
    ((Nat.le_mul_of_pos_left (buyer t) (Nat.pow_pos (by decide : 0 < (2:ℕ)))).trans growth)
  obtain ⟨phase,j,address,_index,_guard⟩ := external_guard cSize cu (tail (by decide))
  have row : c%288=82 := by rw [address,Nat.add_mul_mod_self_left]
  have oldFloor : c ≤ old c := Row314LargeReentry.physical _ row
  have floor : c ≤ previous c := Row314PrepaidRank.physical oldFloor
  have ceiling : previous (buyer t) ≤ 2^360*buyer t := by
    rw [← buyer_address t]
    exact previous_ceiling source
  have denied : ¬previous c < previous (buyer t) :=
    Nat.not_lt_of_ge (ceiling.trans (growth.trans floor))
  have external : Row314ExternalBudget.External c :=
    fun same => (by decide : (370:ℕ) ≠ 82) (phase.symm.trans same)
  have protect : ¬Row314ExternalBudget.External (buyer t) := by
    have bPhase : buyer t%576=82 := by
      unfold buyer
      rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact fun off => off bPhase
  have transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
      Q P c ↔ Q P (buyer t) := transfer lo hi inv
  have supportC : Supports previous c (previous (buyer t)) :=
    fun P inv below => (transport inv).mpr (supported P inv below)
  have cheaper : Row314ExternalBudget.rank c < Row314ExternalBudget.rank (buyer t) :=
    (Row314CertifiedBudgetRank.purchase_iff (W:=previous)
      (M:=Row314ExternalBudget.External) protect external denied).mpr supportC
  apply source.external
  rw [buyer_address]
  exact ⟨c,(by decide : 0 < 82).trans_le cSize,cu,external,denied,cheaper,
    fun _ inv => (transport inv).mp⟩

/-- The actual two-gate bridge needs a strict old-rank inversion on the
    refined source. Both the original Source and the ternary refinement
    remain explicit hypotheses. -/
theorem strict_bridge_inversion {t : ℕ} (source : Source (2^24*t))
    (divisor : (3:ℕ)^302 ∣ 16141*buyer t-1930) :
    rank (buyer t) < rank (leftHelper t) ∨ rank (buyer t) < rank (rightHelper t) := by
  classical
  have live : Live (buyer t) := ⟨2^24*t,buyer_address t,source⟩
  have noPrevious := no_previous_support source divisor
  have noCurrent : ¬Supports rank (buyer t) (rank (buyer t)) :=
    fun supported => noPrevious ((Row314BudgetRankFusion.budget_iff
      (W:=previous) (M:=fun b => ¬Live b) (not_not_intro live)).mp supported)
  have retained : previous (buyer t)=old (buyer t) := by
    by_contra changed
    apply noCurrent
    intro P inv below
    by_contra failure
    exact changed (Row314OriginalWallet.failed_retains inv below failure)
  have noTie {c : ℕ} (different : c ≠ buyer t) : rank c ≠ rank (buyer t) :=
    fun tied => different (Row314SuccessorTieBreak.same_rank_at_retained_live live retained tied)
  have size : 82 ≤ buyer t := by unfold buyer; omega
  have leftNe : leftHelper t ≠ buyer t := by unfold leftHelper; omega
  have rightNe : rightHelper t ≠ buyer t := by unfold rightHelper upper; omega
  rcases lt_or_ge (rank (buyer t)) (rank (leftHelper t)) with left | left
  · exact .inl left
  rcases lt_or_ge (rank (buyer t)) (rank (rightHelper t)) with right | right
  · exact .inr right
  exfalso
  have path := Row314OffRayTwoGate.comparison_path_at_original_budget live
    (lt_of_le_of_ne left (noTie leftNe)) (lt_of_le_of_ne right (noTie rightNe))
  exact noPrevious ((Row314FundedBasin.supports_iff_path previous (buyer t)
    (previous (buyer t))).mpr path)

#print axioms iterated
#print axioms external_guard
#print axioms buyer_address
#print axioms no_previous_support
#print axioms strict_bridge_inversion
end CollatzConjecture.Row314IteratedTranspose
