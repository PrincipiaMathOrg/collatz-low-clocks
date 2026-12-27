import Collatz.Community.Ledger.TowerReturnPhysical
import Collatz.Community.Ledger.RankedTowerClockMeetings
import Collatz.Community.Ledger.TowerClockAntiphase
import Collatz.Community.Ledger.SharpRow18717Residual4Deletion

/-! # Finite return words in the complementary crest at both original ranks

The two ordinary return blocks preserve an exact difference of two. Every
finite word has its own physical cofactor progression at every grade and a
first meeting of both tower pairs. Here we state precisely which original
wallet queries it discharges and which original windows remain open. -/
namespace CollatzConjecture.TowerReturnWords
open Function PhysicalBinaryRank AdjacentTowerPayments RankedTowerClockMeetings
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)

theorem labels {s v : ℕ} {w : List Bool} (h : Named w (3^(s+2)*v)) (P : ℕ→Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Tower P s v ∧ SameCofactorTowerGap.Gap P (s+2) 2 v := by
  obtain ⟨z,a,b⟩ := gap_two h
  exact labels_of_both ⟨⟨a.left,a.right,a.distinct⟩,⟨b.left,b.right,b.distinct⟩⟩ P inv

theorem sum_optimal {c : ℕ} {w : List Bool} (h : Named w c) (large : 3^(2*(10+clocks w))  ≤  c) :
    CanonicalTowerMeetings.SumOptimal c 3 (10+clocks w) ∧
      CanonicalTowerMeetings.SumOptimal c 9 (10+clocks w) := by
  obtain ⟨z,a,b⟩ := gap_two h
  exact ⟨fun _ _ hlim => OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (a.left.trans a.right.symm) a.distinct hlim,
    fun _ _ hlim => OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (b.left.trans b.right.symm) b.distinct hlim⟩

def ReturnPrice (u : ℕ) : Prop := ∃ s v w, Odd v ∧ u=2^s*v ∧ Named w (3^(s+2)*v)

theorem off_chart_of_crest {s v : ℕ} (ov : Odd v) (phase : (3^(s+2)*v)%8=1) :
    ¬ ChartPrice (2^s*v) := by
  rintro ⟨t,y,n,form,dyadic⟩
  obtain ⟨_,cert⟩ := TowerClockChart.of_residue dyadic
  obtain ⟨rfl,rfl⟩ := odd_coordinates ov cert.odd form
  have other := cert.crest
  omega

theorem old_chart_disjoint {u : ℕ} (h : ReturnPrice u) : ¬ ChartPrice u := by
  obtain ⟨s,v,w,ov,rfl,paid⟩ := h
  have phase := (named_facts paid).1
  exact off_chart_of_crest ov (by omega)

structure Active (B s v : ℕ) : Prop where
  odd : Odd v
  unit : v%3 ≠ 0
  phase : (3^s*v)%4=1
  offwall : ¬2^(4*s+13) ∣ 3^(s+4)*v-1
  sparseFee : 2*(2^s*v) ≤ B
  threeFee : threeDen B*(2^s*v) ≤ threeCap B
  noSparse : ¬((196609*(8*(2^s*v)-1) ≤ B ∨ EarlierSparse B (2^s*v)) ∨ ChartPrice (2^s*v))
  noThree : ¬(threeCovered B (2^s*v) ∨ ChartPrice (2^s*v))
  noBank : ∀ pay, ¬Funded pay s v
  upperSparse : UpperUnpaid (fun n => 196609*n ≤ B) s v
  upperThree : UpperUnpaid (fun n => 1024*n<B) s v

theorem active_of_crest {B s v t : ℕ} (crest : 3^(s+2)*v=841+1024*t)
    (deep : 2 ≤ s) (unit : v%3=1) (above : B<8*(2^s*v)) (below : 4*(2^s*v) ≤ B) :
    Active B s v := by
  have pp : Odd (3^(s+2)*v) := ⟨420+512*t,by omega⟩
  have ov : Odd v := (Nat.odd_mul.mp pp).2
  have off:=off_chart_of_crest ov (by omega : (3^(s+2)*v)%8=1)
  let A:=3^s*v
  let U:=2^s*v
  have factor : 9*A=841+1024*t := by simpa only [pow_add] using
    (show 9*(3^s*v)=841+1024*t by rw [←crest,pow_add];ring)
  have P4 : 3^(s+4)*v=81*A := by dsimp [A];rw [pow_add];ring
  have rate : U  ≤  A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) s)
  have early : ¬EarlierSparse B U := fun earlier => TowerClockUnpaid.no_sparse_double (by omega : 1 ≤ s) earlier.1
  let r:=473+576*t
  have mass : 3^(s+4)*v=1+2^4*r := by rw [P4];dsimp [r];omega
  have strong : 2*U ≤ A := by
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le deep
    have small:=Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) j)
    dsimp [U,A];rw [hj,pow_add,pow_add];norm_num
    simp only [Nat.mul_assoc];omega
  have big : B<r := by change B<8*U at above;dsimp [r];omega
  have upper (pay : ℕ→Prop) (unpaid : ¬pay r) : UpperUnpaid pay s v := by
    intro _
    refine ⟨4,r,by decide,⟨236+288*t,by dsimp [r];omega⟩,mass,?_,unpaid,?_,by omega⟩
    · change 9*U ≤ 8*(r+1);dsimp [r];omega
    · have comp:=Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) s
      have hp:=Nat.two_pow_pos s
      norm_num;omega
  have wall : ¬ 2^(4*s+13) ∣ 3^(s+4)*v-1 := by
    intro hit
    have dd:=dvd_trans (pow_dvd_pow 2 (show 5  ≤  4*s+13 by omega)) hit
    rw [mass] at dd;change 32 ∣ 1+16*r-1 at dd
    dsimp [r] at dd;omega
  have notFunded (pay : ℕ→Prop) : ¬Funded pay s v := by
    rintro ⟨q,y,rec,_,_⟩
    have eq:=rec.2.2
    rw [mass] at eq
    have dv : 32 ∣ 16*r := ⟨4^q*y,by omega⟩
    dsimp [r] at dv;omega
  have three : threeDen B*U ≤ threeCap B := by
    by_cases a : B%144=91
    · simp [threeDen,threeCap,a];change 4*U ≤ B at below;omega
    · by_cases b : B%288=244 <;> simp [threeDen,threeCap,a,b] <;> change 4*U ≤ B at below <;> omega
  have posU : 0<U := by dsimp [U];exact Nat.mul_pos (Nat.two_pow_pos s) (by obtain ⟨q,hq⟩:=ov;omega)
  change B<8*U at above
  change 4*U ≤ B at below
  refine ⟨ov,by omega,?_,wall,by change 2*U ≤ B;omega,three,?_,?_,notFunded,
      upper _ (by omega),upper _ (by omega)⟩
  · change A%4=1;omega
  · change ¬((196609*(8*U-1) ≤ B ∨ EarlierSparse B U) ∨ ChartPrice U)
    exact fun h => h.elim (fun k => k.elim (by omega) early) off
  · change ¬(1024*(8*U-1)<B ∨ ChartPrice U)
    exact fun h => h.elim (by omega) off

theorem funded_at_both {B s v : ℕ} {w : List Bool} (h : Named w (3^(s+2)*v))
    (deep : 2 ≤ s) (unit : v%3=1) (above : B<8*(2^s*v)) (below : 4*(2^s*v) ≤ B) :
    Active B s v ∧ (∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Tower P s v ∧ SameCofactorTowerGap.Gap P (s+2) 2 v) := by
  obtain ⟨t,z,crest,ok⟩ := h
  exact ⟨active_of_crest crest deep unit above below,labels ⟨t,z,crest,ok⟩⟩

/-- The realized ordinary meetings can lie entirely above the original
parent. All three arms stay above B, including the step that pays. -/
theorem paths_above {B s v J : ℕ} (grade : 2*J ≤ s) (band : B<8*(2^s*v))
    (i : ℕ) (hi : i ≤ J) : let c:=3^(s+2)*v
    B<shortcutStep^[i] (c-1) ∧ B<shortcutStep^[i] (3*c-1) ∧ B<shortcutStep^[i] (9*c-1) := by
  let c:=3^(s+2)*v
  have fl : 2^J*B<c-1 := floor_room grade band
  have low := (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hi)).trans_lt fl
  have bound (x : ℕ) (lt : 2^i*B<x) : B<shortcutStep^[i] x :=
    Nat.lt_of_mul_lt_mul_left (lt.trans_le (TriplingProfile214ThickOriginalS.worst_halvings x i))
  exact ⟨bound _ low,bound _ (by omega),bound _ (by omega)⟩

theorem physical (B s N : ℕ) (w : List Bool) (deep : 2 ≤ s)
    (room : 8*(2^s*(3*2^(10+clocks w)))*(N+1)  ≤  B) :
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<N, Named w (3^(s+2)*f i) ∧ Active B s (f i) := by
  obtain ⟨f,mono,all⟩ := placements B s N w room
  refine ⟨f,mono,fun i hi => ?_⟩
  obtain ⟨h,u,lo,hi⟩ := all i hi
  exact ⟨h,(funded_at_both h deep u lo hi).1⟩

theorem return_edge {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (h : ReturnPrice u) : PhysicalBinaryWindow.Edge P u := by
  obtain ⟨s,v,w,ov,eq,paid⟩ := h
  have vp : 0<v := by obtain ⟨k,hk⟩:=ov;omega
  exact (edge_iff_tower inv vp eq).mpr (labels paid P inv).1

theorem remove_returns {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (d cap : ℕ) (covered pay : ℕ→Prop) :
    OddWindow P d cap covered pay ↔ OddWindow P d cap (fun u => covered u ∨ ReturnPrice u) pay := by
  constructor
  · intro bank s v odd unit phase wall fee off earlier fresh upper
    exact bank s v odd unit phase wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro bank s v odd unit phase wall fee off earlier fresh upper
    by_cases h : ReturnPrice (2^s*v)
    · have vp : 0<v := by obtain ⟨k,hk⟩:=odd;omega
      exact (edge_iff_tower inv vp rfl).mp (return_edge inv h)
    · exact bank s v odd unit phase wall fee (fun x => x.elim off h) earlier fresh upper

def SparseRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B (fun u => ((196609*(8*u-1) ≤ B ∨ EarlierSparse B u) ∨ ChartPrice u) ∨ ReturnPrice u)
      (fun n => 196609*n ≤ B)

def ThreeRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B) (fun u => (threeCovered B u ∨ ChartPrice u) ∨ ReturnPrice u)
      (fun n => 1024*n<B)

/-- Each of the two original ranks independently retains the exact strength
of Collatz after removing the full language of paid return words. -/
theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ TowerReturnWords.SparseRemaining) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ TowerReturnWords.ThreeRemaining) := by
  constructor
  · rw [RankedTowerClockMeetings.original_ranks.1]
    constructor
    · intro bank P hp B pos sparse res below
      exact (remove_returns hp _ _ _ _).mp (bank P hp B pos sparse res below)
    · intro bank P hp B pos sparse res below
      exact (remove_returns hp _ _ _ _).mpr (bank P hp B pos sparse res below)
  · rw [RankedTowerClockMeetings.original_ranks.2]
    constructor
    · intro bank P hp B bot below
      exact (remove_returns hp _ _ _ _).mp (bank P hp B bot below)
    · intro bank P hp B bot below
      exact (remove_returns hp _ _ _ _).mpr (bank P hp B bot below)

private theorem skew_labels_at {x y z : ℕ} (i j : ℕ) (l : shortcutStep^[i] x=z)
    (r : shortcutStep^[j] y=z) {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) : P x ↔ P y := by
  have a:=OneFamilyChainEndToEnd.label_iterate hp i x
  have b:=OneFamilyChainEndToEnd.label_iterate hp j y
  rw [l] at a;rw [r] at b;exact a.trans b.symm

private theorem sample_labels (P : ℕ→Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    Tower P 32 TowerClockAntiphase.cofactor ∧ SameCofactorTowerGap.Gap P (32+2) 2 TowerClockAntiphase.cofactor := by
  let v:=TowerClockAntiphase.cofactor
  let c:=TowerClockAntiphase.c
  obtain ⟨a,b,d⟩:=TowerClockAntiphase.independent
  have mid : 3^(32+3)*v=3*c := by decide +kernel
  have top : 3^((32+2)+2)*v=9*c := by decide +kernel
  change (P (c-1) ↔ P (3^(32+3)*v-1)) ∧ (P (c-1) ↔ P (3^((32+2)+2)*v-1))
  rw [mid,top]
  exact ⟨skew_labels_at 288 299 a b hp,skew_labels_at 288 299 a d hp⟩

private theorem sample_off : ¬ReturnPrice (2^32*TowerClockAntiphase.cofactor) := by
  rintro ⟨s,y,w,oy,eq,paid⟩
  have vv : Odd TowerClockAntiphase.cofactor := ⟨7452382560,rfl⟩
  obtain ⟨hs,hy⟩:=odd_coordinates vv oy eq
  subst s;subst y
  obtain ⟨z,seg⟩:=(named_facts paid).2.2
  exact (TowerClockAntiphase.all_clocks (10+clocks w)).1 (seg.left.trans seg.right.symm)

private theorem samples_active :
    let v:=TowerClockAntiphase.cofactor
    let B:=SharpRow18717Residual4Deletion.sharpParent
    Active B 32 v ∧ Active (B+81) 32 v := by
  let v:=TowerClockAntiphase.cofactor
  let B:=SharpRow18717Residual4Deletion.sharpParent
  have form : 3^(32+2)*v=841+1024*242743629017353295860292 := by decide +kernel
  have unit : v%3=1 := by decide +kernel
  have band : B<8*(2^32*v) ∧ 4*(2^32*v) ≤ B ∧ B+81<8*(2^32*v) ∧ 4*(2^32*v) ≤ B+81 := by decide +kernel
  exact ⟨active_of_crest form (by decide) unit band.1 band.2.1,
    active_of_crest form (by decide) unit band.2.2.1 band.2.2.2⟩

/-- A physical sparse residual parent and a physical Three row-303 parent
both admit a price whose adjacent and gap-two arms never meet synchronously.
The actual labels agree by the skew (288,299) receipt. -/
theorem physical_antiphase :
    let v:=TowerClockAntiphase.cofactor
    let c:=TowerClockAntiphase.c
    let B:=SharpRow18717Residual4Deletion.sharpParent
    S B ∧ Residual4 B ∧ TriplingNineStackedThree.Bottom (B+81) ∧
      Active B 32 v ∧ Active (B+81) 32 v ∧
      ¬ReturnPrice (2^32*v) ∧
      (∀ i, shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (3*c-1) ∧
        shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (9*c-1)) ∧
      (∀ i j, i+j  ≤  587 →
        (shortcutStep^[i] (c-1)=shortcutStep^[j] (3*c-1) ↔ i=288 ∧ j=299) ∧
        (shortcutStep^[i] (c-1)=shortcutStep^[j] (9*c-1) ↔ i=288 ∧ j=299)) ∧
      (∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Tower P 32 v ∧ SameCofactorTowerGap.Gap P (32+2) 2 v) :=
  ⟨SharpRow18717Residual4Deletion.sharp_sparse,SharpRow18717Residual4Deletion.sharp_residual4,
    Or.inr (Or.inl (by decide +kernel)),samples_active.1,samples_active.2,sample_off,
    TowerClockAntiphase.all_clocks,TowerClockAntiphase.minimum_clocks,sample_labels⟩

/-- Ordinary equal-time search has a second successful endpoint on the
terminal two-cycle. Just one ordering suffices. -/
def ClockSearch (x y : ℕ) : Prop := ∃ j, shortcutStep^[j] x=shortcutStep^[j] y ∨
    (shortcutStep^[j] x=1 ∧ shortcutStep^[j] y=2)

theorem search_labels {x y : ℕ} (found : ClockSearch x y) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : P x ↔ P y := by
  obtain ⟨j,stop⟩:=found
  have chain (z : ℕ) (k : ℕ) : P z ↔ P (shortcutStep^[k] z) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have a:=chain x j
  have b:=chain y j
  rcases stop with same | ⟨one,two⟩
  · rw [same] at a;exact a.trans b.symm
  · rw [one] at a;rw [two] at b
    have base : P 1 ↔ P 2 := inv 1
    exact a.trans (base.trans b.symm)

private theorem on_cycle (k : ℕ) : shortcutStep^[k] 1=1 ∨ shortcutStep^[k] 1=2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

theorem search_of_convergence {x y : ℕ} (one : ∃ a, shortcutStep^[a] x=1)
    (two : ∃ b, shortcutStep^[b] y=1) : ClockSearch x y := by
  obtain ⟨a,ha⟩:=one;obtain ⟨b,hb⟩:=two
  have left : shortcutStep^[a+b] x=shortcutStep^[b] 1 := by
    rw [add_comm,iterate_add_apply,ha]
  have right : shortcutStep^[a+b] y=shortcutStep^[a] 1 := by rw [iterate_add_apply,hb]
  rcases on_cycle b with l|l <;> rcases on_cycle a with r|r
  · exact ⟨a+b,Or.inl ((left.trans l).trans (right.trans r).symm)⟩
  · exact ⟨a+b,Or.inr ⟨left.trans l,right.trans r⟩⟩
  · refine ⟨a+b+1,Or.inr ⟨?_,?_⟩⟩
    · rw [iterate_succ_apply',left,l];decide
    · rw [iterate_succ_apply',right,r];decide
  · exact ⟨a+b,Or.inl ((left.trans l).trans (right.trans r).symm)⟩

/-- The individual original price is covered by the ordered terminal
test despite the impossibility of a synchronized ordinary meeting. -/
theorem witness_stop : ClockSearch (TowerClockAntiphase.c-1) (3*TowerClockAntiphase.c-1) := by
  refine ⟨306,Or.inr ⟨?_,?_⟩⟩ <;>
    rw [show 306=305+1 by decide,iterate_succ_apply']
  · rw [TowerClockAntiphase.phases.1];decide
  · rw [TowerClockAntiphase.phases.2.1];decide
#print axioms search_of_convergence
#print axioms witness_stop

def RemainingSearch (stop : ℕ→ℕ→Prop) : Prop :=
  ∀ s v : ℕ, Odd v → v%3 ≠ 0 → (3^s*v)%4=1 →
    ¬ChartPrice (2^s*v) → ¬ReturnPrice (2^s*v) →
    stop (3^(s+2)*v-1) (3*(3^(s+2)*v)-1)

/-- Ordinary same-time search with either exact equality or the single ordered
terminal pair (1,2) is complete precisely at the strength of Collatz. This
statement retains every remaining grade and unit after both proved word
families are removed. Neither the search nor the equivalence decides them. -/
theorem clock_search_iff :
    (∀ n, 0<n → ReachesOne n) ↔ RemainingSearch ClockSearch := by
  constructor
  · intro hc s v odd _ _ _ _
    have vp : 0<v := by obtain ⟨k,hk⟩:=odd;omega
    have pos : 0<3^s*v := Nat.mul_pos (by positivity) vp
    have form : 3^(s+2)*v=9*(3^s*v) := by rw [pow_add];ring
    apply search_of_convergence
    · exact (reachesOne_iff_shortcut _).mp (hc _ (by omega))
    · exact (reachesOne_iff_shortcut _).mp (hc _ (by omega))
  · intro search
    apply original_ranks.1.mpr
    intro P hp B pos sp res below s v ov unit phase wall fee off earlier fresh upper
    have old : ¬ChartPrice (2^s*v) := fun h => off (Or.inl (Or.inr h))
    have recent : ¬ReturnPrice (2^s*v) := fun h => off (Or.inr h)
    have done:=search_labels (search s v ov unit phase old recent) hp
    change P (3^(s+2)*v-1) ↔ P (3^(s+3)*v-1)
    rw [show 3^(s+3)*v=3*(3^(s+2)*v) by rw [show s+3=(s+2)+1 by omega,pow_succ];ring]
    exact done

/-- Removing the terminal-pair condition yields a statement that is
unconditionally false, witnessed in both physical windows. -/
theorem equality_only_false :
    ¬RemainingSearch (fun x y => ∃ j, shortcutStep^[j] x=shortcutStep^[j] y) := by
  intro search
  obtain ⟨_,_,_,act,_,noReturn,never,_,_⟩ := physical_antiphase
  have old := fun h => act.noSparse (Or.inr h)
  obtain ⟨j,eq⟩ := search 32 TowerClockAntiphase.cofactor act.odd act.unit act.phase old noReturn
  exact (never j).1 eq
#print axioms clock_search_iff
#print axioms equality_only_false

#print axioms physical_antiphase
#print axioms original_ranks
#print axioms physical
#print axioms old_chart_disjoint
#print axioms funded_at_both
#print axioms sum_optimal
end CollatzConjecture.TowerReturnWords

namespace CollatzConjecture.TowerPhaseCensus
open Function TowerClockAntiphase
open private arith_word from Collatz.Community.Ledger.TowerClockAntiphase

inductive Outcome where | word | point | opposite | pending deriving DecidableEq
def Hit (x y : ℕ) := ∃ j : ℕ, shortcutStep^[j] x=shortcutStep^[j] y
def Affine (x y L R : ℕ) := ∃ j : ℕ, shortcutStep^[j] x=shortcutStep^[j] y ∧
    L*shortcutSlope j x=R*shortcutSlope j y
def Means (o : Outcome) (x y L R : ℕ) : Prop := match o with
  | .word => Affine x y L R
  | .point => Hit x y ∧ ¬Affine x y L R
  | .opposite => ¬Hit x y
  | .pending => True

def inspect : ℕ → ℕ → ℕ → ℕ → ℕ → Outcome
  | 0,_,_,_,_ => .pending
  | k+1,x,y,L,R =>
    if x=y then (if L=R then .word else .point)
    else if (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) then .opposite
    else inspect k (shortcutStep x) (shortcutStep y) (L*shortcutSlope 1 x) (R*shortcutSlope 1 y)

private theorem same (x L R : ℕ) : Affine x x L R ↔ L=R := by
  constructor
  · rintro ⟨j,_,eq⟩
    exact Nat.eq_of_mul_eq_mul_right (shortcutSlope_pos j x) eq
  · rintro rfl;exact ⟨0,rfl,rfl⟩

private theorem next (x y L R : ℕ) (ne : x ≠ y) :
    (Hit x y ↔ Hit (shortcutStep x) (shortcutStep y)) ∧
    (Affine x y L R ↔ Affine (shortcutStep x) (shortcutStep y) (L*shortcutSlope 1 x) (R*shortcutSlope 1 y)) := by
  have a (j z : ℕ) : shortcutStep^[1+j] z=shortcutStep^[j] (shortcutStep z) := by
    rw [add_comm,iterate_succ_apply]
  have b (j z K : ℕ) : K*shortcutSlope (1+j) z=(K*shortcutSlope 1 z)*shortcutSlope j (shortcutStep z) := by
    rw [shortcutSlope_add];simp only [iterate_one];ring
  constructor
  · constructor
    · rintro ⟨j,eq⟩;cases j with
      | zero => exact False.elim (ne eq)
      | succ j => exact ⟨j,by simpa only [iterate_succ_apply] using eq⟩
    · rintro ⟨j,eq⟩;exact ⟨1+j,by rw [a,a,eq]⟩
  · constructor
    · rintro ⟨j,eq,rate⟩;cases j with
      | zero => exact False.elim (ne eq)
      | succ j =>
        rw [show j+1=1+j by omega,b,b] at rate
        exact ⟨j,by simpa only [iterate_succ_apply] using eq,rate⟩
    · rintro ⟨j,h,e⟩;exact ⟨1+j,by rw [a,a,h],by rw [b,b,e]⟩

theorem sound (k x y L R : ℕ) : Means (inspect k x y L R) x y L R := by
  induction k generalizing x y L R with
  | zero => trivial
  | succ k ih =>
    rw [inspect]
    split
    · rename_i eq;subst y
      split
      · exact (same x L R).2 (by assumption)
      · exact ⟨⟨0,rfl⟩,fun h => (by assumption : L ≠ R) ((same x L R).1 h)⟩
    · rename_i ne
      split
      · rename_i anti
        rintro ⟨t,meet⟩
        exact never (N:=0) (x:=x) (y:=y) anti t meet
      · have h:=ih (shortcutStep x) (shortcutStep y) (L*shortcutSlope 1 x) (R*shortcutSlope 1 y)
        obtain ⟨hh,aa⟩:=next x y L R ne
        cases eq : inspect k (shortcutStep x) (shortcutStep y) (L*shortcutSlope 1 x) (R*shortcutSlope 1 y) <;>
          rw [eq] at h <;> simp only [Means] at h ⊢
        · exact aa.mpr h
        · exact ⟨hh.mpr h.1,fun w => h.2 (aa.mp w)⟩
        · exact fun w => h (hh.mp w)

def label (c : ℕ) := inspect 186 (c-1) (3*c-1) 1 3

theorem meaning (c : ℕ) :
    match label c with
    | .word => WordAt c
    | .point => Hit (c-1) (3*c-1) ∧ ¬WordAt c
    | .opposite => ¬Hit (c-1) (3*c-1)
    | .pending => True := by
  have equiv : Affine (c-1) (3*c-1) 1 3 ↔ WordAt c := by
    rw [arith_word];simp only [Affine,one_mul]
  have h:=sound 186 (c-1) (3*c-1) 1 3
  change Means (label c) _ _ _ _ at h
  cases eq : label c <;> rw [eq] at h <;> simp only [Means] at h
  · exact equiv.mp h
  · exact ⟨h.1,fun w => h.2 (equiv.mpr w)⟩
  · exact h
  · trivial

def sample (s : ℕ) := ((List.range 400).filter fun v => v%2=1 ∧ v%3 ≠ 0 ∧ (3^s*v)%4=1).map
  fun v => label (3^(s+2)*v)
def allSamples := [2,3,4,5].flatMap sample

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem partition : allSamples.count .word=39 ∧ allSamples.count .point=114 ∧
    allSamples.count .opposite=113 ∧ allSamples.count .pending=0 := by decide +kernel
#print axioms meaning
#print axioms partition
end CollatzConjecture.TowerPhaseCensus
