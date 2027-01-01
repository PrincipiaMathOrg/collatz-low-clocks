import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.Row314SparseIntersection
import Collatz.Community.Ledger.OneFamilyComponentMinimum

namespace CollatzConjecture.Row314SparseActivePriority

open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Valid Inv Active)
open Row314CommonRank (Below)
open Row314PositiveFloor (Pool)
open Row314SharperInterval (A multiplier)
open OneFamilyChainEndToEnd (V reachesOne_shortcut_invariant label_iterate)
open ThreeLowPairRank (Q)
open private Discounted stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private target5 from Collatz.Community.Ledger.TriplingNineStackedThree

set_option exponentiation.threshold 4096
set_option maxRecDepth 20000

noncomputable abbrev grade (b : ℕ) := max (old b) (L*b)
def Prior (b : ℕ) : Prop :=
  ∀ d, d%576=82 → grade d<grade b → ReachesOne d ∧ ReachesOne (9*d-1)

/-- The protected original tariff at both physical Sparse residues modulo 288. -/
theorem sparse_price {c : ℕ} (profile : c%144=10) : old c=A*c := by
  classical
  have nd : ¬Discounted c := by
    intro paid
    have own : c%576=82 ∧ c%147456≠65170 := paid.1
    omega
  have off : ¬TriplingNineStackedThree.Bottom c := by
    unfold TriplingNineStackedThree.Bottom
    omega
  have nl : ¬ThreeRow224Price.Live c := fun h => by
    rcases h.2 with h|h <;> omega
  have ns : ¬ThreeCompanionSevenRank.Cheap7 c := by
    rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> omega
  obtain ⟨free,_,tier⟩ := target5 c profile
  have rank : TriplingNineStackedThree.rank c = TriplingNineStackedThree.weight 5*c := by
    delta TriplingNineStackedThree.rank
    rw [ite_eq_left free, tier]
  have row : old c=Row314CostedPointed.K*stock c := Row314CostlyTerminalLift.at_retained nd
  rw [row]
  change Row314CostedPointed.K * (ThreeRow224Price.W _ (multiplier*ThreeRow224Closed.scale^4) c) = A*c
  delta ThreeRow224Price.W
  rw [ite_eq_right nl,
    show ThreeRow303Closed.weight c = ThreeLowPairRank.W ThreeRow303Closed.budget c from rfl]
  delta ThreeLowPairRank.W
  rw [factor_old _ _ (Or.inl ns),off_price c off,rank]
  simp only [A,Nat.mul_assoc]

private theorem first_disagreement {U : ℕ → ℕ} {P : ℕ → Prop} (inv : Inv P)
    {d : ℕ} (valid : Valid d) (bad : ¬Q P d) :
    ∃ c, Active U c ∧ Below U P c ∧ ¬Q P c ∧ U c≤U d := by
  classical
  let F := fun k => ∃ c, U c=k ∧ Valid c ∧ ¬Q P c
  have ex : ∃ k,F k := ⟨U d,d,rfl,valid,bad⟩
  obtain ⟨c,price,v,b⟩ := Nat.find_spec ex
  have low : Below U P c := by
    intro a pos unit lt
    by_contra fail
    exact Nat.find_min ex (lt.trans_eq price) ⟨a,rfl,⟨pos,unit⟩,fail⟩
  exact ⟨c,⟨v,P,inv,low,b⟩,low,b,price.trans_le (Nat.find_min' ex ⟨d,rfl,valid,bad⟩)⟩

/-- The cutoff is the least R with grade b ≤ L*R. The Pool uses the original tariff. -/
theorem prior_pool {b : ℕ} (prior : Prior b) :
    ∃ R, grade b≤L*R ∧ Pool ReachesOne R := by
  classical
  have ex : ∃ R,grade b≤L*R := ⟨grade b,Nat.le_mul_of_pos_left _ lp⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro d pos unit cheap
  by_contra bad
  obtain ⟨a,active,_,diff,le⟩ := first_disagreement (U:=old) reachesOne_shortcut_invariant
    (show Valid d from ⟨pos,unit⟩) bad
  obtain ⟨row,prices⟩ := Row314CriticalOriginal.two_original active
  have size : a≤old a := by
    rcases prices with eq|eq
    · exact eq.ge
    rw [eq]
    exact Nat.le_mul_of_pos_left _ lp
  have earlier : grade a<grade b := by
    have cap : grade a≤L*old a :=
      max_le (Nat.le_mul_of_pos_left _ lp) (Nat.mul_le_mul_left L size)
    exact cap.trans_lt (lt_of_not_ge (Nat.find_min ex (le.trans_lt cheap)))
  obtain ⟨left,right⟩ := prior a row earlier
  exact diff ⟨fun _ => right,fun _ => left⟩

private theorem endpoint {c : ℕ} (profile : c%144=10)
    (fail : ¬(ReachesOne c ∧ ReachesOne (9*c-1))) :
    ∃ z, 0<z ∧ z%3≠0 ∧ z<6*c ∧ ¬ReachesOne z := by
  by_cases lo : ReachesOne c
  · have step : shortcutStep (6*c-1)=9*c-1 := by
      rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
      omega
    have inv := reachesOne_shortcut_invariant (6*c-1)
    rw [step] at inv
    exact ⟨6*c-1,by omega,by omega,by omega,fun r => fail ⟨lo,inv.mp r⟩⟩
  have st : shortcutStep c=c/2 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
  have inv := reachesOne_shortcut_invariant c
  rw [st] at inv
  exact ⟨c/2,by omega,by omega,by omega,fun r => lo (inv.mpr r)⟩

theorem profile_gap {b c : ℕ} (prior : Prior b) (profile : c%144=10)
    (bad : ¬(ReachesOne c ∧ ReachesOne (9*c-1))) : 2^724*grade b<grade c := by
  obtain ⟨R,room,pool⟩ := prior_pool prior
  obtain ⟨z,pos,unit,small,fail⟩ := endpoint profile bad
  let F := Row314SignBudget.fee
  have unpaid : 7*R<6*(F*z) := by
    apply lt_of_not_ge
    intro le
    exact fail ((Row314SignBudget.interval reachesOne_shortcut_invariant pool pos unit le).mpr ⟨0,rfl⟩)
  have bound : 7*grade b < (36*F*L)*c := calc
    _ ≤ 7*(L*R) := Nat.mul_le_mul_left _ room
    _ = L*(7*R) := by ring
    _ < L*(6*(F*z)) := Nat.mul_lt_mul_of_pos_left unpaid lp
    _ ≤ L*(6*(F*(6*c))) :=
      Nat.mul_le_mul_left L (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left F small.le))
    _ = _ := by ring
  have cost : 2^724*(36*F*L) ≤ 7*A := by decide +kernel
  have final : 7*(2^724*grade b) < 7*(A*c) := calc
    _ = 2^724*(7*grade b) := by ring
    _ < 2^724*((36*F*L)*c) := Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos _)
    _ = (2^724*(36*F*L))*c := (Nat.mul_assoc ..).symm
    _ ≤ (7*A)*c := Nat.mul_le_mul_right c cost
    _ = _ := Nat.mul_assoc .. 
  have lt : 2^724*grade b < A*c := by omega
  exact lt.trans_le ((sparse_price profile).symm.le.trans (le_max_left ..))

theorem active_gap {b c : ℕ} (prior : Prior b) (active : Active V c) :
    2^724*grade b<grade c := by
  have profile := TriplingOneFamilySparseRequests.sparse_profile (Row314SparseIntersection.on_sparse active).1
  apply profile_gap prior profile
  rintro ⟨left,right⟩
  obtain ⟨_,P,inv,_,bad⟩ := active
  have label {u : ℕ} (ru : ReachesOne u) : P u ↔ P 1 := by
    obtain ⟨j,e⟩ := (reachesOne_iff_shortcut u).mp ru
    simpa only [e] using label_iterate inv j u
  exact bad ((label left).trans (label right).symm)

/-- The same component predicate separates an actual active receiver at its own Sparse price. -/
theorem pointed {b x : ℕ} (prior : Prior b) (xp : 0<x) (fail : ¬ReachesOne x) :
    ∃ c, Active V c ∧ V c=c ∧ c<196609*x ∧ 2^724*grade b<grade c ∧
      Below V (OneFamilyComponentMinimum.Joined x) c ∧ ¬Q (OneFamilyComponentMinimum.Joined x) c := by
  classical
  let P := OneFamilyComponentMinimum.Joined x
  have inv : Inv P := OneFamilyComponentMinimum.joined_step x
  have base : ¬(P x ↔ P 1) := by
    intro eq
    have join : OneFamilyComponentMinimum.Joined x 1 := eq.mp ⟨0,0,rfl⟩
    exact fail ((OneFamilyComponentMinimum.joined_label reachesOne_shortcut_invariant join).mpr ⟨0,rfl⟩)
  have someBad : ∃ d, Valid d ∧ ¬Q P d := by
    by_contra absent
    apply base
    apply OneFamilyPaperSourceRule.constant_of_S inv _ x xp
    intro d pd sd
    by_contra no
    have row := TriplingOneFamilySparseRequests.sparse_profile sd
    exact absent ⟨d,⟨pd,by omega⟩,no⟩
  obtain ⟨d,vd,bad⟩ := someBad
  obtain ⟨c,active,low,diff,_⟩ := first_disagreement (U:=V) inv vd bad
  have cost := (Row314SparseIntersection.on_sparse active).2
  have size : c<196609*x := by
    apply lt_of_not_ge
    intro le
    apply base
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv low xp (le.trans_eq cost.symm)
  exact ⟨c,active,cost,size,active_gap prior active,low,diff⟩

/-- A failing physical joint buyer has an active Sparse receiver whose ordinary component
predicate separates its two arms. Both original-grade bounds concern this very receiver. -/
theorem first_joint {b : ℕ} (row : b%576=82) (prior : Prior b)
    (bad : ¬(ReachesOne b ∧ ReachesOne (9*b-1))) :
    ∃ x c, (x=b ∨ x=6*b-1) ∧ ¬ReachesOne x ∧ Active V c ∧ V c=c ∧
      c<1179654*b ∧ 2^724*grade b<grade c ∧ grade c<2^1775*grade b ∧
      Below V (OneFamilyComponentMinimum.Joined x) c ∧ ¬Q (OneFamilyComponentMinimum.Joined x) c := by
  have port : ∃ x, (x=b ∨ x=6*b-1) ∧ 0<x ∧ x<6*b ∧ ¬ReachesOne x := by
    by_cases low : ReachesOne b
    · have st : shortcutStep (6*b-1)=9*b-1 := by
        rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
        omega
      have inv := reachesOne_shortcut_invariant (6*b-1)
      rw [st] at inv
      exact ⟨_,Or.inr rfl,by omega,by omega,fun r => bad ⟨low,inv.mp r⟩⟩
    exact ⟨_,Or.inl rfl,by omega,by omega,low⟩
  obtain ⟨x,hx,pos,small,fail⟩ := port
  obtain ⟨c,active,vc,size,gap,below,diff⟩ := pointed prior pos fail
  have phys : c<1179654*b := by omega
  have prof := TriplingOneFamilySparseRequests.sparse_profile (Row314SparseIntersection.on_sparse active).1
  have eq : grade c=A*c := by
    change max (old c) (L*c)=A*c
    rw [sparse_price prof,max_eq_left (Nat.mul_le_mul_right c (by decide +kernel : L≤A))]
  have upper : grade c<2^1775*grade b := calc
    _ = A*c := eq
    _ < A*(1179654*b) := Nat.mul_lt_mul_of_pos_left phys Row314SharperInterval.posA
    _ = (A*1179654)*b := (Nat.mul_assoc ..).symm
    _ ≤ (2^1775*L)*b := Nat.mul_le_mul_right b (by decide +kernel)
    _ = 2^1775*(L*b) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)
  exact ⟨x,c,hx,fail,active,vc,phys,gap,upper,below,diff⟩

#print axioms sparse_price
#print axioms prior_pool
#print axioms profile_gap
#print axioms active_gap
#print axioms pointed
#print axioms first_joint
end CollatzConjecture.Row314SparseActivePriority
