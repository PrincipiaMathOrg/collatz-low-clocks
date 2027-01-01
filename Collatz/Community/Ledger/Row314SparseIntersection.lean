import Collatz.Community.Ledger.Row314JointCut
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.Row314SparseIntersection

open Row314CriticalTransfer (Valid Inv Active Distinct Link Same)
open Row314JointCut (Barrier)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyPaperSourceRule (sourceRule_paperRequests)
open OneFamilyPaperRequestBounds (paper_ray_bounds)
open ThreeLowPairRank (Q)
open private same_inv same_left same_right from Collatz.Community.Ledger.Row314CriticalTransfer
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 8192

variable {U T : ℕ → ℕ} {b y c m : ℕ}

/-- Record a fixed union of strict lower sets. No comparison that was
available at either of these two buyers is made more expensive. -/
def unionCost (U : ℕ → ℕ) (b : ℕ) (T : ℕ → ℕ) (y z : ℕ) : ℕ :=
  if U z<U b ∨ T z<T y then 0 else 1

theorem threshold (link : Link U b T y) : unionCost U b T y b=1 := by
  have le := link.flip.first_cost
  simp [unionCost,not_lt_of_ge le]

theorem both (link : Link U b T y) {P : ℕ → Prop} :
    Below (unionCost U b T y) P b ↔ Below U P b ∧ Below T P y := by
  constructor
  · intro low
    constructor
    · intro z p a fee
      apply low z p a
      rw [threshold link]
      simp [unionCost,fee]
    intro z p a fee
    apply low z p a
    rw [threshold link]
    simp [unionCost,fee]
  rintro ⟨u,t⟩ z p a fee
  rw [threshold link,unionCost] at fee
  split at fee
  · rename_i paid
    exact paid.elim (u z p a) (t z p a)
  omega

theorem present (link : Link U b T y) : Active (unionCost U b T y) b := by
  obtain ⟨P,inv,l,r,bad⟩ := link.separated
  exact ⟨link.first,P,inv,(both link).mpr ⟨l,r⟩,bad⟩

theorem on_sparse (x : Active V c) : S c ∧ V c=c := by
  obtain ⟨⟨cp,_⟩,P,inv,below,bad⟩ := x
  cases ss : TriplingOneFamilySparseRequests.sparse Nat.size paperRequests c with
  | true => exact ⟨ss,TriplingOneFamilySparseRequests.rank_at_sparse ss⟩
  | false => exact (bad (TriplingOneFamilySparseRequests.outside
      sourceRule_paperRequests paper_ray_bounds inv cp ss below)).elim

theorem sparse_distinct : Distinct V := by
  intro c d a f eq
  exact (on_sparse a).2.symm.trans (eq.trans (on_sparse f).2)

theorem refine_link (link : Link U b T y) :
    ∃! c, Link (unionCost U b T y) b V c :=
  Row314CriticalTransfer.exists_link (present link) sparse_distinct

/-- This is one component for all three budgets, not a choice of
separate predicates witnessing each of the three failures. -/
abbrev Member (U : ℕ → ℕ) (b : ℕ) (T : ℕ → ℕ) (y c m : ℕ) :=
  Same (unionCost U b T y) b V c m

structure Block (U : ℕ → ℕ) (b : ℕ) (T : ℕ → ℕ) (y c m : ℕ) : Prop where
  old : Link U b T y
  last : Link (unionCost U b T y) b V c
  cut : Barrier (unionCost U b T y) b V c m

theorem exists_block (link : Link U b T y) : ∃ c m, Block U b T y c m := by
  obtain ⟨c,last,_⟩ := refine_link link
  obtain ⟨m,cut⟩ := Row314JointCut.obstruction last
  exact ⟨c,m,link,last,cut⟩

theorem Block.sparse (x : Block U b T y c m) : S c ∧ V c=c := on_sparse x.last.flip.active

theorem Block.budgets (x : Block U b T y c m) :
    let P := Member U b T y c m
    Inv P ∧ Below U P b ∧ Below T P y ∧ Below V P c ∧ ¬Q P b ∧ ¬Q P y ∧ ¬Q P c := by
  have inv := same_inv (unionCost U b T y) V b c m
  obtain ⟨l,r⟩ := (both x.old).mp (same_left (unionCost U b T y) V b c m)
  exact ⟨inv,l,r,same_right _ _ _ _ _,x.cut.first,
    fun ok => x.cut.first ((x.old.agreement inv l r).mpr ok),x.cut.second⟩

theorem Block.prices (x : Block U b T y c m) {d} (valid : Valid d)
    (diff : ¬Q (Member U b T y c m) d) : U b≤U d ∧ T y≤T d ∧ c≤V d := by
  obtain ⟨_,u,t,v,_⟩ := x.budgets
  rw [← x.sparse.2]
  exact ⟨le_of_not_gt (fun lt => diff (u d valid.1 valid.2 lt)),
    le_of_not_gt (fun lt => diff (t d valid.1 valid.2 lt)),
    le_of_not_gt (fun lt => diff (v d valid.1 valid.2 lt))⟩

private theorem two {P : ℕ → Prop} (inv : Inv P) {d : ℕ} (pos : 0<d) :
    P (4*d-1) ↔ P (9*d-1) := by
  have first : shortcutStep (4*d-1)=6*d-1 := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  have last : shortcutStep (6*d-1)=9*d-1 := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  have e := inv (4*d-1)
  have f := inv (6*d-1)
  rw [first] at e
  rw [last] at f
  exact e.trans f

theorem Block.size (x : Block U b T y c m) {d} (dp : 0<d)
    (diff : ¬Q (Member U b T y c m) d) : m≤4*d-1 := by
  let P := Member U b T y c m
  by_cases hit : P d
  · have l := x.cut.least d dp hit
    omega
  have h : P (9*d-1) := by
    by_contra no
    exact diff ⟨fun k => (hit k).elim,fun k => (no k).elim⟩
  exact x.cut.least (4*d-1) (by omega) ((two x.budgets.1 dp).mpr h)

open TriplingOneFamilySparseRequests (source parent drops)

/-- There is a failed request of the *actual least member*. Its sparse
price is at least the critical price, and it crosses both earlier cuts. -/
theorem Block.request (x : Block U b T y c m) :
    ∃ r∈paperRequests, ∃ t, source r t=m ∧
      let d := parent r t
      S d ∧ ¬Q (Member U b T y c m) d ∧
      U b≤U d ∧ T y≤T d ∧ c≤d ∧ d<196609*m := by
  classical
  let P := Member U b T y c m
  have inv : Inv P := x.budgets.1
  have self : P m := Row314JointCut.reflexive (unionCost U b T y) b V c m
  have no (z : ℕ) (zp : 0<z) (lt : z < m) (eq : P m ↔ P z) : False :=
    (not_le_of_gt lt) (x.cut.least z zp (eq.mp self))
  have fail : ∃ r∈paperRequests, ∃ t, source r t=m ∧ ¬Q P (parent r t) := by
    by_contra none
    obtain ⟨z,zp,lt,eq⟩ := sourceRule_paperRequests P inv m x.cut.large (by
      intro r mem t src
      by_contra bad
      exact none ⟨r,mem,t,src,bad⟩)
    exact no z zp lt eq
  obtain ⟨r,mem,t,src,bad⟩ := fail
  obtain ⟨stride,entry⟩ := paper_ray_bounds r mem
  obtain ⟨dp,row,limit⟩ := entry t
  rw [src] at limit
  have keep : drops (source r t) (Nat.size (source r t)) (source r t)=false := by
    rw [src]
    cases test : drops m (Nat.size m) m with
    | false => rfl
    | true =>
      obtain ⟨z,zp,lt,eq⟩ := TriplingOneFamilySparseRequests.drops_sound inv m _ m test
      exact (no z zp lt eq).elim
  have live : S (parent r t) :=
    TriplingOneFamilySparseRequests.sparse_of_request mem stride row keep
  have cheap : V (parent r t)=parent r t :=
    TriplingOneFamilySparseRequests.rank_at_sparse live
  obtain ⟨u,v,cost⟩ := x.prices ⟨dp,by omega⟩ bad
  exact ⟨r,mem,t,src,live,bad,u,v,cost.trans_eq cheap,limit⟩

theorem Block.bounds (x : Block U b T y c m) :
    m≤4*b-1 ∧ m≤4*y-1 ∧ m≤4*c-1 ∧ c<196609*m ∧ U b≤U c ∧ T y≤T c := by
  obtain ⟨_,_,_,_,fb,fy,fc⟩ := x.budgets
  obtain ⟨_,_,_,_,_,_,_,_,cost,limit⟩ := x.request
  obtain ⟨l,r,_⟩ := x.prices x.last.second fc
  exact ⟨x.size x.old.first.1 fb,x.size x.old.second.1 fy,
    x.size x.last.second.1 fc,cost.trans_lt limit,l,r⟩

/-- This transfers an escape in the simultaneous component back to
an original comparison under its own strict lower set. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (valid : Valid b) (prices : Distinct T)
    (escape : ∀ y c m, Block U b T y c m →
      ∃ z, 0<z ∧ z < m ∧ Member U b T y c m z)
    (below : Below U P b) : Q P b := by
  by_contra bad
  obtain ⟨y,link,_⟩ := Row314CriticalTransfer.exists_link (U:=U) (b:=b)
    ⟨valid,P,inv,below,bad⟩ prices
  obtain ⟨c,m,x⟩ := exists_block link
  obtain ⟨z,zp,lt,hit⟩ := escape y c m x
  exact (not_le_of_gt lt) (x.cut.least z zp hit)

#print axioms refine_link
#print axioms exists_block
#print axioms Block.budgets
#print axioms Block.request
#print axioms Block.bounds
#print axioms pay
end CollatzConjecture.Row314SparseIntersection
