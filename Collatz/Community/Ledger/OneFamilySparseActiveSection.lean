import Mathlib.Logic.Equiv.Defs
import Collatz.Community.Ledger.OneFamilySparseEqualCapSwitch

namespace CollatzConjecture.OneFamilySparseActiveSection

open OneFamilySparseEqualCapSwitch (Same Earlier Invariant Cap LeastAt indicator cap_iff_smaller)
open OriginalSparseFirstFailure (Sparse upper)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyComponentMinimum (ComponentMin)

def Smaller (b m : ℕ) : Prop := ∃ y, 0 < y ∧ y < m ∧ Same b m y
def Dies (b m : ℕ) : Prop := 0 < m ∧ ¬ Smaller b m ∧ Smaller (b+1) m
def Active (b : ℕ) : Prop := 0 < b ∧ Sparse b ∧ ¬ Same b b (upper b)
def Minimum (b x n : ℕ) : Prop :=
  0 < n ∧ Same b x n ∧ ∀ y, 0 < y → Same b x y → n ≤ y

private theorem rr (b x : ℕ) : Same b x x := fun _ _ _ => Iff.rfl
private theorem ss {b x y : ℕ} (h : Same b x y) : Same b y x :=
  fun P hp he => (h P hp he).symm
private theorem tt {b x y z : ℕ} (h : Same b x y) (g : Same b y z) : Same b x z :=
  fun P hp he => (h P hp he).trans (g P hp he)
private theorem mono {b c x y : ℕ} (le : b ≤ c) (h : Same b x y) : Same c x y :=
  fun P hp he => h P hp (fun f pf sf lf => he f pf sf (lt_of_lt_of_le lf le))
private theorem extra {b : ℕ} {P : ℕ → Prop} (he : Earlier b P)
    (hb : 0 < b → Sparse b → Q P b) : Earlier (b+1) P := by
  intro f pf sf lt
  by_cases eq : f = b
  · subst f; exact hb pf sf
  · exact he f pf sf (by omega)

theorem successor {b x y : ℕ} (pb : 0 < b) (sb : Sparse b) :
    Same (b+1) x y ↔ Same b x y ∨
      (Same b x b ∧ Same b (upper b) y) ∨ (Same b x (upper b) ∧ Same b b y) := by
  classical
  have edge : Same (b+1) b (upper b) := fun _ _ he => he b pb sb (by omega)
  constructor
  · intro new
    by_cases covered : Same b x b ∨ Same b x (upper b)
    · let U := fun z => Same b b z ∨ Same b (upper b) z
      have inv : Invariant U := fun z => or_congr ((indicator b b).1 z) ((indicator b (upper b)).1 z)
      have old : Earlier b U := fun f pf sf lf =>
        or_congr ((indicator b b).2 f pf sf lf) ((indicator b (upper b)).2 f pf sf lf)
      have pay : Q U b := ⟨fun _ => Or.inr (rr _ _), fun _ => Or.inl (rr _ _)⟩
      have hx : U x := covered.elim (fun h => Or.inl (ss h)) (fun h => Or.inr (ss h))
      have hy : U y := (new U inv (extra old (fun _ _ => pay))).mp hx
      rcases covered with h | h <;> rcases hy with k | k
      · exact Or.inl (tt h k)
      · exact Or.inr (Or.inl ⟨h,k⟩)
      · exact Or.inr (Or.inr ⟨h,k⟩)
      · exact Or.inl (tt h k)
    · have pay : Q (Same b x) b := iff_of_false (fun l => covered (Or.inl l)) (fun r => covered (Or.inr r))
      exact Or.inl ((new _ (indicator b x).1 (extra (indicator b x).2 (fun _ _ => pay))).mp (rr b x))
  · rintro (h | ⟨l,u⟩ | ⟨u,l⟩)
    · exact mono (by omega) h
    · exact tt (mono (by omega) l) (tt edge (mono (by omega) u))
    · exact tt (mono (by omega) u) (tt (ss edge) (mono (by omega) l))

theorem active_of_dies {b m : ℕ} (loss : Dies b m) : Active b := by
  classical
  by_contra h
  obtain ⟨y,py,lt,new⟩ := loss.2.2
  apply loss.2.1
  refine ⟨y,py,lt,fun P hp he => new P hp (extra he ?_)⟩
  intro pb sb
  by_contra fail
  exact h ⟨pb,sb,fun hit => fail (hit P hp he)⟩

private theorem findMinimum {b x : ℕ} (pos : 0 < x) : ∃ n, Minimum b x n := by
  classical
  have exists' : ∃ n, 0 < n ∧ Same b x n := ⟨x,pos,rr b x⟩
  exact ⟨Nat.find exists', (Nat.find_spec exists').1, (Nat.find_spec exists').2,
    fun y py hy => Nat.find_min' exists' ⟨py,hy⟩⟩

private theorem orient {b m y x z i j : ℕ} (loss : Dies b m)
    (yi : 0 < y) (lt : y < m) (xm : Same b x m) (zy : Same b z y)
    (mi : Minimum b x i) (mj : Minimum b z j) : m = i ∧ j < i := by
  have le := mi.2.2 m loss.1 xm
  have ge : m ≤ i := by
    by_contra h
    exact loss.2.1 ⟨i,mi.1,by omega,tt (ss xm) mi.2.1⟩
  have jle := mj.2.2 y yi zy
  omega

private theorem dies_at {b x m z : ℕ} (mx : Minimum b x m) (py : 0 < z)
    (small : z < m) (hit : Same (b+1) m z) : Dies b m :=
  ⟨mx.1,fun ⟨y,p,l,h⟩ => Nat.not_lt_of_ge (mx.2.2 y p (tt mx.2.1 h)) l,⟨z,py,small,hit⟩⟩

theorem larger_minimum {b m i j : ℕ} (act : Active b)
    (mi : Minimum b b i) (mj : Minimum b (upper b) j) : Dies b m ↔ m = max i j := by
  constructor
  · intro loss
    obtain ⟨y,py,lt,h⟩ := loss.2.2
    rcases (successor act.1 act.2.1).mp h with old | ⟨l,r⟩ | ⟨r,l⟩
    · exact False.elim (loss.2.1 ⟨y,py,lt,old⟩)
    · have k := orient loss py lt (ss l) r mi mj
      omega
    · have k := orient loss py lt (ss r) l mj mi
      omega
  · intro eq
    have ne : i ≠ j := by
      rintro rfl
      exact act.2.2 (tt mi.2.1 (ss mj.2.1))
    have edge : Same (b+1) b (upper b) := fun _ _ he => he b act.1 act.2.1 (by omega)
    have meet : Same (b+1) i j := tt (mono (by omega) (ss mi.2.1)) (tt edge (mono (by omega) mj.2.1))
    rcases lt_or_gt_of_ne ne with lt | gt
    · have : m = j := by omega
      exact this ▸ dies_at mj mi.1 lt (ss meet)
    · have : m = i := by omega
      exact this ▸ dies_at mi mj.1 gt meet

theorem unique_input {b : ℕ} (active : Active b) : ∃! m, Dies b m := by
  obtain ⟨i,mi⟩ := findMinimum (b:=b) active.1
  have pb := active.1
  have positive : 0 < upper b := by dsimp only [upper]; omega
  obtain ⟨j,mj⟩ := findMinimum (b:=b) positive
  exact ⟨max i j,(larger_minimum active mi mj).mpr rfl,fun y h => (larger_minimum active mi mj).mp h⟩

theorem ordinary_min {b m : ℕ} (loss : Dies b m) : 1 < m ∧ ComponentMin m := by
  obtain ⟨y,py,lt,_⟩ := loss.2.2
  refine ⟨by omega, ?_⟩
  intro z pz hit
  by_contra h
  exact loss.2.1 ⟨z,pz,by omega,fun _ hp _ => OneFamilyComponentMinimum.joined_label hp hit⟩

private theorem least_attained_once {m b c : ℕ} (x : Dies b m) (y : Dies c m) : b = c := by
  have no {v w : ℕ} (a : Dies v m) (z : Dies w m) (lt : v < w) : False := by
    obtain ⟨t,pt,l,h⟩ := a.2.2
    exact z.2.1 ⟨t,pt,l,mono (by omega) h⟩
  rcases lt_trichotomy b c with h | h | h
  · exact False.elim (no x y h)
  · exact h
  · exact False.elim (no y x h)

theorem unique_price {m : ℕ} (one : 1 < m) (minimum : ComponentMin m) :
    ∃! b, Dies b m := by
  classical
  have init : ¬Smaller 0 m := by
    rintro ⟨y,py,lt,h⟩
    have id : OneFamilyComponentMinimum.Joined m m := ⟨0,0,rfl⟩
    have j := (h _ (OneFamilyComponentMinimum.joined_step m) (fun c _ _ lc => by omega)).mp id
    exact Nat.not_lt_of_ge (minimum y py j) lt
  have hits : ∃ b, Smaller (b+1) m := by
    refine ⟨196609*m,1,by decide,one,fun P hp he => ?_⟩
    exact OriginalSparseFirstFailure.paid_of_earlier hp he (by omega : 0 < m) (by omega)
  let b := Nat.find hits
  have hit : Smaller (b+1) m := Nat.find_spec hits
  have loss : Dies b m := by
    refine ⟨by omega,?_,hit⟩
    intro prev
    by_cases h : b=0
    · exact init (h ▸ prev)
    · apply Nat.find_min hits (m:=b-1) (by change b-1 < b; omega)
      simpa only [show b-1+1=b by omega] using prev
  exact ⟨b,loss,fun c hc => least_attained_once hc loss⟩

theorem sharp_cap {b m u : ℕ} (loss : Dies b m) :
    Cap m u ↔ b ≤ u := by
  rw [cap_iff_smaller (ordinary_min loss).1]
  constructor
  · rintro ⟨y,py,lt,h⟩
    by_contra fail
    exact loss.2.1 ⟨y,py,lt,mono (by omega) h⟩
  · intro le
    obtain ⟨y,py,lt,h⟩ := loss.2.2
    exact ⟨y,py,lt,mono (by omega) h⟩


/-- The dying strict block itself realizes the original least pair. -/
theorem original_witness {b m : ℕ} (loss : Dies b m) :
    Invariant (Same b m) ∧ Earlier b (Same b m) ∧ LeastAt (Same b m) m ∧
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V (Same b m) b ∧ ¬Q (Same b m) b := by
  have one := (ordinary_min loss).1
  have noRoot : ¬Same b m 1 := fun h => loss.2.1 ⟨1,by decide,one,h⟩
  have old := (indicator b m).2
  have act := active_of_dies loss
  refine ⟨(indicator b m).1,old,⟨loss.1,fun h => noRoot (h.mp (rr b m)),?_⟩,
    OriginalSparseComponentSeparation.below_of_earlier_labels (indicator b m).1 act.2.1 old,?_⟩
  · intro y py lt
    exact iff_of_false (fun h => loss.2.1 ⟨y,py,lt,h⟩) noRoot
  · intro q
    obtain ⟨y,py,lt,new⟩ := loss.2.2
    exact loss.2.1 ⟨y,py,lt,(new _ (indicator b m).1 (extra old (fun _ _ => q))).mp (rr b m)⟩

theorem price_lt {b m : ℕ} (loss : Dies b m) : b < 196609*m := by
  by_contra h
  have c := original_witness loss
  exact c.2.2.1.2.1 (OriginalSparseFirstFailure.paid_of_earlier c.1 c.2.1 loss.1 (by omega))

private noncomputable def assigned (v : {b : ℕ // Active b}) : ℕ :=
  Classical.choose (unique_input v.property).exists
private theorem assigned_spec (v : {b : ℕ // Active b}) : Dies v.val (assigned v) :=
  Classical.choose_spec (unique_input v.property).exists
private noncomputable def priceOf (v : {m : ℕ // 1 < m ∧ ComponentMin m}) : ℕ :=
  Classical.choose (unique_price v.property.1 v.property.2).exists
private theorem priceOf_spec (v : {m : ℕ // 1 < m ∧ ComponentMin m}) : Dies (priceOf v) v.val :=
  Classical.choose_spec (unique_price v.property.1 v.property.2).exists

/-- Increasing the original Sparse price through one active buyer kills a unique ordinary
component minimum. Every ordinary component minimum other than 1 is killed at one buyer. -/
noncomputable def sectionEquiv : {b : ℕ // Active b} ≃ {m : ℕ // 1 < m ∧ ComponentMin m} where
  toFun v := ⟨assigned v,ordinary_min (assigned_spec v)⟩
  invFun v := ⟨priceOf v,active_of_dies (priceOf_spec v)⟩
  left_inv v := by
    apply Subtype.ext
    exact least_attained_once (priceOf_spec ⟨_,ordinary_min (assigned_spec v)⟩) (assigned_spec v)
  right_inv v := by
    apply Subtype.ext
    exact (unique_input (active_of_dies (priceOf_spec v))).unique
      (assigned_spec ⟨_,active_of_dies (priceOf_spec v)⟩) (priceOf_spec v)

theorem section_spec (v : {b : ℕ // Active b}) : Dies v.val (sectionEquiv v).val := assigned_spec v

/-- The structural active buyers are exactly the failing original universal callbacks at
positive Sparse prices, with the authentic Below. -/
theorem active_iff_original {b : ℕ} (pb : 0 < b) (sb : Sparse b) :
    Active b ↔ ¬OriginalSparseFirstFailure.Callback b := by
  constructor
  · intro act cb
    obtain ⟨m,loss,_⟩ := unique_input act
    have paid := original_witness loss
    exact paid.2.2.2.2 (cb _ paid.1 paid.2.2.2.1)
  · intro fails
    refine ⟨pb,sb,fun same => fails ?_⟩
    intro P hp below
    apply same P hp
    intro c pc sc lt
    apply below c pc (OneFamilyChainEndToEnd.S_mod_nine sc)
    rw [show OneFamilyChainEndToEnd.V c = c from TriplingOneFamilySparseRequests.rank_at_sparse sc,
      show OneFamilyChainEndToEnd.V b = b from TriplingOneFamilySparseRequests.rank_at_sparse sb]
    exact lt

#print axioms active_iff_original
#print axioms successor
#print axioms larger_minimum
#print axioms unique_input
#print axioms unique_price
#print axioms sharp_cap
#print axioms original_witness
#print axioms price_lt
#print axioms sectionEquiv
#print axioms section_spec

end CollatzConjecture.OneFamilySparseActiveSection
