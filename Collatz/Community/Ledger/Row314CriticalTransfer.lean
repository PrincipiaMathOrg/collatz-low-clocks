import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314CriticalTransfer
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

abbrev Valid (b : ℕ) : Prop := 0<b ∧ b%9=1
abbrev Inv (P : ℕ → Prop) : Prop := ∀ n,P n ↔ P (shortcutStep n)
def Active (U : ℕ → ℕ) (b : ℕ) : Prop :=
  Valid b ∧ ∃ P : ℕ → Prop, Inv P ∧ Below U P b ∧ ¬Q P b
def Distinct (V : ℕ → ℕ) : Prop :=
  ∀ ⦃c d⦄, Active V c → Active V d → V c=V d → c=d

/-- Enter all comparisons up to this absolute cost, while keeping all
strictly cheaper comparisons at the original buyer b. -/
def Reached (U : ℕ → ℕ) (b : ℕ) (V : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → Below U P b →
    (∀ d, 0<d → d%9=1 → V d≤k → Q P d) → Q P b

def Same (U : ℕ → ℕ) (b : ℕ) (V : ℕ → ℕ) (c x y : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → Below U P b → Below V P c → (P x ↔ P y)

structure Link (U : ℕ → ℕ) (b : ℕ) (V : ℕ → ℕ) (c : ℕ) : Prop where
  first : Valid b
  second : Valid c
  separated : ∃ P : ℕ → Prop, Inv P ∧ Below U P b ∧ Below V P c ∧ ¬Q P b
  matchArms :
    (Same U b V c b c ∧ Same U b V c (9*b-1) (9*c-1)) ∨
    (Same U b V c b (9*c-1) ∧ Same U b V c (9*b-1) c)

variable {U V : ℕ → ℕ} {b c d k : ℕ}

theorem self (v : Valid b) : Reached U b V (V b) :=
  fun _ _ _ available => available b v.1 v.2 le_rfl

theorem Same.rev {x y} (h : Same U b V c x y) : Same V c U b y x :=
  fun P inv l r => (h P inv r l).symm

theorem Link.agreement (e : Link U b V c) {P : ℕ → Prop} (inv : Inv P)
    (l : Below U P b) (r : Below V P c) : Q P b ↔ Q P c := by
  rcases e.matchArms with ⟨lo,hi⟩|⟨lo,hi⟩
  · unfold Q
    rw [lo P inv l r,hi P inv l r]
  unfold Q
  rw [lo P inv l r,hi P inv l r]
  exact iff_comm

theorem Link.flip (e : Link U b V c) : Link V c U b := by
  obtain ⟨P,inv,l,r,no⟩ := e.separated
  refine ⟨e.second,e.first,⟨P,inv,r,l,fun ok => no ((e.agreement inv l r).mpr ok)⟩,?_⟩
  rcases e.matchArms with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact Or.inl ⟨lo.rev,hi.rev⟩
  exact Or.inr ⟨hi.rev,lo.rev⟩

theorem Link.active (e : Link U b V c) : Active U b := by
  obtain ⟨P,inv,l,_,no⟩ := e.separated
  exact ⟨e.first,P,inv,l,no⟩

theorem Link.first_cost (e : Link U b V c) : U b ≤ U c := by
  obtain ⟨P,inv,l,r,no⟩ := e.separated
  exact le_of_not_gt (fun lt => no ((e.agreement inv l r).mpr (l c e.second.1 e.second.2 lt)))

theorem Link.reached (e : Link U b V c) : Reached U b V (V c) := by
  intro P inv l avail
  exact (e.agreement inv l (fun x p a ht => avail x p a ht.le)).mpr
    (avail c e.second.1 e.second.2 le_rfl)

theorem Link.minimal (e : Link U b V c) (hit : Reached U b V k) : V c ≤ k := by
  obtain ⟨P,inv,l,r,no⟩ := e.separated
  exact le_of_not_gt (fun lt => no (hit P inv l (fun x p a h => r x p a (h.trans_lt lt))))

theorem Link.unique (e : Link U b V c) (f : Link U b V d) (separate : Distinct V) : c=d :=
  separate e.flip.active f.flip.active (le_antisymm (e.minimal f.reached) (f.minimal e.reached))

private theorem needed {P : ℕ → Prop} (hit : Reached U b V k)
    (inv : Inv P) (l : Below U P b)
    (r : ∀ d, 0<d → d%9=1 → V d<k → Q P d) (no : ¬Q P b) :
    ∃ c, Valid c ∧ V c=k ∧ ¬Q P c := by
  by_contra absent
  refine no (hit P inv l ?_)
  intro d dp du cost
  rcases cost.eq_or_lt with eq|lt
  · by_contra bad
    exact absent ⟨d,⟨dp,du⟩,eq,bad⟩
  exact r d dp du lt

private theorem same_inv (U V : ℕ → ℕ) (b c x : ℕ) : Inv (Same U b V c x) := by
  intro y
  exact ⟨fun h P inv l r => (h P inv l r).trans (inv y),
    fun h P inv l r => (h P inv l r).trans (inv y).symm⟩

private theorem same_left (U V : ℕ → ℕ) (b c x : ℕ) : Below U (Same U b V c x) b := by
  intro d p a lt
  exact ⟨fun h P inv l r => (h P inv l r).trans (l d p a lt),
    fun h P inv l r => (h P inv l r).trans (l d p a lt).symm⟩

private theorem same_right (U V : ℕ → ℕ) (b c x : ℕ) : Below V (Same U b V c x) c := by
  intro d p a lt
  exact ⟨fun h P inv l r => (h P inv l r).trans (r d p a lt),
    fun h P inv l r => (h P inv l r).trans (r d p a lt).symm⟩

/-- The last comparison matches the two separate components, in one
of the two orientations. Here both sets of strict inequalities are fixed. -/
private theorem align (vb : Valid b) (vc : Valid c)
    (dis : ∃ P : ℕ → Prop, Inv P ∧ Below U P b ∧ Below V P c ∧ ¬Q P b)
    (implies : ∀ P : ℕ → Prop, Inv P → Below U P b → Below V P c → Q P c → Q P b) :
    Link U b V c := by
  refine ⟨vb,vc,dis,?_⟩
  obtain ⟨P,inv,l,r,bad⟩ := dis
  have incident (x : ℕ) (diff : ¬Q (Same U b V c x) b) :
      Same U b V c x c ∨ Same U b V c x (9*c-1) := by
    by_contra neither
    apply diff
    exact implies _ (same_inv U V b c x) (same_left U V b c x) (same_right U V b c x)
      ⟨fun h => (neither (.inl h)).elim,fun h => (neither (.inr h)).elim⟩
  have lo := incident b (fun equal => bad ((equal.mp (fun _ _ _ _ => Iff.rfl)) P inv l r))
  have hi := incident (9*b-1)
    (fun equal => bad ((equal.mpr (fun _ _ _ _ => Iff.rfl)) P inv l r).symm)
  rcases lo with a|a <;> rcases hi with d|d
  · exact (bad ((a P inv l r).trans (d P inv l r).symm)).elim
  · exact .inl ⟨a,d⟩
  · exact .inr ⟨a,d⟩
  exact (bad ((a P inv l r).trans (d P inv l r).symm)).elim

/-- Each unresolved original caller has exactly one critical comparison
in a second ordering if that ordering has distinct active prices.
Proofs at the second ordering are never assumed at the first one. -/
theorem exists_link (a : Active U b) (separate : Distinct V) :
    ∃! c, Link U b V c := by
  classical
  have existsK : ∃ k, Reached U b V k := ⟨V b,self a.1⟩
  let k := Nat.find existsK
  have hit : Reached U b V k := Nat.find_spec existsK
  have strict : ∃ P : ℕ → Prop, Inv P ∧ Below U P b ∧
      (∀ d, 0<d → d%9=1 → V d<k → Q P d) ∧ ¬Q P b := by
    by_contra absent
    by_cases zero : k=0
    · obtain ⟨P,inv,l,no⟩ := a.2
      exact absent ⟨P,inv,l,fun d _ _ cost => (show False by omega).elim,no⟩
    have earlier : Reached U b V (k-1) := by
      intro P inv l avail
      by_contra no
      exact absent ⟨P,inv,l,fun d dp du cost => avail d dp du (by omega),no⟩
    exact Nat.find_min existsK (show k-1<k by omega) earlier
  obtain ⟨P,inv,l,r,no⟩ := strict
  obtain ⟨c,vc,e,bad⟩ := needed hit inv l r no
  have rc : Below V P c := fun d dp du lt => r d dp du (lt.trans_eq e)
  have ca : Active V c := ⟨vc,P,inv,rc,bad⟩
  have link : Link U b V c := by
    apply align a.1 vc ⟨P,inv,l,rc,no⟩
    intro F invF low less paid
    by_contra deny
    obtain ⟨d,vd,f,fail⟩ := needed hit invF low (fun j p u t => less j p u (t.trans_eq e.symm)) deny
    have da : Active V d := ⟨vd,F,invF,fun j p u t => less j p u
      (t.trans_eq (f.trans e.symm)),fail⟩
    exact fail ((separate ca da (e.trans f.symm)) ▸ paid)
  exact ⟨c,link,fun d other => other.unique link separate⟩

/-- To buy an arbitrary caller at its original price it suffices to pay
its critical comparison uniformly using both strict lower sets. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (vb : Valid b) (separate : Distinct V)
    (solve : ∀ c, Link U b V c → ∀ F : ℕ → Prop, Inv F → Below U F b → Below V F c → Q F c)
    (below : Below U P b) : Q P b := by
  by_contra bad
  obtain ⟨c,link,_⟩ := exists_link (U:=U) (b:=b) (V:=V) ⟨vb,P,inv,below,bad⟩ separate
  obtain ⟨F,invariant,l,r,no⟩ := link.separated
  exact no ((link.agreement invariant l r).mpr (solve c link F invariant l r))

#print axioms Link.agreement
#print axioms Link.flip
#print axioms Link.unique
#print axioms exists_link
#print axioms pay
end CollatzConjecture.Row314CriticalTransfer
