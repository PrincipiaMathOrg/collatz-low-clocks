import Collatz.Community.Ledger.Row314PathLevel

namespace CollatzConjecture.Row314PathRank
open Row314OrbitSource (Orbit invariant self)
open Row314CriticalTransfer (Valid Inv Active Distinct Link)
open Row314CommonRank (Below)
open Row314PathLevel (Within Admits Edge time same descend at_time)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 60000
set_option maxHeartbeats 64000000

noncomputable def level (d : ℕ) := max (time d) (time (9*d-1))
def Fast (d : ℕ) := ∃ x, Edge x d
def mark (i : ℕ) := (i+1)*(i+1)
noncomputable def rank (d : ℕ) := by
  classical
  exact mark (level d) + if Fast d then d else level d+1

def Best (x d : ℕ) : Prop := Edge x d ∧ ∀ c, Edge x c → d ≤ c
variable {x y d c i j : ℕ} {P : ℕ → Prop}

theorem spacing (le : i < j) : mark i+i+1 < mark j := by
  have h := Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.succ_le_succ le)
  have l : (i+1)*(i+1)+i+1 < (i+1+1)*(i+1+1) := by nlinarith
  exact l.trans_le h

theorem size (q : Edge x d) : level d=time x ∧ 100*d ≤ time x := by
  obtain ⟨p,a,l,r⟩ := q
  have u := a.1.1
  refine ⟨?_,l⟩
  unfold level
  rcases r with ⟨o,k⟩|⟨o,k⟩
  · rw [← same p u o,max_eq_left k.le]
  rw [← same p (by omega) o,max_eq_right k.le]

theorem charged (q : Edge x d) : rank d=mark (time x)+d := by
  have h := (size q).1
  rw [rank,if_pos (show Fast d from ⟨x,q⟩),h]

theorem range (d : ℕ) :
    mark (level d) ≤ rank d ∧ rank d ≤ mark (level d)+level d+1 := by
  by_cases h : Fast d
  · obtain ⟨x,q⟩ := h
    obtain ⟨e,l⟩ := size q
    rw [charged q,e]
    omega
  rw [rank,if_neg h]
  omega

theorem earlier (lt : level c < level d) : rank c < rank d :=
  (range c).2.trans_lt ((spacing lt).trans_le (range d).1)

theorem same_level (eq : rank c=rank d) : level c=level d :=
  le_antisymm (le_of_not_gt (fun h => (ne_of_lt (earlier h)) eq.symm))
    (le_of_not_gt (fun h => (ne_of_lt (earlier h)) eq))

theorem beat (q : Edge x c) (l : time x ≤ level d) (h : ¬Fast d) : rank c < rank d := by
  obtain ⟨e,a⟩ := size q
  rcases l.eq_or_lt with e'|lt
  · rw [charged q,e',rank,if_neg h]
    omega
  exact earlier (e.trans_lt lt)

theorem enter (v : Inv P) (low : Below rank P d)
    (h : ∀ c y, Edge y c → time y ≤ i → rank c < rank d)
    (p : 0 < x) (l : time x ≤ i) : P x ↔ P 1 := by
  have aux (j : ℕ) : ∀ z, 0 < z → time z=j → j ≤ i → (P z ↔ P 1) := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro z zp e le
      by_cases m : time z=0
      · exact ((Row314PathLevel.zero zp).mp m).labels v
      obtain ⟨c,f⟩ := descend zp (Nat.pos_of_ne_zero m)
      have u := f.2.1.1
      obtain ⟨y,yp,lt,q⟩ := f.labels v
      have yes := q.mp (low c u.1 u.2 (h c z f (e.trans_le le)))
      exact yes.trans (ih _ (lt.trans_eq e) y yp rfl ((lt.trans_eq e).le.trans le))
  exact aux _ x p rfl l

theorem prior (v : Inv P) (low : Below rank P d) (p : 0 < x)
    (l : time x < level d) : P x ↔ P 1 :=
  enter (i:=time x) v low (fun _ _ e a => earlier ((size e).1.trans_lt (a.trans_lt l))) p le_rfl

theorem closed (v : Inv P) (low : Below rank P d) (p : 0 < x)
    (l : time x ≤ level d) (u : ¬Fast d) : P x ↔ P 1 :=
  enter (i:=level d) v low (fun _ _ e a => beat e a u) p l

theorem fast (a : Active rank d) : Fast d := by
  obtain ⟨⟨p,_⟩,P,v,low,miss⟩ := a
  by_contra no
  apply miss
  exact (closed v low p (le_max_left ..) no).trans
    (closed v low (x:=9*d-1) (by omega) (le_max_right ..) no).symm

theorem distinct : Distinct rank := by
  intro d c a b eq
  have e := same_level eq
  rw [rank,if_pos (fast a),rank,if_pos (fast b),e] at eq
  omega

theorem pinned (v : Inv P) (low : Below rank P d) (q : Edge x d) :
    Q P d ↔ (P x ↔ P 1) := by
  obtain ⟨y,p,l,h⟩ := q.labels v
  exact h.trans (iff_congr Iff.rfl (prior v low p (l.trans_eq (size q).1.symm)))

theorem least (a : Active rank d) (q : Edge x d) : Best x d := by
  refine ⟨q,?_⟩
  intro c e
  by_contra! lt
  have l : rank c < rank d := by rw [charged e,charged q]; omega
  obtain ⟨_,F,v,low,no⟩ := a
  have y := e.2.1.1
  have below : Below rank F c := fun z p u k => low z p u (k.trans l)
  exact no ((pinned v low q).mpr ((pinned v below e).mp (low c y.1 y.2 l)))

theorem touching (q : Edge x d) (v : Valid c) (no : ¬Q (Orbit x) c)
    (lt : rank c < rank d) : Edge x c := by
  have p := q.1
  have u := v.1
  have w : 0 < 9*c-1 := by omega
  have touch : Orbit x c ∨ Orbit x (9*c-1) := by
    by_contra! missed
    exact no (iff_of_false missed.1 missed.2)
  have ge : time x ≤ level c := by
    rcases touch with o|o
    · exact (same p u o).trans_le (le_max_left ..)
    exact (same p w o).trans_le (le_max_right ..)
  have le : level c ≤ time x := by
    rw [← (size q).1]
    exact le_of_not_gt (fun gt => (not_lt_of_ge lt.le) (earlier gt))
  have tag : Fast c := by
    by_contra h
    exact (not_lt_of_ge lt.le) (beat q ge h)
  obtain ⟨y,e⟩ := tag
  have l := (size e).1.symm.trans_le le
  apply e.transport p
  rcases touch with h|h <;> rcases e.2.2.2 with ⟨o,r⟩|⟨o,r⟩
  · exact h.chain o.rev
  · exact ((not_le_of_gt r) (l.trans_eq (same p u h))).elim
  · exact ((not_le_of_gt r) (l.trans_eq (same p w h))).elim
  exact h.chain o.rev

theorem active (q : Best x d) : Active rank d := by
  refine ⟨q.1.2.1.1,Orbit x,invariant x,?_,q.1.split⟩
  intro c p u lt
  by_contra miss
  have e := touching q.1 ⟨p,u⟩ miss lt
  have h := q.2 c e
  rw [charged e,charged q.1] at lt
  omega

theorem unique (p : 0 < x) (h : 0 < time x) : ∃! d, Best x d := by
  classical
  have someD := descend p h
  let d := Nat.find someD
  have e : Edge x d := Nat.find_spec someD
  have l : ∀ c, Edge x c → d ≤ c := fun _ f => Nat.find_min' someD f
  exact ⟨d,⟨e,l⟩,fun c f => le_antisymm (f.2 d e) (l c f.1)⟩

theorem exact_cases (d : ℕ) : Active rank d ↔ ∃ x, Best x d := by
  constructor
  · intro a
    obtain ⟨x,e⟩ := fast a
    exact ⟨x,least a e⟩
  rintro ⟨x,q⟩
  exact active q

theorem allowed (a : Active rank d) : d%72≠10 ∧ 100*d ≤ level d := by
  obtain ⟨x,e⟩ := fast a
  exact ⟨e.2.1.2,e.2.2.1.trans_eq (size e).1.symm⟩

theorem one_orbit (a : Edge x d) (b : Edge y d) : Orbit x y := by
  have p := a.2.1.1.1
  have eq := (size a).1.symm.trans (size b).1
  rcases a.2.2.2 with ⟨h,l⟩|⟨h,l⟩ <;> rcases b.2.2.2 with ⟨g,r⟩|⟨g,r⟩
  · exact h.chain g.rev
  · exact ((ne_of_gt r) (eq.symm.trans (same a.1 p h))).elim
  · exact ((ne_of_gt l) (eq.trans (same b.1 p g))).elim
  exact h.chain g.rev

theorem same_demand (a : Best x d) (b : Best y c) : Orbit x y ↔ d=c := by
  constructor
  · intro o
    exact le_antisymm (a.2 c (b.1.transport a.1.1 o)) (b.2 d (a.1.transport b.1.1 o.rev))
  rintro rfl
  exact one_orbit a.1 b.1

def Remaining (P : ℕ → Prop) := ∀ x d, Best x d → Below rank P d → (P x ↔ P 1)

theorem all (v : Inv P) (solve : Remaining P) :
    ∀ d, Valid d → Q P d := by
  have h (k : ℕ) : ∀ d, Valid d → rank d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d u eq
      have low : Below rank P d := fun c p f lt => ih _ (lt.trans_eq eq) c ⟨p,f⟩ rfl
      by_contra miss
      obtain ⟨x,e⟩ := (exact_cases d).mp ⟨u,P,v,low,miss⟩
      exact miss ((pinned v low e.1).mpr (solve x d e low))
  exact fun x u => h _ x u rfl

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done x d h _
    have ok := collatz_of_open_steps done.1 done.2
    exact iff_of_true (ok x h.1.1) (ok 1 (by decide))
  intro solve
  have paid := all reachesOne_shortcut_invariant solve
  apply open_steps_of_collatz
  intro z p
  obtain ⟨w,pw,u,_,e⟩ := Row314UnitCore.lift_to_unit reachesOne_shortcut_invariant p
  by_contra no
  have m : ¬(ReachesOne w ↔ ReachesOne 1) := fun f => no (e.mpr (f.mpr ⟨0,rfl⟩))
  obtain ⟨d,h,_,bad⟩ := Row314WideRank.request reachesOne_shortcut_invariant pw u m
  exact bad (paid d (Row314WideRank.eligible h).1)


theorem reaches_iff (p : 0 < x) : ReachesOne x ↔ time x=0 := by
  rw [Row314PathLevel.zero p]
  constructor
  · intro f
    obtain ⟨i,h⟩ := (reachesOne_iff_shortcut x).mp f
    exact ⟨i,0,h⟩
  exact fun o => (o.labels reachesOne_shortcut_invariant).mpr ⟨0,rfl⟩

def Rim (d : ℕ) := Admits d ∧
  ((time d=100*d ∧ time (9*d-1)=0) ∨ (time (9*d-1)=100*d ∧ time d=0))

/-- Once the lower prices have been paid for ReachesOne, the
lower-cost arm has cost zero. No interior transfer is needed. -/
theorem rim (q : Edge x d) (low : Below rank ReachesOne d) : Rim d := by
  have p := q.2.1.1.1
  have u : 0 < 9*d-1 := by omega
  have h := (size q).1
  have l := q.2.2.1
  have l1 := Row314PathLevel.left q.2.1
  have r1 := Row314PathLevel.right q.2.1
  refine ⟨q.2.1,?_⟩
  rcases q.2.2.2 with ⟨o,lt⟩|⟨o,lt⟩
  · have ok := (prior reachesOne_shortcut_invariant low u (lt.trans_eq h.symm)).mpr ⟨0,rfl⟩
    have z := (reaches_iff u).mp ok
    have eq := same q.1 p o
    exact .inl ⟨by omega,z⟩
  have ok := (prior reachesOne_shortcut_invariant low p (lt.trans_eq h.symm)).mpr ⟨0,rfl⟩
  have z := (reaches_iff p).mp ok
  have eq := same q.1 u o
  exact .inr ⟨by omega,z⟩

theorem saturated (q : Rim d) : level d=100*d := by
  unfold level
  rcases q.2 with ⟨e,f⟩|⟨e,f⟩ <;> omega

theorem active_rim (a : Active rank d) (low : Below rank ReachesOne d) : Rim d := by
  obtain ⟨x,e⟩ := fast a
  exact rim e low

theorem interior (v : Valid d) (u : ¬Rim d) (low : Below rank ReachesOne d) :
    Q ReachesOne d := by
  by_contra no
  exact u (active_rim ⟨v,ReachesOne,reachesOne_shortcut_invariant,low,no⟩ low)

theorem rim_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Rim d → Below rank ReachesOne d → Q ReachesOne d := by
  constructor
  · intro done d q _
    have ok := collatz_of_open_steps done.1 done.2
    have p := q.1.1.1
    exact iff_of_true (ok d p) (ok (9*d-1) (by omega))
  intro solve
  apply open_steps_iff.mpr
  intro x d q low
  exact (pinned reachesOne_shortcut_invariant low q.1).mp (solve d (rim q.1 low) low)

#print axioms reaches_iff
#print axioms rim
#print axioms saturated
#print axioms active_rim
#print axioms interior
#print axioms rim_iff
#print axioms spacing
#print axioms charged
#print axioms prior
#print axioms fast
#print axioms distinct
#print axioms pinned
#print axioms active
#print axioms unique
#print axioms exact_cases
#print axioms allowed
#print axioms same_demand
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.Row314PathRank
