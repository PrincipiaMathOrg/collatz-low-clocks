import Collatz.Ledger.HLRestartPrice

/-!
# An earlier preference compatible with every later test

Insert a test G before arbitrary additional priorities L. On the stratum
where G has the same truth value, the two guards on each t record t
exactly. A comparison from false to true need only keep the three base
tests. This admits external visitors without requiring that an exchange
itself be a signed schedule or preserve unrelated lower labels.
-/

namespace CollatzConjecture.HLRestartGuard

open HLScopeFilter HLPriority HLRestartPrice

variable {G t : Test} {L : List Test} {x e y f : Seq}

def loose (G t : Test) : Test where
  holds := fun e => G.holds e ∨ t.holds e
  tail := fun h i => h.imp (fun g => G.tail g i) (fun a => t.tail a i)
  signed := fun s h => h.imp (G.signed s) (t.signed s)

def tight (G t : Test) : Test where
  holds := fun e => G.holds e ∧ t.holds e
  tail := fun h i => ⟨G.tail h.1 i, t.tail h.2 i⟩
  signed := fun s h => ⟨G.signed s h.1, t.signed s h.2⟩

def lower (G : Test) : List Test → List Test
  | [] => []
  | t :: L => loose G t :: tight G t :: lower G L

def guarded (G : Test) (L : List Test) := G :: lower G L

theorem stable (g : Prefix G) (h : Stable L) : Stable (guarded G L) := by
  have down : Stable (lower G L) := by
    induction L with
    | nil => exact stable_nil
    | cons t L ih =>
      have a : Prefix t := h t List.mem_cons_self
      have b := ih (fun v m => h v (List.mem_cons_of_mem _ m))
      intro v m
      simp only [lower,List.mem_cons] at m
      rcases m with rfl|rfl|m
      · intro f q k
        exact Or.imp (fun s => g s k) (fun s => a s k) q
      · intro f q k
        exact ⟨g q.1 k, a q.2 k⟩
      exact b _ m
  intro v m
  rcases List.mem_cons.mp m with rfl|m
  · exact g
  exact down _ m

private theorem keep_cons :
    keep (t :: L) e f ↔ (t.holds e → t.holds f) ∧ keep L e f := by
  constructor
  · intro a
    exact ⟨a _ List.mem_cons_self,fun v m => a _ (List.mem_cons_of_mem _ m)⟩
  · rintro ⟨a,b⟩ v m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    exact b _ m

private theorem split_tests :
    keep (tests L) e f ↔ keep (tests []) e f ∧ keep L e f := by
  have z : keep [] e f := by intro v m; simp at m
  simp only [tests,keep_cons,z,and_true,and_assoc]

private theorem lower_keep (g : G.holds e → G.holds f)
    (h : keep L e f) : keep (lower G L) e f := by
  induction L with
  | nil => exact h
  | cons t L ih =>
    obtain ⟨a,b⟩ := keep_cons.mp h
    exact keep_cons.mpr ⟨fun q => Or.imp g a q,
      keep_cons.mpr ⟨fun q => ⟨g q.1, a q.2⟩, ih b⟩⟩

private theorem lower_restore (g : G.holds f → G.holds e)
    (h : keep (lower G L) e f) : keep L e f := by
  induction L with
  | nil => exact h
  | cons t L ih =>
    obtain ⟨a,b⟩ := keep_cons.mp h
    obtain ⟨b,c⟩ := keep_cons.mp b
    refine keep_cons.mpr ⟨?_,ih c⟩
    intro q
    rcases a (Or.inr q) with z|z
    · exact (b ⟨g z,q⟩).2
    exact z

private theorem lower_gain (u : ¬G.holds e) (v : G.holds f) :
    keep (lower G L) e f := by
  induction L with
  | nil => intro t m; simp [lower] at m
  | cons t L ih =>
    exact keep_cons.mpr ⟨fun _ => Or.inl v,
      keep_cons.mpr ⟨fun a => (u a.1).elim, ih⟩⟩

theorem restore (h : First (guarded G L) x e) : First (G :: L) x e := by
  refine ⟨h.marks,h.escapes,h.preferred,?_⟩
  intro y f hy u k
  obtain ⟨a,b⟩ := split_tests.mp k
  obtain ⟨g,b⟩ := keep_cons.mp b
  have p : keep (tests (guarded G L)) e f :=
    split_tests.mpr ⟨a,keep_cons.mpr ⟨g,lower_keep g b⟩⟩
  obtain ⟨r,s⟩ := h.compare hy u p
  obtain ⟨c,d⟩ := split_tests.mp r
  obtain ⟨j,d⟩ := keep_cons.mp d
  exact ⟨split_tests.mpr ⟨c,keep_cons.mpr ⟨j,lower_restore g d⟩⟩,s⟩

theorem entry (h : First (guarded G L) x e) (hy : Marks y f)
    (u : HasUnboundedOrbit (y 0)) (k : keep (tests []) e f) (v : G.holds f) :
    G.holds e := by
  by_contra bad
  have p : keep (tests (guarded G L)) e f :=
    split_tests.mpr ⟨k,keep_cons.mpr ⟨fun _ => v,lower_gain bad v⟩⟩
  exact bad ((keep_cons.mp (split_tests.mp (h.compare hy u p).1).2).1 v)

theorem joint (G : Test) (L : List Test) {m : ℕ} (hp : 0 < m)
    (hu : HasUnboundedOrbit m) :
    ∃ x e, First (G :: L) x e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
        keep (tests []) e f → G.holds f → G.holds e := by
  obtain ⟨x,e,h⟩ := choose_first (guarded G L) hp hu
  exact ⟨x,e,restore h,fun hy u k v => entry h hy u k v⟩

/-- Keep the original order of all priorities, provided G occurs somewhere.
This matters when a later reduction requires a specific head test. -/
theorem joint_at (g : G ∈ L) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, First L x e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
        keep (tests []) e f → G.holds f → G.holds e := by
  obtain ⟨x,e,h,a⟩ := joint G L hp hu
  refine ⟨x,e,⟨h.marks,h.escapes,h.preferred,?_⟩,a⟩
  intro y f hy u k
  obtain ⟨p,q⟩ := split_tests.mp k
  have r : keep (tests (G :: L)) e f :=
    split_tests.mpr ⟨p,keep_cons.mpr ⟨q G g,q⟩⟩
  obtain ⟨v,s⟩ := h.compare hy u r
  obtain ⟨i,j⟩ := split_tests.mp v
  exact ⟨split_tests.mpr ⟨i,(keep_cons.mp j).2⟩,s⟩

#print axioms stable
#print axioms restore
#print axioms entry
#print axioms joint
#print axioms joint_at

end CollatzConjecture.HLRestartGuard
