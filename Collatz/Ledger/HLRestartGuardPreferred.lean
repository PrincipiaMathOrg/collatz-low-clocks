import Collatz.Ledger.HLPrimePacket

/-!
# Ordered visitor gains at a prime-preferred minimum

Keep the original tests unchanged. First maximize an ordered sublist
among the eligible escapes, then invoke the ordinary comparison theorem.
To rule out a visitor gaining a given test one need only retain the
strictly earlier tests. These gains work even for a visitor outside the
signed schedule class, at any price.
-/

namespace CollatzConjecture.HLRestartGuardPreferred

open HLScopeFilter HLPriority HLPrimePacket

variable {e f x y : Seq} {T G : Test} {L R P Q : List Test} {A : Seq → Prop}

/-- Restrict to witnesses passing t if any exist in A. -/
def refineAt (t : Test) (A : Seq → Prop) (e : Seq) : Prop :=
  A e ∧ (Available (fun f => A f ∧ t.holds f) → t.holds e)

def selectAt : List Test → (Seq → Prop) → Seq → Prop
  | [], A => A
  | t :: R, A => selectAt R (refineAt t A)

theorem available (R : List Test) (a : Available A) : Available (selectAt R A) := by
  induction R generalizing A with
  | nil => exact a
  | cons t R ih =>
    apply ih (A := refineAt t A)
    by_cases h : Available (fun f => A f ∧ t.holds f)
    · obtain ⟨x,e,hx,u,b,c⟩ := h
      exact ⟨x,e,hx,u,b,fun _ => c⟩
    obtain ⟨x,e,hx,u,b⟩ := a
    exact ⟨x,e,hx,u,b,fun c => (h c).elim⟩

theorem prior (h : selectAt R A e) : A e := by
  induction R generalizing A with
  | nil => exact h
  | cons t R ih => exact (ih (A := refineAt t A) h).1

theorem retain (h : selectAt R A e) (a : A f) (k : keep R e f) : selectAt R A f := by
  induction R generalizing A with
  | nil => exact a
  | cons t R ih =>
    have b : refineAt t A e := prior (R := R) h
    exact ih (A := refineAt t A) h
      ⟨a,fun v => k t List.mem_cons_self (b.2 v)⟩
      (fun g m => k g (List.mem_cons_of_mem _ m))

theorem gain (h : selectAt (P ++ G :: Q) A e)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (a : A f) (k : keep P e f) (g : G.holds f) : G.holds e := by
  induction P generalizing A with
  | nil =>
    have b : refineAt G A e := prior (R := Q) h
    exact b.2 ⟨y,f,hy,u,a,g⟩
  | cons t P ih =>
    have b : refineAt t A e := prior (R := P ++ G :: Q) h
    exact ih (A := refineAt t A) h
      ⟨a,fun v => k t List.mem_cons_self (b.2 v)⟩
      (fun z m => k z (List.mem_cons_of_mem _ m))

/-- A visitor may ignore all the tests following the one it gains. -/
def Wins (R : List Test) (A : Seq → Prop) (e : Seq) : Prop :=
  ∀ {P G Q}, R = P ++ G :: Q → ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    A f → keep P e f → G.holds f → G.holds e

theorem compared (s : R ⊆ tests L) (a : Available A)
    (k : ∀ {g h}, A g → keep (tests L) g h → A h) :
    ∃ x e, Compared L x e ∧ A e ∧ Wins R A e := by
  obtain ⟨x,e,hx,u,b,c⟩ := choose_from (tests L) (available R a)
  have d := prior b
  refine ⟨x,e,⟨hx,u,?_⟩,d,?_⟩
  · intro y f hy v w
    exact c hy v (retain b (k d w) (fun t m => w t (s m))) w
  intro P G Q eq y f hy v af w g
  exact gain (eq ▸ b : selectAt (P ++ G :: Q) A e) hy v af w g

def protectedAt (T : Test) (e : Seq) : Prop :=
  Eligible T e ∧ (Available (fun g => Eligible T g ∧ HLScopeRange.Light (-2) g) →
    HLScopeRange.Light (-2) e)

theorem preserve (a : protectedAt T e) (t : T.holds e → T.holds f)
    (z : HLScopeRange.Light (-2) e → HLScopeRange.Light (-2) f) :
    protectedAt T f :=
  ⟨fun b => t (a.1 b),fun b => z (a.2 b)⟩

theorem preferred (m : T ∈ L) (s : R ⊆ tests L) {n : ℕ} (hp : 0<n)
    (hu : HasUnboundedOrbit n) :
    ∃ x e, Preferred T L x e ∧ Wins R (protectedAt T) e := by
  obtain ⟨y,f,h⟩ := HLPrimePacket.choose m hp hu
  have a : Available (protectedAt T) :=
    ⟨y,f,h.min.marks,h.min.escapes,h.priority,h.joint⟩
  obtain ⟨x,e,b,c,d⟩ := compared s a (fun h k =>
    preserve h (k T (by simp [tests,m])) (k (spectral (-2)) List.mem_cons_self))
  exact ⟨x,e,⟨b,c.1,c.2⟩,d⟩

theorem joint_at (m : T ∈ L) (g : G ∈ tests L) {n : ℕ}
    (hp : 0<n) (hu : HasUnboundedOrbit n) :
    ∃ x e, Preferred T L x e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
        (T.holds e → T.holds f) →
        (HLScopeRange.Light (-2) e → HLScopeRange.Light (-2) f) →
        G.holds f → G.holds e := by
  have s : [G] ⊆ tests L := by simpa using g
  obtain ⟨x,e,h,w⟩ := preferred m s hp hu
  refine ⟨x,e,h,?_⟩
  intro y f hy u t z v
  exact w (P := []) (G := G) (Q := []) rfl hy u
    (preserve ⟨h.priority,h.joint⟩ t z) (fun _ a => by simp at a) v

#print axioms available
#print axioms prior
#print axioms retain
#print axioms gain
#print axioms compared
#print axioms preserve
#print axioms preferred
#print axioms joint_at

end CollatzConjecture.HLRestartGuardPreferred
