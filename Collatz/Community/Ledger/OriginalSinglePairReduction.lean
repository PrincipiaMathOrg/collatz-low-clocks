import Collatz.Community.Ledger.OriginalParentReturnChains

/-!
# What one smaller comparison can prove about the original pair

An invariant label is constant on each ordinary forward orbit. If agreement
at one pair forces agreement at another for every invariant label, either the
second pair already meets, or both of its arms meet the respective arms of
the first pair, possibly in the opposite order. All meetings use independent
ordinary clocks. This is a necessary as well as sufficient criterion.
-/
namespace CollatzConjecture.OriginalSinglePairReduction

open Function OriginalParentReturnWords

abbrev Invariant (P : ℕ→Prop) := ∀ n, P n ↔ P (shortcutStep n)
abbrev upper (B : ℕ) := 9*B-1
abbrev Q (P : ℕ→Prop) (B : ℕ) := P B ↔ P (upper B)

def Coupled (B C : ℕ) : Prop :=
  (Meet B C ∧ Meet (upper B) (upper C)) ∨ (Meet B (upper C) ∧ Meet (upper B) C)

def FromOne (B C : ℕ) : Prop := ∀ P : ℕ→Prop, Invariant P → Q P C → Q P B

private theorem refl (x : ℕ) : Meet x x := ⟨0,0,rfl⟩

private theorem sym {x y : ℕ} (h : Meet x y) : Meet y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

private theorem trans {x y z : ℕ} (h : Meet x y) (k : Meet y z) : Meet x z := by
  obtain ⟨i,j,a⟩ := h
  obtain ⟨p,q,b⟩ := k
  refine ⟨p+i,j+q,?_⟩
  calc shortcutStep^[p+i] x = shortcutStep^[p] (shortcutStep^[j] y) := by rw [iterate_add_apply,a]
       _ = shortcutStep^[j] (shortcutStep^[p] y) := by rw [←iterate_add_apply, Nat.add_comm p j, iterate_add_apply]
       _ = shortcutStep^[j+q] z := by rw [iterate_add_apply,b]

private theorem component (x : ℕ) : Invariant (Meet x) := by
  intro n
  have next : Meet n (shortcutStep n) := ⟨1,0,rfl⟩
  exact ⟨fun h => trans h next,fun h => trans h (sym next)⟩

private theorem of_meet {P : ℕ→Prop} (hp : Invariant P) {x y : ℕ} (h : Meet x y) : P x ↔ P y := by
  have along (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
    induction j generalizing n with
    | zero => rfl
    | succ j ih => exact (hp n).trans (ih (shortcutStep n))
  obtain ⟨i,j,e⟩ := h
  exact (along i x).trans (e ▸ (along j y).symm)

theorem Coupled.agreement {B C : ℕ} (h : Coupled B C) {P : ℕ→Prop} (hp : Invariant P) :
    Q P B ↔ Q P C := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact iff_congr (of_meet hp l) (of_meet hp r)
  · exact (iff_congr (of_meet hp l) (of_meet hp r)).trans iff_comm

/-- If one child gate suffices and the parent arms are distinct components,
each parent component must contain one of the two child arms. -/
private theorem touches {x y c d : ℕ}
    (useChild : ∀ P : ℕ→Prop, Invariant P → (P c ↔ P d) → (P x ↔ P y))
    (distinct : ¬Meet x y) : Meet x c ∨ Meet x d := by
  by_contra missing
  have absent : Meet x c ↔ Meet x d :=
    ⟨fun h => False.elim (missing (.inl h)),fun h => False.elim (missing (.inr h))⟩
  exact distinct ((useChild (Meet x) (component x) absent).mp (refl x))

/-- A genuine one-child induction using only ordinary label invariance is
equivalent to a direct meeting or to two ordinary meetings linking the arms. -/
theorem one_child_iff (B C : ℕ) : FromOne B C ↔ Meet B (upper B) ∨ Coupled B C := by
  constructor
  · intro h
    by_cases joined : Meet B (upper B)
    · exact Or.inl joined
    have lo := touches h joined
    have hi := touches (c:=C) (d:=upper C) (x:=upper B) (y:=B)
      (fun P hp eq => (h P hp eq).symm) (fun m => joined (sym m))
    right
    rcases lo with l|l <;> rcases hi with r|r
    · exact (joined (trans l (sym r))).elim
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨l,r⟩
    · exact (joined (trans l (sym r))).elim
  · rintro (m|c) P hp q
    · exact of_meet hp m
    · exact (c.agreement hp).mpr q

theorem Coupled.meeting {B C : ℕ} (h : Coupled B C) : Meet B (upper B) ↔ Meet C (upper C) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨fun m => trans (sym l) (trans m r),fun m => trans l (trans m (sym r))⟩
  · exact ⟨fun m => trans (sym r) (trans (sym m) l),fun m => trans l (trans (sym m) (sym r))⟩

theorem Coupled.symm {B C : ℕ} (h : Coupled B C) : Coupled C B := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨sym l,sym r⟩
  · exact Or.inr ⟨sym r,sym l⟩

theorem Coupled.trans {A B C : ℕ} (h : Coupled A B) (k : Coupled B C) : Coupled A C := by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl ⟨OriginalSinglePairReduction.trans l p,OriginalSinglePairReduction.trans r q⟩
  · exact Or.inr ⟨OriginalSinglePairReduction.trans l p,OriginalSinglePairReduction.trans r q⟩
  · exact Or.inr ⟨OriginalSinglePairReduction.trans l q,OriginalSinglePairReduction.trans r p⟩
  · exact Or.inl ⟨OriginalSinglePairReduction.trans l q,OriginalSinglePairReduction.trans r p⟩

/-- All successful one-child reductions of a pair with distinct arms lead
to a single unordered pair of ordinary components. -/
theorem children_coupled {B C D : ℕ} (apart : ¬Meet B (upper B))
    (c : FromOne B C) (d : FromOne B D) : Coupled C D :=
  (((one_child_iff B C).mp c).resolve_left apart).symm.trans
    (((one_child_iff B D).mp d).resolve_left apart)

/-- A finite itinerary transports the two actual components individually. -/
theorem run_coupled {ws B C} (h : OriginalParentReturnChains.Run ws B C) : Coupled B C := by
  induction h with
  | nil C => exact Or.inl ⟨refl _,refl _⟩
  | cons w t _ ih =>
    apply Coupled.trans _ ih
    have e := w.endpoints t
    cases b : w.reversed <;> simp only [b,orient,Prod.mk.injEq] at e
    · exact Or.inl ⟨⟨w.clock,0,e.1⟩,⟨w.clock,0,e.2⟩⟩
    · exact Or.inr ⟨⟨w.clock,0,e.1⟩,⟨w.clock,0,e.2⟩⟩

#print axioms one_child_iff
#print axioms children_coupled
#print axioms run_coupled
end CollatzConjecture.OriginalSinglePairReduction
