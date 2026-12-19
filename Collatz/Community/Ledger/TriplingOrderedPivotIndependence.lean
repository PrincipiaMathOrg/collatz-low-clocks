import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! A pivot edge is genuinely indispensable in the countably infinite forest.
Ordinary edges may be an arbitrary ambient relation; no decision procedure
or finiteness of its orbit quotient is assumed. -/
namespace CollatzConjecture.TriplingOrderedPivotIndependence
open Relation

variable {α : Type*}

def Link (O : α→α→Prop) (L U : ℕ→α) (allowed : ℕ→Prop) : α→α→Prop :=
  EqvGen (fun x y => O x y ∨ ∃i, allowed i ∧ x=L i ∧ y=U i)

def Prior (O : α→α→Prop) (L U : ℕ→α) (k : ℕ) := Link O L U (fun i => i<k)

def IsPivot (O : α→α→Prop) (L U : ℕ→α) (k : ℕ) := ¬Prior O L U k (L k) (U k)

private theorem monotone_links {O : α→α→Prop} {L U : ℕ→α} {A B : ℕ→Prop}
    (le : ∀i,A i→B i) : Link O L U A  ≤  Link O L U B := by
  apply EqvGen.mono
  intro x y edge
  rcases edge with old|⟨i,allow,ex,ey⟩
  · exact Or.inl old
  · exact Or.inr ⟨i,le i allow,ex,ey⟩

/-- Every equivalence-closure path uses finitely many indexed edges. -/
theorem finite_prefix {O : α→α→Prop} {L U : ℕ→α} {A : ℕ→Prop} {x y : α}
    (p : Link O L U A x y) : ∃n, Link O L U (fun i => A i ∧ i<n) x y := by
  induction p with
  | rel x y p =>
    rcases p with base|⟨i,allow,ex,ey⟩
    · exact ⟨0,.rel _ _ (.inl base)⟩
    · exact ⟨i+1,.rel _ _ (.inr ⟨i,⟨allow,Nat.lt_succ_self i⟩,ex,ey⟩)⟩
  | refl x => exact ⟨0,.refl x⟩
  | symm _ _ _ ih => obtain ⟨n,path⟩ := ih;exact ⟨n,.symm _ _ path⟩
  | trans x y z _ _ ih jh =>
    obtain ⟨n,left⟩ := ih
    obtain ⟨m,right⟩ := jh
    refine ⟨max n m,.trans x y z ?_ ?_⟩
    · exact monotone_links (fun i h => ⟨h.1,lt_of_lt_of_le h.2 (Nat.le_max_left n m)⟩) _ _ left
    · exact monotone_links (fun i h => ⟨h.1,lt_of_lt_of_le h.2 (Nat.le_max_right n m)⟩) _ _ right

def Merge (r : α→α→Prop) (l u x y : α) : Prop :=
  r x y ∨ ((r x l ∨ r x u) ∧ (r y l ∨ r y u))

theorem merge_equivalence {r : α→α→Prop} (eq : Equivalence r) (l u : α) : Equivalence (Merge r l u) := by
  have carry {x y : α} (same : r x y) (touch : r y l ∨ r y u) : r x l ∨ r x u :=
    touch.elim (fun h => Or.inl (eq.trans same h)) (fun h => Or.inr (eq.trans same h))
  constructor
  · intro x;exact Or.inl (eq.refl _)
  · intro x y h
    rcases h with same|⟨left,right⟩
    · exact Or.inl (eq.symm same)
    · exact Or.inr ⟨right,left⟩
  · intro x y z h1 h2
    rcases h1 with same|⟨left,_⟩
    · rcases h2 with others|⟨touch,right⟩
      · exact Or.inl (eq.trans same others)
      · exact Or.inr ⟨carry same touch,right⟩
    · rcases h2 with others|⟨_,right⟩
      · rename_i touch
        exact Or.inr ⟨left,carry (eq.symm others) touch⟩
      · exact Or.inr ⟨left,right⟩

private theorem merge_restrict {r f : α→α→Prop} {l u x y : α}
    (re : Equivalence r) (fe : Equivalence f) (sub : r  ≤  f)
    (distinct : ¬f l u) (old : f x y) (m : Merge r l u x y) : r x y := by
  rcases m with same|⟨(xl|xu),(yl|yu)⟩
  · exact same
  · exact re.trans xl (re.symm yl)
  · exact False.elim (distinct (fe.trans (fe.trans (fe.symm (sub _ _ xl)) old) (sub _ _ yu)))
  · exact False.elim (distinct (fe.trans (fe.trans (fe.symm (sub _ _ yl)) (fe.symm old)) (sub _ _ xu)))
  · exact re.trans xu (re.symm yu)

private theorem old_after_new {O : α→α→Prop} {L U : ℕ→α} {A : ℕ→Prop} {n : ℕ} {x y : α}
    (is_pivot : IsPivot O L U n) (old : Prior O L U n x y)
    (p : Link O L U (fun i => A i ∧ i<n+1) x y) : Link O L U (fun i => A i ∧ i<n) x y := by
  let r:=Link O L U (fun i => A i ∧ i<n)
  have re : Equivalence r := EqvGen.is_equivalence _
  let : IsEquiv α (Merge r (L n) (U n)) := (merge_equivalence re _ _).isEquiv
  apply merge_restrict re (EqvGen.is_equivalence _) (monotone_links (fun _ h => h.2)) is_pivot old
  apply EqvGen.eqvGen_le (r':=Merge r (L n) (U n)) _ x y p
  intro a b h
  rcases h with op|⟨i,⟨allowed,bound⟩,rfl,rfl⟩
  · exact Or.inl (.rel _ _ (Or.inl op))
  · by_cases same : i=n
    · subst i;exact Or.inr ⟨Or.inl (re.refl _),Or.inr (re.refl _)⟩
    · exact Or.inl (.rel _ _ (Or.inr ⟨i,⟨allowed,by omega⟩,rfl,rfl⟩))

/-- Removing one pivot disconnects its endpoints, even if every other pivot
at every past and future family index remains available. -/
theorem pivot_indispensable {O : α→α→Prop} {L U : ℕ→α} {k : ℕ} (piv : IsPivot O L U k) :
    ¬Link O L U (fun i => IsPivot O L U i ∧ i≠k) (L k) (U k) := by
  let keep:=fun i => IsPivot O L U i ∧ i≠k
  have no_path (n : ℕ) : ¬Link O L U (fun i => keep i ∧ i<n) (L k) (U k) := by
    induction n with
    | zero =>
      intro path
      exact piv (monotone_links (fun i h => by exact False.elim (Nat.not_lt_zero i h.2)) _ _ path)
    | succ n ih =>
      intro path
      by_cases early : n ≤ k
      · apply piv
        exact monotone_links (fun i h => by have ne:=h.1.2;omega) _ _ path
      have earlier : Prior O L U n (L k) (U k) := .rel _ _ (Or.inr ⟨k,by omega,rfl,rfl⟩)
      by_cases choice : IsPivot O L U n
      · exact ih (old_after_new choice earlier path)
      · apply ih
        apply monotone_links _ _ _ path
        intro i h
        refine ⟨h.1,?_⟩
        have ne : i≠n := fun eq => choice (eq ▸ h.1.1)
        omega
  intro path
  obtain ⟨n,p⟩ := finite_prefix path
  exact no_path n p

/-- An explicit predicate invariant on all ordinary edges and every other
pivot, with opposite truth values on the selected pivot's endpoints. -/
theorem separating_label {O : α→α→Prop} {L U : ℕ→α} {k : ℕ} (piv : IsPivot O L U k) :
    ∃P : α→Prop, (∀x y, O x y → (P x ↔ P y)) ∧
      (∀i, IsPivot O L U i → i≠k → (P (L i) ↔ P (U i))) ∧ P (L k) ∧ ¬P (U k) := by
  let A:=fun i => IsPivot O L U i ∧ i≠k
  let R:=Link O L U A
  have equiv : Equivalence R := EqvGen.is_equivalence _
  have stable {x y} (r : R x y) : R (L k) x↔R (L k) y :=
    ⟨fun h => equiv.trans h r,fun h => equiv.trans h (equiv.symm r)⟩
  exact ⟨R (L k),fun x y ord => stable (.rel x y (Or.inl ord)),fun i pi ne => stable
    (.rel _ _ (Or.inr ⟨i,⟨pi,ne⟩,rfl,rfl⟩)),equiv.refl _,pivot_indispensable piv⟩

#print axioms finite_prefix
#print axioms pivot_indispensable
#print axioms separating_label
end CollatzConjecture.TriplingOrderedPivotIndependence
