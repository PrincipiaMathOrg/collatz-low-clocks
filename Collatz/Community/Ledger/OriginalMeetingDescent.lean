import Collatz.Community.Ledger.OriginalParentReturnWords
import Collatz.Ledger.WeightedTriplingClosure

/-!
# Descent by ordinary returns of the original pair

Both forward clocks may vary independently, and the arms may exchange places.
The induction order is the ordinary size of a positive parent congruent to one
modulo nine. The terminal pair at parent one is `(1,8)`.
-/
namespace CollatzConjecture.OriginalMeetingDescent

open Function OriginalParentReturnWords
open private meet_symm from Collatz.Community.Ledger.OriginalParentReturnWords

abbrev upper (B : ℕ) := 9*B-1

def Admitted (B : ℕ) := 0<B ∧ B%9=1

/-- Each arm follows its own ordinary forward orbit to its assigned endpoint. -/
def Return (B C : ℕ) : Prop := ∃ i j : ℕ, ∃ rev : Bool,
  (shortcutStep^[i] B,shortcutStep^[j] (upper B))=orient rev C (upper C)

def Irreducible (B : ℕ) := ∀ c, Admitted c → c<B → ¬Return B c

private theorem advance (x y a b : ℕ) :
    Meet x y ↔ Meet (shortcutStep^[a] x) (shortcutStep^[b] y) := by
  constructor
  · rintro ⟨i,j,eq⟩
    have align (i a b x : ℕ) : shortcutStep^[b+i] (shortcutStep^[a] x)=
        shortcutStep^[a+b] (shortcutStep^[i] x) := by
      rw [←iterate_add_apply,←iterate_add_apply,show b+i+a=a+b+i by omega]
    exact ⟨b+i,a+j,by rw [align i a b x,align j b a y,Nat.add_comm b a,eq]⟩
  · rintro ⟨i,j,eq⟩
    exact ⟨i+a,j+b,by simpa only [iterate_add_apply] using eq⟩

theorem Return.meeting_iff {B C : ℕ} (r : Return B C) :
    Meet B (upper B) ↔ Meet C (upper C) := by
  obtain ⟨i,j,rev,e⟩ := r
  apply (advance B (upper B) i j).trans
  cases rev <;> simp only [orient,Prod.mk.injEq] at e <;> rw [e.1,e.2]
  exact meet_symm _ _

/-- Each certified dyadic word supplies a genuine ordinary return. -/
theorem of_word (w : ReturnWord) (t : ℕ) : Return (w.parent t) (w.child t) :=
  ⟨w.clock,w.clock,w.reversed,w.endpoints t⟩

theorem reducible_of_word (w : ReturnWord) (t : ℕ) : ¬Irreducible (w.parent t) :=
  fun stop => stop (w.child t) (w.child_phase t) (w.smaller t) (of_word w t)

theorem Return.refl (B : ℕ) : Return B B := ⟨0,0,false,rfl⟩

theorem Return.trans {B C D : ℕ} (r : Return B C) (s : Return C D) : Return B D := by
  obtain ⟨i,j,f,e⟩ := r
  obtain ⟨k,l,g,h⟩ := s
  have join {a b x y z : ℕ} (hx : shortcutStep^[a] x=y) (hy : shortcutStep^[b] y=z) :
      shortcutStep^[b+a] x=z := by rw [iterate_add_apply,hx,hy]
  cases f <;> cases g <;> simp only [orient,Prod.mk.injEq] at e h
  · exact ⟨k+i,l+j,false,Prod.ext (join e.1 h.1) (join e.2 h.2)⟩
  · exact ⟨k+i,l+j,true,Prod.ext (join e.1 h.1) (join e.2 h.2)⟩
  · exact ⟨l+i,k+j,true,Prod.ext (join e.1 h.2) (join e.2 h.1)⟩
  · exact ⟨l+i,k+j,false,Prod.ext (join e.1 h.2) (join e.2 h.1)⟩

/-- Every admitted parent has a pair of ordinary paths to an irreducible pair. -/
theorem terminal (B : ℕ) (adm : Admitted B) :
    ∃ C≤B, Admitted C ∧ Irreducible C ∧ Return B C := by
  classical
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases stop : Irreducible B
    · exact ⟨B,le_rfl,adm,stop,.refl B⟩
    · unfold Irreducible at stop
      push Not at stop
      obtain ⟨c,ac,lt,first⟩ := stop
      obtain ⟨C,cap,last,irr,tail⟩ := ih c lt ac
      exact ⟨C,cap.trans lt.le,last,irr,first.trans tail⟩

theorem all_iff_irreducible :
    (∀ B, Admitted B → Meet B (upper B)) ↔
      ∀ B, Admitted B → Irreducible B → Meet B (upper B) := by
  refine ⟨fun h B a _ => h B a,?_⟩
  intro h B adm
  obtain ⟨C,_,ac,last,r⟩ := terminal B adm
  exact r.meeting_iff.mpr (h C ac last)

/-- A failed meeting forces a least failed admitted parent, which cannot return
in either orientation to any strictly smaller admitted pair. -/
theorem least_failure {A : ℕ} (adm : Admitted A) (bad : ¬Meet A (upper A)) :
    ∃ B≤A, Admitted B ∧ ¬Meet B (upper B) ∧ Irreducible B ∧
      ∀ c, Admitted c → c<B → Meet c (upper c) := by
  classical
  have existsBad : ∃ B, Admitted B ∧ ¬Meet B (upper B) := ⟨A,adm,bad⟩
  let B := Nat.find existsBad
  obtain ⟨ac,miss⟩ := Nat.find_spec existsBad
  have earlier (c : ℕ) (ca : Admitted c) (lt : c<B) : Meet c (upper c) := by
    by_contra no
    exact Nat.find_min existsBad lt ⟨ca,no⟩
  exact ⟨B,Nat.find_min' existsBad ⟨adm,bad⟩,ac,miss,
    fun c ca lt r => miss (r.meeting_iff.mpr (earlier c ca lt)),earlier⟩

private theorem reach_iter (i x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply]
    apply Iff.trans _ (ih (shortcutStep x))
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm

private theorem reach_iff_of_meet {x y : ℕ} (h : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨i,j,e⟩ := h
  exact (reach_iter i x).trans (e ▸ (reach_iter j y).symm)

/-- The project's weighted tripling theorem consumes the comparison at every
admitted pair. The converse uses the common endpoint one. -/
theorem collatz_iff_meet :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ B, Admitted B → Meet B (upper B) := by
  constructor
  · intro h B a
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut B).mp (h B a.1)
    have pos : 0<upper B := by have := a.1; unfold upper;omega
    obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut (upper B)).mp (h _ pos)
    exact ⟨i,j,hi.trans hj.symm⟩
  · intro h
    exact collatz_of_shallow_weighted_tripling (fun B pos phase _ _ => reach_iff_of_meet (h B ⟨pos,phase⟩))

theorem collatz_iff_irreducible :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ B, Admitted B → Irreducible B → Meet B (upper B) :=
  collatz_iff_meet.trans all_iff_irreducible

/-- Eight is the only external predecessor of the shortcut states one, two,
and four. Every orbit entering that set from outside first passes eight. -/
private theorem hits_eight {x : ℕ} (outside : 4<x) (good : ReachesOne x) :
    ∃ j : ℕ, shortcutStep^[j] x=8 := by
  obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut x).mp good
  have step (z : ℕ) (inside : shortcutStep z=1 ∨ shortcutStep z=2 ∨ shortcutStep z=4) :
      z=1 ∨ z=2 ∨ z=4 ∨ z=8 := by
    simp only [shortcutStep,Nat.even_iff] at inside
    split at inside <;> omega
  have visit (i z : ℕ) (endpt : shortcutStep^[i] z=1) :
      (z=1 ∨ z=2 ∨ z=4) ∨ ∃ j : ℕ, shortcutStep^[j] z=8 := by
    induction i generalizing z with
    | zero => exact Or.inl (Or.inl endpt)
    | succ i ih =>
      rw [iterate_succ_apply] at endpt
      rcases ih (shortcutStep z) endpt with small|⟨j,eq⟩
      · rcases step z small with h|h|h|h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr h))
        · exact .inr ⟨0,h⟩
      · exact .inr ⟨j+1,(iterate_succ_apply shortcutStep j z).trans eq⟩
  exact (visit i x hi).resolve_left (by omega)

private theorem base_meeting : Meet 1 (upper 1) := ⟨0,3,by decide⟩

/-- A return to the particular admitted base detects convergence of both
actual arms. Converging parents always have a straight return to that base. -/
theorem return_one_iff {B : ℕ} (pos : 0<B) :
    Return B 1 ↔ ReachesOne B ∧ ReachesOne (upper B) := by
  constructor
  · rintro ⟨i,j,rev,eq⟩
    have one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
    have eight : ReachesOne (upper 1) := (reachesOne_iff_shortcut _).mpr ⟨3,by decide⟩
    apply And.intro ((reach_iter i B).mpr ?_) ((reach_iter j (upper B)).mpr ?_) <;>
      cases rev <;> simp only [orient,Prod.mk.injEq] at eq <;>
      first | exact eq.1 ▸ one | exact eq.1 ▸ eight | exact eq.2 ▸ one | exact eq.2 ▸ eight
  · rintro ⟨low,high⟩
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut B).mp low
    obtain ⟨j,hj⟩ := hits_eight (x:=upper B) (by unfold upper;omega) high
    exact ⟨i,j,false,Prod.ext hi hj⟩

/-- Requiring target one at every admitted parent is equivalent to convergence. -/
theorem collatz_iff_return_one :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ B, Admitted B → Return B 1 := by
  constructor
  · intro h B a
    have up : 0<upper B := by have := a.1;unfold upper;omega
    exact (return_one_iff a.1).mpr ⟨h B a.1,h _ up⟩
  · intro h
    exact collatz_iff_meet.mpr (fun B a => (h B a).meeting_iff.mpr base_meeting)

/-- Existence of a strict ordinary return for every nonbase admitted parent is
equivalent to Collatz. Universal convergence would even supply target one. -/
theorem collatz_iff_smaller_return :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ B, Admitted B → 1<B → ∃ C<B, Admitted C ∧ Return B C := by
  constructor
  · intro h B a big
    exact ⟨1,big,by unfold Admitted;decide,collatz_iff_return_one.mp h B a⟩
  · intro h
    apply collatz_iff_irreducible.mpr
    intro B a irr
    by_cases base : B=1
    · exact base ▸ base_meeting
    · have big : 1<B := by have := a.1;omega
      obtain ⟨C,lt,ca,r⟩ := h B a big
      exact (irr C ca lt r).elim

#print axioms terminal
#print axioms least_failure
#print axioms collatz_iff_irreducible
#print axioms return_one_iff
#print axioms collatz_iff_smaller_return
end CollatzConjecture.OriginalMeetingDescent
