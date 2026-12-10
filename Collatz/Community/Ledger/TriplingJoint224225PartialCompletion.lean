import Collatz.Community.Ledger.TriplingJoint224225Seven

namespace CollatzConjecture.TriplingJoint224225PartialCompletion
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- A closed node can contain any certified `NCover`, including a whole original group. -/
inductive PartialCover where
  | hole
  | known (tree : NCover)
  | two (left right : PartialCover)
  | three (left middle right : PartialCover)

abbrev Coord := ℕ × ℕ

def missing : PartialCover → ℕ → ℕ → List Coord
  | .hole, a, s => [(a,s)]
  | .known _, _, _ => []
  | .two l r, a, s => missing l a (2*s) ++ missing r (a+s) (2*s)
  | .three l m r, a, s => (missing l a (3*s) ++ missing m (a+s) (3*s)) ++ missing r (a+2*s) (3*s)

def test (marks : List Coord) (F den : ℕ) (atHole : Coord → Bool) : PartialCover → ℕ → ℕ → Bool
  | .hole, a, s => atHole (a,s)
  | .known t, a, s => gSafe marks F den t a s
  | .two l r, a, s => test marks F den atHole l a (2*s) && test marks F den atHole r (a+s) (2*s)
  | .three l m r, a, s => test marks F den atHole l a (3*s) && test marks F den atHole m (a+s) (3*s) &&
      test marks F den atHole r (a+2*s) (3*s)

abbrev checkedKnown (marks : List Coord) (F den : ℕ) := test marks F den (fun _ => true)

/-- The known check is reusable. The second test touches only the explicit list of holes. -/
theorem test_spec (marks : List Coord) (F den : ℕ) (f : Coord → Bool) (t : PartialCover) (a s : ℕ) :
    test marks F den f t a s = true ↔
      checkedKnown marks F den t a s = true ∧ (missing t a s).all f = true := by
  unfold checkedKnown
  induction t generalizing a s with
  | hole => simp [test,missing]
  | known u => simp [test,missing]
  | two l r il ir =>
    simp only [test,missing,List.all_append,Bool.and_eq_true,il,ir]
    tauto
  | three l m r il im ir =>
    simp only [test,missing,List.all_append,Bool.and_eq_true,il,im,ir]
    tauto

def fill (get : Coord → NCover) : PartialCover → ℕ → ℕ → NCover
  | .hole, a, s => get (a,s)
  | .known t, _, _ => t
  | .two l r, a, s => .two (fill get l a (2*s)) (fill get r (a+s) (2*s))
  | .three l m r, a, s => .three (fill get l a (3*s)) (fill get m (a+s) (3*s)) (fill get r (a+2*s) (3*s))

private theorem fill_test (marks : List Coord) (F den : ℕ) (get : Coord → NCover) (t : PartialCover) (a s : ℕ) :
    gSafe marks F den (fill get t a s) a s =
      test marks F den (fun c => gSafe marks F den (get c) c.1 c.2) t a s := by
  induction t generalizing a s with
  | hole => rfl
  | known u => rfl
  | two l r il ir => simp only [fill,gSafe,test,il,ir]
  | three l m r il im ir => simp only [fill,gSafe,test,il,im,ir]

theorem fill_checked {marks : List Coord} {F den a s : ℕ} (t : PartialCover) (get : Coord → NCover)
    (known : checkedKnown marks F den t a s = true)
    (repairs : ∀ c ∈ missing t a s, gSafe marks F den (get c) c.1 c.2 = true) :
    gSafe marks F den (fill get t a s) a s = true := by
  rw [fill_test]
  exact (test_spec _ _ _ _ _ _ _).2 ⟨known, List.all_eq_true.mpr repairs⟩

/-- Replace an old hole by a new partial tree to record a partial repair. -/
def graft (replace : Coord → PartialCover) : PartialCover → ℕ → ℕ → PartialCover
  | .hole, a, s => replace (a,s)
  | .known t, _, _ => .known t
  | .two l r, a, s => .two (graft replace l a (2*s)) (graft replace r (a+s) (2*s))
  | .three l m r, a, s => .three (graft replace l a (3*s)) (graft replace m (a+s) (3*s)) (graft replace r (a+2*s) (3*s))

private theorem test_graft (marks : List Coord) (F den : ℕ) (atHole : Coord → Bool)
    (replace : Coord → PartialCover) (t : PartialCover) (a s : ℕ) :
    test marks F den atHole (graft replace t a s) a s =
      test marks F den (fun c => test marks F den atHole (replace c) c.1 c.2) t a s := by
  induction t generalizing a s with
  | hole => rfl
  | known u => rfl
  | two l r il ir => simp only [graft,test,il,ir]
  | three l m r il im ir => simp only [graft,test,il,im,ir]

theorem graft_checked {marks : List Coord} {F den a s : ℕ} (t : PartialCover) (replace : Coord → PartialCover)
    (known : checkedKnown marks F den t a s = true)
    (new : ∀ c ∈ missing t a s, checkedKnown marks F den (replace c) c.1 c.2 = true) :
    checkedKnown marks F den (graft replace t a s) a s = true := by
  unfold checkedKnown
  rw [test_graft]
  exact (test_spec _ _ _ _ _ _ _).2 ⟨known, List.all_eq_true.mpr new⟩

theorem missing_graft (replace : Coord → PartialCover) (t : PartialCover) (a s : ℕ) :
    missing (graft replace t a s) a s =
      (missing t a s).flatMap (fun c => missing (replace c) c.1 c.2) := by
  induction t generalizing a s with
  | hole => simp [graft,missing]
  | known u => rfl
  | two l r il ir => simp only [graft,missing,List.flatMap_append,il,ir]
  | three l m r il im ir => simp only [graft,missing,List.flatMap_append,il,im,ir]

def Obligation (marks : List Coord) (F den : ℕ) (c : Coord) : Prop :=
  ∃ t : NCover, gSafe marks F den t c.1 c.2 = true

theorem complete {marks : List Coord} {F den a s : ℕ} (t : PartialCover)
    (known : checkedKnown marks F den t a s = true)
    (repairs : ∀ c ∈ missing t a s, Obligation marks F den c) :
    Obligation marks F den (a,s) := by
  classical
  let get : Coord → NCover := fun c => if hc : c ∈ missing t a s then (repairs c hc).choose else .word []
  refine ⟨fill get t a s, fill_checked t get known ?_⟩
  intro c hc
  simpa [get,hc] using (repairs c hc).choose_spec

abbrev SevenObligation := Obligation TriplingJoint224225Seven.marks 38 38

theorem certified (t : PartialCover) (known : checkedKnown TriplingJoint224225Seven.marks 38 38 t 2 1 = true)
    (repairs : ∀ c ∈ missing t 2 1, SevenObligation c) : TriplingJoint224225Seven.Certified :=
  complete t known repairs

theorem original_parent_interval (t : PartialCover)
    (known : checkedKnown TriplingJoint224225Seven.marks 38 38 t 2 1 = true)
    (repairs : ∀ c ∈ missing t 2 1, SevenObligation c)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B)
    (pos : 0<n) (budget : 38*n<TriplingJoint224225Seven.rank B) : P n ↔ P 1 := by
  obtain ⟨u,hu⟩ := certified t known repairs
  exact interval_of hu hp (prices TriplingJoint224225Seven.marks) below pos budget

/-- The third branch of the actual licensed endpoint example. -/
def endpointContext : PartialCover := .three
    (.known (.word (digits "OODDDDIDIIIIDDIRHOOOHOHH")))
    (.known (.fork (digits "") (digits "") (digits "OODDDDIDIDIIIDIDROOHOOHHHOOHHHH"))) .hole

def endpointRepair : NCover := (.two (.word (digits "ODGOHHOOOHHOHOHHHOH")) (.two (.two (.word (digits "ODGOHHOOOHHOHOHHHOOHH")) (.two (.two (.two (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHOHH")) (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHOHHOHHOHOHOH"))) (.word (digits "ODGOHHOOOHHOHOHHHOOHOHH"))) (.two (.two (.two (.two (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHI")) (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHI"))) (.two (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHI")) (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHOOHH")))) (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHOH"))) (.word (digits "OOOOHOOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHH"))))) (.two (.two (.two (.word (digits "OOOOHOOOOOOHHOOOOIIIIIDIIIIDGOHHOHHOHHOOIIDDIDDIIDIIGHOHOOOHHHHHHII")) (.word (digits "OOOOHOOOOOOHHOOOOIIIIIDIIIIDGOHHOHHOHHOOIIDDIDDIIDIIGHOHOOOHHHHHHII"))) (.two (.word (digits "OOOOHOOOOOOHHOOOOIIIIIDIIIIDGOHHOHHOHHOOIIDDIDDIIDIIGHOHOOOHHHHHHII")) (.word (digits "OOOOHOOOOOOHHOOOOIIIIIDIIIIDGOHHOHHOHHOOIIDDIDDIIDIIGHOHOOOHHHHHHIOOHH")))) (.word (digits "OOOOHOOOOOOHHOOOOIIIIIDIIIIDGOHHOHHOHHOOIIDDIDDIIDIIGHOHOOOHHHHHHH")))))

theorem endpoint_known :
    checkedKnown TriplingJoint224225Seven.marks 38 38 endpointContext 26254575 71663616 = true := by
  decide +kernel

theorem endpoint_missing : missing endpointContext 26254575 71663616 = [(169581807,214990848)] := by
  decide +kernel

theorem endpoint_repair_checked :
    gSafe TriplingJoint224225Seven.marks 38 38 endpointRepair 169581807 214990848 = true := by
  decide +kernel

theorem endpoint_completed :
    gSafe TriplingJoint224225Seven.marks 38 38 (fill (fun _ => endpointRepair) endpointContext 26254575 71663616)
      26254575 71663616 = true := by
  apply fill_checked endpointContext (fun _ => endpointRepair) endpoint_known
  intro c hc
  rw [endpoint_missing, List.mem_singleton] at hc
  subst c
  exact endpoint_repair_checked

#print axioms test_spec
#print axioms fill_checked
#print axioms graft_checked
#print axioms missing_graft
#print axioms complete
#print axioms certified
#print axioms original_parent_interval
#print axioms endpoint_known
#print axioms endpoint_missing
#print axioms endpoint_repair_checked
#print axioms endpoint_completed
end CollatzConjecture.TriplingJoint224225PartialCompletion
