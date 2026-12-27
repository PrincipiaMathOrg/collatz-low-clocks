import Collatz.Community.Ledger.TriplingChargedClassRank

/-! A fixed word or fork that separately avoids two lists of charged classes avoids
their union. When changing a cover, only the newly excluded classes need to be
rechecked on unchanged leaves. Replacement leaves are checked against the full list. -/
namespace CollatzConjecture.TriplingCombinedGateClasses
open TriplingAffineRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem step_join {p q : Form → Bool} {x u v : Form} {o : ℕ}
    (hp : stepForm p x o=some u) (hq : stepForm q x o=some v) :
    u=v ∧ stepForm (fun z => p z && q z) x o=some u := by
  rcases o with _|_|_|_|_|_|o <;> simp only [stepForm] at hp hq ⊢
  all_goals (try split_ifs at *) <;> simp_all

private theorem word_join {p q : Form → Bool} {x u v : Form} {w : List ℕ}
    (hp : follow p x w=some u) (hq : follow q x w=some v) :
    u=v ∧ follow (fun z => p z && q z) x w=some u := by
  induction w generalizing x with
  | nil => simp_all [follow]
  | cons o t ih =>
    cases h₁ : stepForm p x o with
    | none => simp [follow,h₁] at hp
    | some i =>
      cases h₂ : stepForm q x o with
      | none => simp [follow,h₂] at hq
      | some j =>
        obtain ⟨rfl,h⟩ := step_join h₁ h₂
        simp only [follow,h₁,h₂,Option.bind_some] at hp hq
        simpa only [follow,h,Option.bind_some] using ih hp hq

private theorem pay_join (a b : List (ℕ×ℕ)) (A S : ℕ) :
    pay (a++b) A S = fun z => pay a A S z && pay b A S z := by
  funext z
  simp only [pay,permit,List.all_append]
  cases a.all (fun c => TriplingIntervalChargedExcept.avoids z c.1 c.2) <;>
    cases b.all (fun c => TriplingIntervalChargedExcept.avoids z c.1 c.2) <;>
    cases small A S 1 z <;> decide

private theorem end_join {p q : Form → Bool} {x : Form} {w : List ℕ} {A S den : ℕ}
    (hp : finish A S den (follow p x w)=true) (hq : finish A S den (follow q x w)=true) :
    finish A S den (follow (fun z => p z && q z) x w)=true := by
  cases h₁ : follow p x w with
  | none => simp [h₁,finish] at hp
  | some i =>
    cases h₂ : follow q x w with
    | none => simp [h₂,finish] at hq
    | some j => rwa [(word_join h₁ h₂).2,←h₁]

theorem safe_append {a b : List (ℕ×ℕ)} {F den : ℕ} (t : NCover) {x s : ℕ}
    (ha : gSafe a F den t x s=true) (hb : gSafe b F den t x s=true) :
    gSafe (a++b) F den t x s=true := by
  induction t generalizing x s with
  | word w =>
    simp only [gSafe,gPlain,pay_join] at *
    exact end_join ha hb
  | fork p l r =>
    simp only [gSafe,gFork,pay_join] at *
    cases f : follow (pay a (F*x) (F*s)) (x,s) p with
    | none => simp [f] at ha
    | some i =>
      cases g : follow (pay b (F*x) (F*s)) (x,s) p with
      | none => simp [g] at hb
      | some j =>
        obtain ⟨rfl,h⟩ := word_join f g
        simp only [f,g,h,Bool.and_eq_true] at ha hb ⊢
        exact ⟨⟨ha.1.1,end_join ha.1.2 hb.1.2⟩,end_join ha.2 hb.2⟩
  | two l r lh rh =>
    simp only [gSafe,Bool.and_eq_true] at *
    exact ⟨lh ha.1 hb.1,rh ha.2 hb.2⟩
  | three l m r lh mh rh =>
    simp only [gSafe,Bool.and_eq_true] at *
    exact ⟨⟨lh ha.1.1 hb.1.1,mh ha.1.2 hb.1.2⟩,rh ha.2 hb.2⟩

/-- Install whole replacement subtrees at selected leaves of an existing cover. -/
def amend (replace : ℕ → ℕ → Option NCover) : NCover → ℕ → ℕ → NCover
  | .word w,x,s => (replace x s).getD (.word w)
  | .fork p l r,x,s => (replace x s).getD (.fork p l r)
  | .two l r,x,s => .two (amend replace l x (2*s)) (amend replace r (x+s) (2*s))
  | .three l m r,x,s => .three (amend replace l x (3*s)) (amend replace m (x+s) (3*s))
      (amend replace r (x+2*s) (3*s))

private def checkLeaf (old extra : List (ℕ×ℕ)) (replace : ℕ → ℕ → Option NCover)
    (F den : ℕ) (t : NCover) (x s : ℕ) : Bool :=
  match replace x s with
  | none => gSafe extra F den t x s
  | some u => gSafe (extra++old) F den u x s

/-- Check replacements against all classes, and the unchanged leaves against only
the additional classes. All comparisons use the budget of the original input. -/
def checkAmend (old extra : List (ℕ×ℕ)) (replace : ℕ → ℕ → Option NCover)
    (F den : ℕ) : NCover → ℕ → ℕ → Bool
  | .word w,x,s => checkLeaf old extra replace F den (.word w) x s
  | .fork p l r,x,s => checkLeaf old extra replace F den (.fork p l r) x s
  | .two l r,x,s => checkAmend old extra replace F den l x (2*s) &&
      checkAmend old extra replace F den r (x+s) (2*s)
  | .three l m r,x,s => checkAmend old extra replace F den l x (3*s) &&
      checkAmend old extra replace F den m (x+s) (3*s) &&
      checkAmend old extra replace F den r (x+2*s) (3*s)

private theorem leaf_sound {old extra : List (ℕ×ℕ)} {replace : ℕ → ℕ → Option NCover}
    {F den x s : ℕ} {t : NCover} (prior : gSafe old F den t x s=true)
    (checked : checkLeaf old extra replace F den t x s=true) :
    gSafe (extra++old) F den ((replace x s).getD t) x s=true := by
  cases h : replace x s with
  | none =>
    simpa only [h,Option.getD_none] using
      (safe_append t (by simpa only [checkLeaf,h] using checked) prior :
        gSafe (extra++old) F den t x s=true)
  | some u => simpa only [h,Option.getD_some] using
      (show gSafe (extra++old) F den u x s=true by simpa only [checkLeaf,h] using checked)

/-- Transfer an accepted cover after adding any finite list of banned classes. -/
theorem amend_sound {old extra : List (ℕ×ℕ)} {replace : ℕ → ℕ → Option NCover}
    {F den x s : ℕ} (t : NCover) (prior : gSafe old F den t x s=true)
    (checked : checkAmend old extra replace F den t x s=true) :
    gSafe (extra++old) F den (amend replace t x s) x s=true := by
  induction t generalizing x s with
  | word w => exact leaf_sound prior checked
  | fork p l r => exact leaf_sound prior checked
  | two l r hl hr =>
    simp only [gSafe,checkAmend,amend,Bool.and_eq_true] at *
    exact ⟨hl prior.1 checked.1,hr prior.2 checked.2⟩
  | three l m r hl hm hr =>
    simp only [gSafe,checkAmend,amend,Bool.and_eq_true] at *
    exact ⟨⟨hl prior.1.1 checked.1.1,hm prior.1.2 checked.1.2⟩,hr prior.2 checked.2⟩

#print axioms amend_sound
#print axioms safe_append
end CollatzConjecture.TriplingCombinedGateClasses
