import Collatz.Community.Ledger.TriplingCombinedGateClasses

/-! A cover still certifies the same descent after removing gate exclusions. -/
namespace CollatzConjecture.TriplingCombinedGateClasses

open TriplingAffineRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem step_mono {p q : Form → Bool} (pq : ∀ z,p z=true → q z=true)
    {x y : Form} {c : ℕ} (h : stepForm p x c=some y) : stepForm q x c=some y := by
  rcases c with _|_|_|_|_|_|c <;> simp only [stepForm] at h ⊢
  all_goals (try split_ifs at *) <;> simp_all

private theorem follow_mono {p q : Form → Bool} (pq : ∀ z,p z=true → q z=true)
    {x y : Form} {w : List ℕ} (h : follow p x w=some y) : follow q x w=some y := by
  induction w generalizing x with
  | nil => simpa only [follow] using h
  | cons hd tl ih =>
    cases first : stepForm p x hd with
    | none => simp [follow,first] at h
    | some z =>
      simpa only [follow,step_mono pq first,Option.bind_some] using ih
        (by simpa only [follow,first,Option.bind_some] using h)

private theorem end_mono {p q : Form → Bool} (pq : ∀ z,p z=true → q z=true)
    {w : List ℕ} {x : Form} {a s den : ℕ} (h : finish a s den (follow p x w)=true) :
    finish a s den (follow q x w)=true := by
  cases e : follow p x w with
  | none => simp [e,finish] at h
  | some y => simpa only [follow_mono pq e] using (show finish a s den (some y)=true by simpa only [e] using h)

private theorem pay_mono {l k : List (ℕ×ℕ)} (sub : ∀ c∈l,c∈k) (a s : ℕ) :
    ∀ x,pay k a s x=true → pay l a s x=true := by
  intro x hx
  simp only [pay,permit,Bool.and_eq_true,List.all_eq_true] at hx ⊢
  exact ⟨fun c hc => hx.1 c (sub c hc),hx.2⟩

theorem safe_of_subset {l k : List (ℕ×ℕ)} (sub : ∀ c∈l,c∈k) {F den : ℕ}
    (t : NCover) {a s : ℕ} (h : gSafe k F den t a s=true) : gSafe l F den t a s=true := by
  induction t generalizing a s with
  | word w => exact end_mono (pay_mono sub _ _) h
  | fork p left right =>
    simp only [gSafe,gFork] at h ⊢
    cases e : follow (pay k (F*a) (F*s)) (a,s) p with
    | none => simp [e] at h
    | some y =>
      simp only [e,Bool.and_eq_true] at h
      simp only [follow_mono (pay_mono sub _ _) e,Bool.and_eq_true]
      exact ⟨⟨h.1.1,end_mono (pay_mono sub _ _) h.1.2⟩,end_mono (pay_mono sub _ _) h.2⟩
  | two _ _ hl hr =>
    simp only [gSafe,Bool.and_eq_true] at h ⊢
    exact ⟨hl h.1,hr h.2⟩
  | three _ _ _ hl hm hr =>
    simp only [gSafe,Bool.and_eq_true] at h ⊢
    exact ⟨⟨hl h.1.1,hm h.1.2⟩,hr h.2⟩

#print axioms safe_of_subset
end CollatzConjecture.TriplingCombinedGateClasses
