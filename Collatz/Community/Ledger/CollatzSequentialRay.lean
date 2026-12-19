import Collatz.Community.Ledger.CollatzCoefficientForms

namespace CollatzConjecture.CollatzSequentialRay

open CoefficientForms (Hits hits_step shortcut)

/-- The first coordinate is the index of the current unfinished buyer.
The second coordinate follows that buyer's ordinary orbit. -/
def state (B : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,B 0)
  | h+1 =>
    let s := state B h
    if shortcut s.2 = 1 then (s.1+1,B (s.1+1)) else (s.1,shortcut s.2)

def event (B : Nat → Nat) (h : Nat) : Prop := shortcut (state B h).2 = 1

private theorem paid_current (B : Nat → Nat) (h : Nat) :
    Hits (state B h).2 ↔ Hits (B (state B h).1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    by_cases hit : event B h
    · simp only [state, ite_eq_left (show shortcut (state B h).2 = 1 from hit)]
    · simp only [state, ite_eq_right (show shortcut (state B h).2 ≠ 1 from hit)]
      exact (hits_step _).symm.trans ih

/-- An index which the sequential computation passed has really reached 1. -/
theorem passed (B : Nat → Nat) (h i : Nat) (past : i < (state B h).1) : Hits (B i) := by
  induction h with
  | zero => simp [state] at past
  | succ h ih =>
    by_cases hit : event B h
    · simp only [state, ite_eq_left (show shortcut (state B h).2 = 1 from hit)] at past
      by_cases eq : i = (state B h).1
      · rw [eq]
        exact (paid_current B h).mp ((hits_step _).mpr (by rw [show shortcut (state B h).2=1 from hit]; exact .one))
      · exact ih (by omega)
    · simp only [state, ite_eq_right (show shortcut (state B h).2 ≠ 1 from hit)] at past
      exact ih past

private theorem monotone_step (B : Nat → Nat) (h : Nat) :
    (state B h).1 ≤ (state B (h+1)).1 := by
  by_cases hit : event B h
  · simp only [state, ite_eq_left (show shortcut (state B h).2 = 1 from hit)]
    omega
  · simp only [state, ite_eq_right (show shortcut (state B h).2 ≠ 1 from hit), Nat.le_refl]

private theorem monotone_later (B : Nat → Nat) (h d : Nat) :
    (state B h).1 ≤ (state B (h+d)).1 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (monotone_step B (h+d))

private theorem unfinished (B : Nat → Nat) (start : ∀ t, B t ≠ 1) (h : Nat) :
    (state B h).2 ≠ 1 := by
  cases h with
  | zero => exact start _
  | succ h =>
    by_cases hit : event B h
    · simpa only [state, ite_eq_left (show shortcut (state B h).2=1 from hit)] using start ((state B h).1+1)
    · simpa only [state, ite_eq_right (show shortcut (state B h).2≠1 from hit)] using (show shortcut (state B h).2 ≠ 1 from hit)

private theorem future (B : Nat → Nat) (start : ∀ t, B t ≠ 1) (n : Nat) (hn : Hits n) :
    ∀ h, (state B h).2=n → ∃ k, h ≤ k ∧ event B k := by
  induction hn with
  | one =>
    intro h e
    exact False.elim (unfinished B start h e)
  | @before n _ ih =>
    intro h e
    by_cases hit : event B h
    · exact ⟨h,Nat.le_refl _,hit⟩
    · have tail : (state B (h+1)).2 = shortcut n := by
        simp only [state, ite_eq_right (show shortcut (state B h).2 ≠ 1 from hit)]
        exact congrArg shortcut e
      obtain ⟨k,hk,ev⟩ := ih (h+1) tail
      exact ⟨k,by omega,ev⟩

private theorem attained (f : Nat → Nat) (b : Nat) (bound : ∀ h, f h ≤ b) :
    ∃ h, ∀ j, f j ≤ f h := by
  induction b with
  | zero => exact ⟨0,fun j => Nat.le_trans (bound j) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases existsHit : ∃ h, f h = b+1
    · obtain ⟨h,e⟩ := existsHit
      exact ⟨h,fun j => e ▸ bound j⟩
    · exact ih (fun h => by have ne : f h ≠ b+1 := fun e => existsHit ⟨h,e⟩; have := bound h; omega)

/-- Any certified end to the stream identifies a physical buyer which never
reaches 1. Every nonreaching buyer also forces the stream to end. -/
theorem stops_iff (B : Nat → Nat) (start : ∀ t, B t ≠ 1) :
    (∃ h, ∀ k, h ≤ k → ¬event B k) ↔ ∃ t, ¬Hits (B t) := by
  constructor
  · rintro ⟨h,stops⟩
    refine ⟨(state B h).1, fun hit => ?_⟩
    obtain ⟨k,hk,ev⟩ := future B start _ ((paid_current B h).mpr hit) h rfl
    exact stops k hk ev
  · rintro ⟨t,bad⟩
    have bound (h : Nat) : (state B h).1 ≤ t := by
      apply Nat.le_of_not_gt
      exact fun more => bad (passed B h t more)
    obtain ⟨h,largest⟩ := attained _ t bound
    refine ⟨h,fun k hk hit => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    have first := monotone_later B h d
    have last := largest (h+d+1)
    simp only [state, ite_eq_left (show shortcut (state B (h+d)).2=1 from hit)] at last
    omega

def ray29 (t : Nat) := 5004055690642+2972033482752*t

private theorem power_bound (k : Nat) : k < 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ 2 (k+1)]
    omega

/-- Even a one-sided finite integer prediction for the event digits extracts
a particular nonreaching buyer. Time h records a completion at bit h+1. -/
theorem integer_model (B : Nat → Nat) (start : ∀ t, B t ≠ 1) (E : Nat)
    (covers : ∀ h, event B h → (E/2^(h+1))%2 = 1) :
    ¬Hits (B (state B E).1) := by
  intro hit
  obtain ⟨k,hk,ev⟩ := future B start _ ((paid_current B E).mpr hit) E rfl
  have small : E < 2^(k+1) := Nat.lt_of_le_of_lt hk (power_bound k)
  have digit := covers k ev
  rw [Nat.div_eq_of_lt small] at digit
  contradiction

theorem ray29_stops :
    (∃ h, ∀ k, h ≤ k → ¬event ray29 k) ↔ ∃ t, ¬Hits (ray29 t) :=
  stops_iff ray29 (fun t => by unfold ray29; omega)

#print axioms passed
#print axioms stops_iff
#print axioms integer_model
#print axioms ray29_stops

end CollatzConjecture.CollatzSequentialRay
