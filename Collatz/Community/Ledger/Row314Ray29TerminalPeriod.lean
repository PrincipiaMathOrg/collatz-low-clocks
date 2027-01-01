import Collatz.Community.Ledger.Row314Ray29TwoOccupiedBits

namespace CollatzConjecture.Row314Ray29TerminalPeriod

open CoefficientForms (shortcut)
open CollatzCompletionExponent (Model ones)
open CollatzSequentialRay (event ray29 state)
open Row314Ray29ReflectedClock (atClock)

private theorem count_at {E : Nat} (model : Model ray29 E) (h : Nat) :
    (List.range (h+1)).countP E.testBit = (state ray29 h).1 := by
  induction h with
  | zero => simp [state, model.1]
  | succ h ih =>
    by_cases ev : event ray29 h
    · have he : shortcut (state ray29 h).2 = 1 := ev
      rw [List.range_succ, List.countP_append, ih]
      simp [state, he, (model.2 h).mpr ev]
    · have he : shortcut (state ray29 h).2 ≠ 1 := ev
      have hb : E.testBit (h+1) = false :=
        Bool.eq_false_iff.mpr (fun yes => ev ((model.2 h).mp yes))
      rw [List.range_succ, List.countP_append, ih]
      simp [state, he, hb]

private theorem reset_before (j h : Nat) (pos : 0 < j) (bound : j ≤ (state ray29 h).1) :
    ∃ a, event ray29 a ∧ state ray29 (a+1) = (j, ray29 j) := by
  induction h with
  | zero => simp [state] at bound; omega
  | succ h ih =>
    by_cases ev : event ray29 h
    · have next : state ray29 (h+1) =
          ((state ray29 h).1+1, ray29 ((state ray29 h).1+1)) := ite_eq_left ev
      rw [next] at bound
      by_cases same : j = (state ray29 h).1+1
      · exact ⟨h, ev, by simpa only [same] using next⟩
      · apply ih
        change j ≤ (state ray29 h).1+1 at bound
        omega
    · have next : state ray29 (h+1) =
          ((state ray29 h).1, shortcut (state ray29 h).2) := ite_eq_right ev
      exact ih (by simpa only [next] using bound)

private def step (s : Nat × Nat) : Nat × Nat :=
  if shortcut s.2 = 1 then (s.1+1, ray29 (s.1+1)) else (s.1, shortcut s.2)

private theorem advance (h n : Nat) : state ray29 (h+n) = step^[n] (state ray29 h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Both occupied marks are derived from the actual buyer-981 run. -/
theorem occupied {E : Nat} (model : Model ray29 E)
    (unique115 : ∀ t, atClock 115 (ray29 t) = true → t = 981) :
    E.testBit 250630 = true ∧ E.testBit 250745 = true := by
  have first := (CollatzCompletionExponent.first ray29
    (fun t => by unfold ray29; omega) model).2
  have late : 981 < ones E := by
    by_contra! early
    exact first (Row314Ray29ReflectedClock.small_hits early)
  have count : ones E = (state ray29 E.log2).1 := count_at model E.log2
  obtain ⟨h, left, next⟩ := reset_before 981 E.log2 (by decide) (by omega)
  have literal : step^[114] (981, ray29 981) = (981, 2) := by decide +kernel
  have st : state ray29 (h+115) = (981, 2) := by
    rw [show h+115=(h+1)+114 by omega, advance, next, literal]
  have right : event ray29 (h+115) := by
    change shortcut (state ray29 (h+115)).2 = 1
    rw [st]
    decide +kernel
  have loc := Row314Ray29TwoOccupiedBits.pair_position unique115 left right
  subst h
  exact ⟨(model.2 250629).mpr left, (model.2 250744).mpr right⟩

/-- If the two marks would recur by the last occupied bit, the last bit is earlier. -/
theorem cutoff {E p : Nat} (model : Model ray29 E) (pos : 0 < p)
    (unique115 : ∀ t, atClock 115 (ray29 t) = true → t = 981)
    (propagate : 250745+p ≤ E.log2 →
      E.testBit (250630+p) = true ∧ E.testBit (250745+p) = true) :
    E.log2 < 250745+p := by
  by_contra! far
  obtain ⟨h₀,h₁⟩ := propagate far
  have e₀ := (model.2 (250629+p)).mp
    (show E.testBit (250629+p+1) = true by simpa only [show 250629+p+1=250630+p by omega] using h₀)
  have e₁ := (model.2 (250629+p+115)).mp
    (show E.testBit (250629+p+115+1) = true by simpa only [show 250629+p+115+1=250745+p by omega] using h₁)
  have loc := Row314Ray29TwoOccupiedBits.pair_position unique115 e₀ e₁
  omega

/-- Any forward period of the occupied bits up to the terminal clock satisfies the cutoff. -/
theorem of_period {E p : Nat} (model : Model ray29 E) (pos : 0 < p)
    (unique115 : ∀ t, atClock 115 (ray29 t) = true → t = 981)
    (propagate : ∀ i, i+p ≤ E.log2 → E.testBit i = true → E.testBit (i+p) = true) :
    E.log2 < 250745+p := by
  obtain ⟨l,r⟩ := occupied model unique115
  apply cutoff model pos unique115
  intro far
  exact ⟨propagate 250630 (by omega) l, propagate 250745 far r⟩

/-- If an interval in a reflected circle has length n ≤ p, the circle and its
two extreme palindromes together have length at least 2n. -/
theorem gluing_bound {α : Type*} (word : Nat → α) {n p r a b : Nat}
    (fits : n ≤ p) (center : r < p)
    (mirror : ∀ i j, i < n → j < n → (i+j) % p = r → word i = word j)
    (head : ∀ l, l ≤ n → (∀ i j, i+j+1=l → word i=word j) → l ≤ a)
    (tail : ∀ l, l ≤ n →
      (∀ i j, i < n → j < n → i+j+l+1=2*n → word i=word j) → l ≤ b) :
    2*n ≤ p+a+b := by
  have upper (v : Nat) (vlarge : n ≤ v+1) (vsmall : v+1 ≤ 2*n)
      (cong : v % p = r) : 2*n-(v+1) ≤ b := by
    apply tail _ (by omega)
    intro i j il jl eq
    apply mirror i j il jl
    rwa [show i+j=v by omega]
  have c : r % p = r := Nat.mod_eq_of_lt center
  by_cases near : r < n
  · have aLarge : r+1 ≤ a := by
      apply head _ (by omega)
      intro i j ij
      apply mirror i j (by omega) (by omega)
      rwa [show i+j=r by omega]
    by_cases gap : r+p+1 ≤ 2*n
    · have h := upper (r+p) (by omega) gap (by simpa only [Nat.add_mod_right] using c)
      omega
    · omega
  · by_cases gap : r+1 ≤ 2*n
    · have h := upper r (by omega) gap c
      omega
    · omega

#print axioms gluing_bound

#print axioms occupied
#print axioms cutoff
#print axioms of_period

end CollatzConjecture.Row314Ray29TerminalPeriod
