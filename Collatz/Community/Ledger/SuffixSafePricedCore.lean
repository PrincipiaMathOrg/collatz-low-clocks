import Collatz.Community.Ledger.SuffixSafeFiniteCore

/-! Projecting walks with a single strict price cap into their ordinary forward
core. This extends @kelvinleung's projection argument in `SuffixSafeWallet.FiniteCore`
to walks for which suffix safety is unavailable. The certificate may use a
superset of the true forward core, including false positives from a filter. -/

namespace CollatzConjecture.SuffixSafeWallet.PricedCore

open FiniteCore

private theorem at_entry {C : Nat → Prop} (e : Entry C x r) (h : C x) : x = r := by
  cases e with
  | here => rfl
  | step outside _ => exact (outside h).elim

private theorem next_entry {C : Nat → Prop} (e : Entry C x r) (h : ¬ C x) :
    Entry C (shortcutStep x) r := by
  cases e with
  | here inside => exact (h inside).elim
  | step _ tail => exact tail

private theorem project {C : Nat → Prop} {limit x y root : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < limit → C B ∧ C (9*B-1))
    (d : Dart x y) (cheap : d.col.price < limit) (e : Entry C y root) :
    Entry C x root ∨ (C x ∧ C y ∧ y = root) := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n hn =>
      by_cases h : C n
      · exact .inr ⟨h, closed n h, at_entry e (closed n h)⟩
      · exact .inl (.step h e)
    | gate B hp hs =>
      obtain ⟨h, h'⟩ := gates B hp hs cheap
      exact .inr ⟨h, h', at_entry e h'⟩
  | backward c =>
    cases c with
    | ordinary n hn =>
      by_cases h : C n
      · exact .inr ⟨closed n h, h, at_entry e h⟩
      · exact .inl (next_entry e h)
    | gate B hp hs =>
      obtain ⟨h, h'⟩ := gates B hp hs cheap
      exact .inr ⟨h', h, at_entry e h⟩

private theorem project_walk {C : Nat → Prop} {limit x y : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < limit → C B ∧ C (9*B-1))
    (p : Walk x y) (priced : p.allBelow limit) (target : C y) :
    ∃ r, Entry C x r ∧ ∃ q : Walk r y, inside C q ∧ q.allBelow limit ∧ q.length ≤ p.length := by
  induction p with
  | nil x => exact ⟨x, .here target, .nil x, target, trivial, le_rfl⟩
  | @cons x y z d tail ih =>
    obtain ⟨r, e, q, insideQ, cheapQ, lenQ⟩ := ih priced.2 target
    rcases project closed gates d priced.1 e with skip | ⟨hx, _, same⟩
    · exact ⟨r, skip, q, insideQ, cheapQ, lenQ.trans (Nat.le_succ _)⟩
    · subst r
      exact ⟨x, .here hx, .cons d q, ⟨hx, insideQ⟩, ⟨priced.1, cheapQ⟩, Nat.succ_le_succ lenQ⟩

/-- A walk with just one global strict price cap can be shortened into any
closed core containing its ends and every affordable gate's ends. -/
theorem trim {C : Nat → Prop} {limit x y : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < limit → C B ∧ C (9*B-1))
    (start : C x) (target : C y) (p : Walk x y) (priced : p.allBelow limit) :
    ∃ q : Walk x y, inside C q ∧ q.allBelow limit ∧ q.length ≤ p.length := by
  obtain ⟨r, e, q, h⟩ := project_walk closed gates p priced target
  obtain rfl := at_entry e start
  exact ⟨q, h⟩

private theorem inside_start {C : Nat → Prop} (p : Walk x y) (insideP : inside C p) : C x := by
  cases p with
  | nil => exact insideP
  | cons => exact insideP.1

/-- A directed potential on a possibly larger filter transfers to an exact
lower bound for every literal walk with the original strict price cap. Only
edges between admitted vertices of the filter require a potential check. -/
theorem length_lower_of_filter {C F : Nat → Prop} {limit x y : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < limit → C B ∧ C (9*B-1))
    (start : C x) (target : C y) (admits : ∀ k, C k → F k)
    (height : Nat → Nat)
    (edge : ∀ {a b}, F a → F b → (d : Dart a b) → d.col.price < limit → height a ≤ height b + 1)
    (p : Walk x y) (priced : p.allBelow limit) : height x ≤ height y + p.length := by
  obtain ⟨q, insideQ, cheapQ, lenQ⟩ := trim closed gates start target p priced
  suffices h : ∀ {a b} (s : Walk a b), inside C s → s.allBelow limit → height a ≤ height b + s.length by
    exact (h q insideQ cheapQ).trans (Nat.add_le_add_left lenQ _)
  intro a b s hs hp
  induction s with
  | nil => exact Nat.le_refl _
  | @cons a b c d tail ih =>
    have step := edge (admits _ hs.1) (admits _ (inside_start tail hs.2)) d hp.1
    have rest := ih hs.2 hp.2
    change height a ≤ height c + (tail.length + 1)
    omega

#print axioms trim
#print axioms length_lower_of_filter

end CollatzConjecture.SuffixSafeWallet.PricedCore
