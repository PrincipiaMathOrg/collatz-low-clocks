import Mathlib.Tactic

/- Abstract state core for part `lean-1b6bc86237ed`.
Contact as hitting the Markov state `(f, Δ) = (0, 0)`, under
explicit affine-word hypotheses. No donor-route state, word, or
contact instance is asserted; those remain external. -/
namespace ContactHittingState

/-- Markov state: frequency/offset pair `(f, Δ)` over integers. -/
abbrev State := ℤ × ℤ

/-- Contact at a state: both coordinates vanish. -/
def Contact (s : State) : Prop := s = (0, 0)

/-- Hitting contact along a state sequence. -/
def Hits (seq : ℕ → State) : Prop := ∃ n, Contact (seq n)

/-- Contact is exactly the two coordinate equations. -/
theorem contact_iff {s : State} :
    Contact s ↔ s.1 = 0 ∧ s.2 = 0 := by
  unfold Contact
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2

/-- Affine word step with multipliers `a, b` and offsets `u, v`:
`(f, Δ) ↦ (a*f + u, b*Δ + v)`. -/
def affineStep (a b u v : ℤ) (s : State) : State :=
  (a * s.1 + u, b * s.2 + v)

/-- Affine step preserves contact iff offsets vanish, given the
starting state is contact. -/
theorem affineStep_contact_iff {a b u v : ℤ} {s : State}
    (hs : Contact s) :
    Contact (affineStep a b u v s) ↔ u = 0 ∧ v = 0 := by
  rw [contact_iff] at hs ⊢
  simp [affineStep, hs.1, hs.2]

/-- Iterated affine word: contact at step `n` is hitting, and
hitting is contact at some step, by definition made explicit
for consumers that state one side or the other. -/
theorem hits_iff_exists_contact {seq : ℕ → State} :
    Hits seq ↔ ∃ n, seq n = (0, 0) :=
  Iff.rfl

/-- First-hitting form: if contact is hit, it is hit at a least
step. Consumers may induct on the first contact. -/
theorem exists_first_hit {seq : ℕ → State} (h : Hits seq) :
    ∃ n, Contact (seq n) ∧ ∀ m < n, ¬ Contact (seq m) := by
  classical
  obtain ⟨n, hn⟩ := h
  exact ⟨Nat.find (p := fun k => Contact (seq k)) ⟨n, hn⟩,
    Nat.find_spec (p := fun k => Contact (seq k)) ⟨n, hn⟩,
    fun m hm => Nat.find_min (p := fun k => Contact (seq k)) ⟨n, hn⟩ hm⟩

/-- Invariant guard: if a linear invariant `p*f + q*Δ = r` holds
along the sequence with `r ≠ 0`, contact is never hit. Hence a
contact claim must discharge such invariants. -/
theorem not_hits_of_invariant {seq : ℕ → State} {p q r : ℤ}
    (hr : r ≠ 0)
    (hinv : ∀ n, p * (seq n).1 + q * (seq n).2 = r) :
    ¬ Hits seq := by
  rintro ⟨n, hn⟩
  rw [contact_iff] at hn
  have := hinv n
  rw [hn.1, hn.2] at this
  simp at this
  exact hr this.symm

#print axioms contact_iff
#print axioms exists_first_hit
#print axioms not_hits_of_invariant

end ContactHittingState
