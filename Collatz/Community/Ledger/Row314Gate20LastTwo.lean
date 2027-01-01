import Collatz.Community.Ledger.Row314Gate20Checked490

namespace CollatzConjecture.Row314Gate20LastTwo

open Row314BoardOriginalRemaining (Family Required)

theorem last_two : Row314Gate20Checked490.remaining = [(5, 23), (8, 179)] := by
  decide +kernel

private theorem member (t : ℕ) : (∃ p ∈ Row314Gate20Checked490.remaining,
    t % 2^p.1 = p.2) ↔ t % 32 = 23 ∨ t % 256 = 179 := by
  rw [last_two]
  constructor
  · rintro ⟨p, hp, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h₁ | h₂
    · subst p
      exact Or.inl h
    · subst p
      exact Or.inr h
  · rintro (h | h)
    · exact ⟨(5, 23), by simp, h⟩
    · exact ⟨(8, 179), by simp, h⟩

/-- Each remaining physical progression retains the literal original callback and wallet. -/
theorem family_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P 19 ↔ (∀ v : ℕ, Required P (18250820771+24461180928*v)) ∧
      (∀ v : ℕ, Required P (137499077795+195689447424*v)) := by
  rw [Row314Gate20Checked490.family_iff inv]
  constructor
  · intro h
    constructor
    · intro v
      have ht : (23+32*v)%32=23 := by omega
      have eqn : 355491+1048576*(638+729*(23+32*v))=18250820771+24461180928*v := by omega
      exact eqn ▸ h _ ((member _).2 (.inl ht))
    · intro v
      have ht : (179+256*v)%256=179 := by omega
      have eqn : 355491+1048576*(638+729*(179+256*v))=137499077795+195689447424*v := by omega
      exact eqn ▸ h _ ((member _).2 (.inr ht))
  · rintro ⟨first, second⟩ t hmem
    rcases (member t).1 hmem with ht | ht
    · have eqn : 18250820771+24461180928*(t/32)=355491+1048576*(638+729*t) := by omega
      exact eqn ▸ first (t/32)
    · have eqn : 137499077795+195689447424*(t/256)=355491+1048576*(638+729*t) := by omega
      exact eqn ▸ second (t/256)

#print axioms family_iff
end CollatzConjecture.Row314Gate20LastTwo
