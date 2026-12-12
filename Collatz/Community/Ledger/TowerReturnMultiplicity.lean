import Collatz.Community.Ledger.TowerReturnOriginalRank

/-! # Exponential multiplicity at one intrinsic clock

At the clock `J = 14 + 15 L`, each of the `2^L` schedules that concatenate the
fifteen-clock blocks `AAAAA` (five short returns) and `BBB` (three long returns)
is a distinct return word. `TowerReturnWords.physical` places `N` cofactors of
each word in the common original price band, and `named_unique` makes the
`N · 2^L` cofactors pairwise distinct. Each one is Active at both original ranks
and pays both tower pairs, with `(J, J)` uniquely sum-optimal once
`c ≥ 3^(2J)`. These are counts of `ReturnPrice` queries, which
`TowerReturnWords.original_ranks` already removes. This file adds no new
case elimination. -/
namespace CollatzConjecture.TowerReturnMultiplicity
open TowerReturnWords

/-- The two return blocks of fifteen clocks each: five short or three long returns. -/
def blk (b : Bool) : List Bool :=
  if b then [true,true,true] else [false,false,false,false,false]

/-- Concatenate one block per schedule letter. -/
def sched : List Bool → List Bool
  | [] => []
  | b :: bs => blk b ++ sched bs

/-- The return word of a schedule of length `L`. -/
def word {L : ℕ} (σ : Fin L → Bool) : List Bool := sched (List.ofFn σ)

theorem clocks_blk (b : Bool) (w : List Bool) : clocks (blk b ++ w) = 15 + clocks w := by
  cases b <;> simp only [blk, Bool.false_eq_true, ↓reduceIte, List.cons_append,
    List.nil_append, clocks] <;> omega

theorem clocks_sched (bs : List Bool) : clocks (sched bs) = 4 + 15 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [sched, clocks_blk, ih, List.length_cons]; ring

theorem clocks_word {L : ℕ} (σ : Fin L → Bool) : clocks (word σ) = 4 + 15 * L := by
  rw [word, clocks_sched, List.length_ofFn]

theorem sched_injective : Function.Injective sched := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y ys => cases y <;> simp [sched, blk] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => cases x <;> simp [sched, blk] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [sched, blk] at h ⊢ <;> exact ih h

theorem word_injective {L : ℕ} : Function.Injective (word (L := L)) := by
  intro σ τ h
  exact List.ofFn_injective (sched_injective h)

/-- Distinct schedules have disjoint price classes. -/
theorem schedule_unique {L : ℕ} {σ τ : Fin L → Bool} {c : ℕ}
    (hs : Named (word σ) c) (ht : Named (word τ) c) : σ = τ :=
  word_injective (named_unique hs ht)

/-- Exponential multiplicity at the single clock `J = 14 + 15 L`. At every
physical parent with room for `N` placements, the `2^L` schedules built
from the blocks `AAAAA` and `BBB` give `N · 2^L` distinct cofactors. Each one
is Active at both original ranks, pays the adjacent tower and the gap-two
tower for every shortcut-invariant label, and has `(J, J)` as its unique
minimum-sum clock pair once the price is at least `3^(2J)`. -/
theorem multiplicity (B s N L : ℕ) (deep : 2 ≤ s)
    (room : 8*(2^s*(3*2^(14+15*L)))*(N+1) ≤ B) :
    ∃ F : (Fin L → Bool) × Fin N → ℕ, Function.Injective F ∧
      ∀ σ i, clocks (word σ) = 4 + 15*L ∧
        Named (word σ) (3^(s+2)*F (σ,i)) ∧ Active B s (F (σ,i)) ∧
        (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
          PhysicalBinaryRank.Tower P s (F (σ,i)) ∧
          SameCofactorTowerGap.Gap P (s+2) 2 (F (σ,i))) ∧
        (3^(2*(14+15*L)) ≤ 3^(s+2)*F (σ,i) →
          CanonicalTowerMeetings.SumOptimal (3^(s+2)*F (σ,i)) 3 (14+15*L) ∧
          CanonicalTowerMeetings.SumOptimal (3^(s+2)*F (σ,i)) 9 (14+15*L)) := by
  have J (σ : Fin L → Bool) : 10 + clocks (word σ) = 14 + 15*L := by
    rw [clocks_word]; ring
  have each (σ : Fin L → Bool) := physical B s N (word σ) deep (by rw [J σ]; exact room)
  choose f mono good using each
  refine ⟨fun p => f p.1 p.2.val, ?_, fun σ i => ?_⟩
  · rintro ⟨σ, i⟩ ⟨τ, j⟩ h
    simp only at h
    have hs := (good σ i.val i.isLt).1
    have ht := (good τ j.val j.isLt).1
    rw [h] at hs
    have e : σ = τ := schedule_unique hs ht
    subst e
    have ij : i.val = j.val := (mono σ).injective h
    rw [Fin.ext ij]
  · obtain ⟨named, active⟩ := good σ i.val i.isLt
    refine ⟨clocks_word σ, named, active, fun P inv => labels named P inv, fun large => ?_⟩
    have opt := sum_optimal named (by rw [J σ]; exact large)
    rw [J σ] at opt
    exact opt

#print axioms sched_injective
#print axioms schedule_unique
#print axioms multiplicity
end CollatzConjecture.TowerReturnMultiplicity
