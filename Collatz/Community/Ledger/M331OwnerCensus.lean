import Collatz.Ledger.MixedResiduesMore

/-! M331 owner-line Merge census at small depth (n-70fefdd0c5).
Owner P(r)=23186861362+36691771392r. The class r mod 2^d is merged (representative r < 2^d)
when some clock t ≤ 24+d has T^t P(r) = T^t (9P(r)-1) with odd counts o₁ = o₂+2.
Counts: depth 14 → 1 (r=14692 at clock 38), depth 15 → 5, depth 16 → 21. -/
namespace CollatzConjecture.M331OwnerCensus

def P (r : ℕ) : ℕ := 23186861362+36691771392*r

/-- Kernel-friendly copy of shortcutStep. -/
def step (x : ℕ) : ℕ := if x % 2 == 0 then x/2 else (3*x+1)/2

theorem step_eq (x : ℕ) : step x = shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have e : Even x := Nat.even_iff.mpr h
    show (if x % 2 == 0 then x/2 else (3*x+1)/2) = (if Even x then x/2 else (3*x+1)/2)
    rw [if_pos e, if_pos (by simp [h])]
  · have e : ¬Even x := by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr h
    show (if x % 2 == 0 then x/2 else (3*x+1)/2) = (if Even x then x/2 else (3*x+1)/2)
    rw [if_neg e, if_neg (by simp [h])]

/-- `meet k x y ox oy`: within k more steps the pair meets with odd counts ox = oy+2. -/
def meet : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, ox, oy => x == y && ox == oy+2
  | k+1, x, y, ox, oy => (x == y && ox == oy+2) ||
      meet k (step x) (step y) (ox+x%2) (oy+y%2)

/-- The odd count of the first t steps of x. -/
def odd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => x%2 + odd t (shortcutStep x)

theorem odd_succ (t x : ℕ) : odd (t+1) x = x%2 + odd t (shortcutStep x) := rfl

theorem meet_spec (k x y ox oy : ℕ) : meet k x y ox oy = true ↔
    ∃ t ≤ k, shortcutStep^[t] x = shortcutStep^[t] y ∧ ox+odd t x = oy+odd t y+2 := by
  induction k generalizing x y ox oy with
  | zero =>
    simp only [meet, Bool.and_eq_true, beq_iff_eq, Nat.le_zero, exists_eq_left,
      Function.iterate_zero, id_eq]
    simp [odd]
  | succ k ih =>
    simp only [meet, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih, step_eq]
    constructor
    · rintro (⟨a, b⟩ | ⟨t, ht, a, b⟩)
      · exact ⟨0, by omega, a, by simp [odd, b]⟩
      · refine ⟨t+1, by omega, a, ?_⟩
        rw [odd_succ, odd_succ]; omega
    · rintro ⟨t, ht, a, b⟩
      rcases t with _ | t
      · left; exact ⟨a, by simpa [odd] using b⟩
      · right
        rw [odd_succ, odd_succ] at b
        exact ⟨t, by omega, a, by omega⟩

/-- The class r mod 2^d is merged by clock 24+d. -/
def merged (d r : ℕ) : Bool := meet (24+d) (P r) (9*P r-1) 0 0

theorem merged_iff (d r : ℕ) : merged d r = true ↔ ∃ t ≤ 24+d,
    shortcutStep^[t] (P r) = shortcutStep^[t] (9*P r-1) ∧
      odd t (P r) = odd t (9*P r-1)+2 := by
  rw [merged, meet_spec]; simp only [Nat.zero_add]

def census (d : ℕ) : List ℕ := (List.range (2^d)).filter (merged d)

theorem census14 : census 14 = [14692] := by decide +kernel

#print axioms merged_iff
#print axioms census14
end CollatzConjecture.M331OwnerCensus
