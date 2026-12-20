import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Set

/-!
# Last separation from 1, for an abstract rank

Abstract form of step 1 of n-da9e6c94b6 (audited in n-3bec3bf05d).
Labels are predicates invariant under a step map `f`. `W` is any rank on
valid addresses (`0 < b`, `b % 9 = 1`). If active addresses of equal rank
coincide and every label paying all comparisons below some fixed rank `N`
agrees on `x` and `1`, then there is an active address `d` at which, for
every invariant label paying all strictly cheaper comparisons, the
comparison `P d ↔ P (9d-1)` holds exactly when `P` agrees on `x` and `1`.
At such an address every failing label containing all of `1, …, m-1` but
not `m` has `m ≤ x`.
-/

namespace CollatzConjecture.LastSeparation

/-- The comparison at a valid address. -/
abbrev Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)

/-- Invariance under the step map. -/
abbrev Inv (f : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (f n)

/-- All strictly cheaper valid comparisons pass. -/
def Below (W : ℕ → ℕ) (P : ℕ → Prop) (d : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → W c < W d → Q P c

def Active (f W : ℕ → ℕ) (d : ℕ) : Prop :=
  (0 < d ∧ d % 9 = 1) ∧ ∃ P, Inv f P ∧ Below W P d ∧ ¬Q P d

/-- `d` is a last separation of `x` from `1`. -/
def Last (f W : ℕ → ℕ) (x d : ℕ) : Prop :=
  Active f W d ∧ ∀ P, Inv f P → Below W P d → (Q P d ↔ (P x ↔ P 1))

variable {f W : ℕ → ℕ} {x : ℕ}

theorem iff_both {a b c e : Prop} (h1 : a ↔ b) (h2 : c ↔ e) : (a ↔ c) ↔ (b ↔ e) := by
  rw [h1, h2]

theorem iff_both_not {a b c e : Prop} (h1 : ¬(a ↔ b)) (h2 : ¬(c ↔ e)) : (a ↔ c) ↔ (b ↔ e) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases he : e <;> simp_all

theorem sep_comb {a b c e : Prop} (h1 : a ↔ b) (h2 : ¬(c ↔ e)) : ¬((a ↔ c) ↔ (b ↔ e)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases he : e <;> simp_all

/-- Labels paying every comparison of rank below `n` and separating `x` from `1`. -/
def Good (f W : ℕ → ℕ) (x n : ℕ) : Prop :=
  ∃ P, Inv f P ∧ ¬(P x ↔ P 1) ∧ ∀ c, 0 < c → c % 9 = 1 → W c < n → Q P c

theorem exists_last
    (distinct : ∀ c d, Active f W c → Active f W d → W c = W d → c = d)
    (N : ℕ)
    (compare : ∀ P, Inv f P → (∀ c, 0 < c → c % 9 = 1 → W c < N → Q P c) → (P x ↔ P 1))
    (sep : ∃ P, Inv f P ∧ ¬(P x ↔ P 1)) :
    ∃ d, Last f W x d := by
  classical
  have ex : ∃ n, ¬Good f W x n := ⟨N, fun ⟨P, i, s, h⟩ => s (compare P i h)⟩
  set m := Nat.find ex with hm
  have notm : ¬Good f W x m := Nat.find_spec ex
  have g0 : Good f W x 0 := by
    obtain ⟨P, i, s⟩ := sep
    exact ⟨P, i, s, fun c _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ g0) notm
    · exact h
  have gm1 : Good f W x (m-1) := by
    have := Nat.find_min ex (show m-1 < m by omega)
    simpa using this
  obtain ⟨R, iR, sR, hR⟩ := gm1
  -- R fails somewhere of rank < m, hence exactly at rank m-1
  have : ¬∀ c, 0 < c → c % 9 = 1 → W c < m → Q R c := fun h => notm ⟨R, iR, sR, h⟩
  have ⟨d, hd⟩ := Classical.not_forall.mp this
  have dpos : 0 < d := Classical.byContradiction fun h => hd fun h' => absurd h' h
  have dmod : d % 9 = 1 := Classical.byContradiction fun h => hd fun _ h' => absurd h' h
  have dlt : W d < m := Classical.byContradiction fun h => hd fun _ _ h' => absurd h' h
  have dfail : ¬Q R d := fun q => hd fun _ _ _ => q
  have dW : W d = m-1 := by
    by_contra ne
    exact dfail (hR d dpos dmod (by omega))
  have belowR : Below W R d := fun c cp cm lt => hR c cp cm (by omega)
  have actd : Active f W d := ⟨⟨dpos, dmod⟩, R, iR, belowR, dfail⟩
  -- separating labels fail at d
  have sepfail : ∀ P, Inv f P → Below W P d → ¬(P x ↔ P 1) → ¬Q P d := by
    intro P i l s q
    apply notm
    refine ⟨P, i, s, fun c cp cm lt => ?_⟩
    by_cases hc : W c < W d
    · exact l c cp cm hc
    · by_contra bad
      have ac : Active f W c :=
        ⟨⟨cp, cm⟩, P, i, fun c' p' m' lt' => l c' p' m' (by omega), bad⟩
      have := distinct c d ac actd (by omega)
      subst this
      exact bad q
  refine ⟨d, actd, fun P i l => ?_⟩
  constructor
  · intro q
    by_contra s
    exact sepfail P i l s q
  · intro agree
    by_contra q
    -- combine with R
    let P' : ℕ → Prop := fun n => (P n ↔ R n)
    have i' : Inv f P' := fun n => by
      simp only [P']
      rw [i n, iR n]
    have s' : ¬(P' x ↔ P' 1) := sep_comb agree sR
    have b' : ∀ c, 0 < c → c % 9 = 1 → W c < W d → Q P' c := by
      intro c cp cm lt
      exact iff_both (l c cp cm lt) (belowR c cp cm lt)
    have q' : Q P' d := iff_both_not q dfail
    exact sepfail P' i' b' s' q'

/-- `m` is the least positive number missing from `P` (as `PowerSixBand.First`). -/
structure First (P : ℕ → Prop) (m : ℕ) : Prop where
  high : 1 < m
  missing : ¬P m
  earlier : ∀ y, 0 < y → y < m → P y

/-- At a last separation, every failing paid label's first missing number is at most `x`. -/
theorem first_le {d m : ℕ} {P : ℕ → Prop} (L : Last f W x d) (hx : 0 < x) (i : Inv f P)
    (l : Below W P d) (fail : ¬Q P d) (fm : First P m) : m ≤ x := by
  have sep : ¬(P x ↔ P 1) := fun h => fail ((L.2 P i l).mpr h)
  have p1 : P 1 := fm.earlier 1 (by omega) fm.high
  by_contra lt
  exact sep ⟨fun _ => p1, fun _ => fm.earlier x hx (by omega)⟩

#print axioms exists_last
#print axioms first_le

end CollatzConjecture.LastSeparation
