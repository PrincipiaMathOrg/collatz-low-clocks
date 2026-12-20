import Mathlib

/-! Single-gate Shield equivalence (lean-9559d3dbd2f4).

Abstract interface: Shield via a gate family is existence of a
gate whose CheapSix caller condition holds; for a singleton gate
family `{g}` (the `b6561_3297[16]` gate, as an explicit parameter)
Shield is equivalent to that gate's CheapSix caller condition.
Row buyer forms are restated.  Concrete gate/caller identification
and RemainingOffRay payment remain unproved inputs. -/

namespace SingleGateShield

/-- Shield via a finite gate family: some gate's caller
    condition holds at buyer `b`. -/
def Shield {γ : Type*} (gates : Finset γ) (cheapSix : γ → ℕ → Prop)
    (b : ℕ) : Prop :=
  ∃ g ∈ gates, cheapSix g b

/-- Single-gate equivalence: Shield via `{g}` iff the CheapSix
    caller condition of `g` holds. -/
theorem shield_singleton_iff {γ : Type*} [DecidableEq γ]
    (g : γ) (cheapSix : γ → ℕ → Prop) (b : ℕ) :
    Shield {g} cheapSix b ↔ cheapSix g b := by
  constructor
  · rintro ⟨g', hg', h⟩
    rw [Finset.mem_singleton] at hg'
    rwa [hg'] at h
  · intro h
    exact ⟨g, Finset.mem_singleton_self g, h⟩

/-- Empty gate family never shields. -/
theorem not_shield_empty {γ : Type*} (cheapSix : γ → ℕ → Prop)
    (b : ℕ) : ¬ Shield (∅ : Finset γ) cheapSix b := by
  rintro ⟨g, hg, _⟩
  simp at hg

/-- Shield is monotone in the gate family. -/
theorem shield_mono {γ : Type*} {s t : Finset γ} (h : s ⊆ t)
    (cheapSix : γ → ℕ → Prop) (b : ℕ) :
    Shield s cheapSix b → Shield t cheapSix b := by
  rintro ⟨g, hg, hc⟩
  exact ⟨g, h hg, hc⟩

/-- Row buyer forms (2,1), (2,2), (2,4) for `B = 82 + 576u`. -/
theorem row21 (n : ℕ) : 82 + 576 * (2 * n) = 82 + 1152 * n := by ring

theorem row22 (n : ℕ) : 82 + 576 * (1 + 4 * n) = 658 + 2304 * n := by ring

theorem row24 (n : ℕ) : 82 + 576 * (11 + 16 * n) = 6418 + 9216 * n := by ring

/-- Single-gate Shield equivalence on each row, stated at the
    row buyer values. -/
theorem shield_row21_iff {γ : Type*} [DecidableEq γ] (g : γ)
    (cheapSix : γ → ℕ → Prop) (n : ℕ) :
    Shield {g} cheapSix (82 + 1152 * n) ↔ cheapSix g (82 + 1152 * n) :=
  shield_singleton_iff g cheapSix _

theorem shield_row22_iff {γ : Type*} [DecidableEq γ] (g : γ)
    (cheapSix : γ → ℕ → Prop) (n : ℕ) :
    Shield {g} cheapSix (658 + 2304 * n) ↔ cheapSix g (658 + 2304 * n) :=
  shield_singleton_iff g cheapSix _

theorem shield_row24_iff {γ : Type*} [DecidableEq γ] (g : γ)
    (cheapSix : γ → ℕ → Prop) (n : ℕ) :
    Shield {g} cheapSix (6418 + 9216 * n) ↔ cheapSix g (6418 + 9216 * n) :=
  shield_singleton_iff g cheapSix _

/-- If the single gate's caller condition fails at a buyer,
    that buyer is not Shield via the single gate. -/
theorem not_shield_of_not_cheapSix {γ : Type*} [DecidableEq γ]
    (g : γ) (cheapSix : γ → ℕ → Prop) (b : ℕ)
    (h : ¬ cheapSix g b) : ¬ Shield {g} cheapSix b :=
  fun hs => h ((shield_singleton_iff g cheapSix b).mp hs)

end SingleGateShield
