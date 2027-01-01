import Mathlib

/-!
# Bridge sets shrink once connections only grow

Abstract core for lean-a48357437507 (note n-3fa9b991d4).  `Path d p` says that the helper list
`p` is an admissible X–Y connection at depth `d`.  Refining the label quotient with depth only
merges labels, so connections persist (`Monotone`: `d ≤ d' → Path d p → Path d' p`).

* `Bridge Path d h` : every depth-`d` connection uses helper `h`;
* `Pivot Path D h` : `h` is a bridge at every depth `≤ D`.

Results: `bridge_antitone` (the bridge set is nonincreasing in depth), `bridge_iff_no_avoiding`,
`bridge_mem_path`, `connected_mono`, `pivot_subset_leaf_bridges` and, under monotonicity,
`pivot_iff_bridge` (leaf bridges at depth `D` are exactly the pivots), and
`strict_shrink_example` (a new connection can remove a bridge).
-/

namespace CollatzConjecture.BridgeSetMonotone

variable {H : Type*}

/-- Connections persist to greater depth. -/
def Monotone' (Path : ℕ → List H → Prop) : Prop :=
  ∀ d d' p, d ≤ d' → Path d p → Path d' p

/-- `h` lies on every depth-`d` connection. -/
def Bridge (Path : ℕ → List H → Prop) (d : ℕ) (h : H) : Prop := ∀ p, Path d p → h ∈ p

/-- `h` is a bridge at every depth up to `D`. -/
def Pivot (Path : ℕ → List H → Prop) (D : ℕ) (h : H) : Prop := ∀ d ≤ D, Bridge Path d h

/-- Some connection exists at depth `d`. -/
def Connected (Path : ℕ → List H → Prop) (d : ℕ) : Prop := ∃ p, Path d p

variable {Path : ℕ → List H → Prop}

theorem bridge_antitone (hmono : Monotone' Path) {d d' : ℕ} (hdd : d ≤ d') {h : H}
    (hb : Bridge Path d' h) : Bridge Path d h :=
  fun p hp => hb p (hmono d d' p hdd hp)

theorem bridge_mem_path {d : ℕ} {h : H} (hb : Bridge Path d h) {p : List H}
    (hp : Path d p) : h ∈ p := hb p hp

theorem bridge_iff_no_avoiding (d : ℕ) (h : H) :
    Bridge Path d h ↔ ¬ ∃ p, Path d p ∧ h ∉ p := by
  constructor
  · rintro hb ⟨p, hp, hnot⟩
    exact hnot (hb p hp)
  · intro hn p hp
    by_contra hnot
    exact hn ⟨p, hp, hnot⟩

/-- Removing a bridge disconnects: no depth-`d` connection avoids it. -/
theorem removal_disconnects {d : ℕ} {h : H} (hb : Bridge Path d h) :
    ¬ Connected (fun d p => Path d p ∧ h ∉ p) d := by
  rintro ⟨p, hp, hnot⟩
  exact hnot (hb p hp)

theorem connected_mono (hmono : Monotone' Path) {d d' : ℕ} (hdd : d ≤ d')
    (hc : Connected Path d) : Connected Path d' := by
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, hmono d d' p hdd hp⟩

theorem pivot_subset_leaf_bridges {D : ℕ} {h : H} (hp : Pivot Path D h) : Bridge Path D h :=
  hp D le_rfl

theorem pivot_subset_earlier {d D : ℕ} (hdD : d ≤ D) {h : H} (hp : Pivot Path D h) :
    Pivot Path d h :=
  fun e he => hp e (he.trans hdD)

/-- Under monotonicity, the leaf bridges at depth `D` are exactly the pivots. -/
theorem pivot_iff_bridge (hmono : Monotone' Path) (D : ℕ) (h : H) :
    Pivot Path D h ↔ Bridge Path D h :=
  ⟨pivot_subset_leaf_bridges, fun hb _ hd => bridge_antitone hmono hd hb⟩

/-! ### A new connection can remove a bridge -/

/-- Depth 0: only `[0, 1]`; from depth 1 also `[1]`. -/
def exPath : ℕ → List ℕ → Prop := fun d p => p = [0, 1] ∨ (1 ≤ d ∧ p = [1])

theorem exPath_monotone : Monotone' exPath := by
  rintro d d' p hdd (h | ⟨h1, h2⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h1.trans hdd, h2⟩

theorem strict_shrink_example : Bridge exPath 0 0 ∧ ¬ Bridge exPath 1 0 := by
  constructor
  · rintro p (rfl | ⟨h1, _⟩)
    · simp
    · omega
  · intro hb
    have := hb [1] (Or.inr ⟨le_rfl, rfl⟩)
    simp at this

end CollatzConjecture.BridgeSetMonotone
