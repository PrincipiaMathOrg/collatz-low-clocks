import Mathlib

/-!
# Exact lookahead potential soundness (abstract)

Abstract form of the h-step exact-lookahead bound from note n-cae726abb8
(part lean-1df978427ea7): if `Pot` upper-bounds every future gain from
every state, and every exact viable `h`-step continuation satisfies
`gain + Pot (end state) ≤ B`, then every future path of length at least
`h` has total gain at most `B`.  The dead case is exact: if there is no
viable `h`-step continuation, there is no future path of length `≥ h`
at all.  A finite-enumeration form identifies `B` with the maximum
`LA_h` over an explicitly enumerated set of continuations.

No finite table, census constant, or numeric bound is asserted; the
target parameters (e.g. D = 179, Q = 306 in the source note) enter only
through the explicit hypotheses on `Pot` and the continuations.
Below is not proved here.
-/

namespace ExactLookaheadPotSoundness

variable {State : Type*}

/-- A path of exactly `n` steps from `s` to `t` with total gain `g`,
for an abstract step relation and per-step gain. -/
inductive Path (Step : State → State → Prop) (gain : State → State → ℝ) :
    State → ℕ → State → ℝ → Prop
  | nil (s : State) : Path Step gain s 0 s 0
  | cons {s t u : State} {n : ℕ} {g : ℝ} (hstep : Step s t)
      (hrest : Path Step gain t n u g) :
      Path Step gain s (n + 1) u (gain s t + g)

/-- Any path of length `h + k` splits at step `h` into an exact
`h`-step prefix and a `k`-step remainder, gains adding. -/
theorem path_split {Step : State → State → Prop} {gain : State → State → ℝ}
    {s t : State} {h k : ℕ} {g : ℝ}
    (hp : Path Step gain s (h + k) t g) :
    ∃ mid g₁ g₂, Path Step gain s h mid g₁ ∧ Path Step gain mid k t g₂
      ∧ g = g₁ + g₂ := by
  induction h generalizing s g with
  | zero =>
      exact ⟨s, 0, g, Path.nil s, by simpa using hp, by simp⟩
  | succ h ih =>
      have hlen : h + 1 + k = (h + k) + 1 := by ring
      rw [hlen] at hp
      cases hp with
      | cons hstep hrest =>
          obtain ⟨mid, g₁, g₂, hpre, hsuf, hsum⟩ := ih hrest
          exact ⟨mid, gain _ _ + g₁, g₂, Path.cons hstep hpre, hsuf, by
            rw [hsum]; ring⟩

/-- Main soundness: `Pot` bounds all future gains, and every exact
`h`-step continuation has `gain + Pot (end) ≤ B`; then every future
path of length at least `h` has gain at most `B`.  Holds for all
`h ≥ 0`, including `h = 0`. -/
theorem future_gain_le_of_lookahead {Step : State → State → Prop}
    {gain : State → State → ℝ} {Pot : State → ℝ} {s t : State}
    {h k : ℕ} {g B : ℝ}
    (hPot : ∀ (mid u : State) (n : ℕ) (g₂ : ℝ),
      Path Step gain mid n u g₂ → g₂ ≤ Pot mid)
    (hLA : ∀ (mid : State) (g₁ : ℝ),
      Path Step gain s h mid g₁ → g₁ + Pot mid ≤ B)
    (hp : Path Step gain s (h + k) t g) :
    g ≤ B := by
  obtain ⟨mid, g₁, g₂, hpre, hsuf, hsum⟩ := path_split hp
  have h1 := hLA mid g₁ hpre
  have h2 := hPot mid t k g₂ hsuf
  rw [hsum]; linarith

/-- Dead case, exactly: if no viable `h`-step continuation exists,
no future path of length at least `h` exists. -/
theorem no_future_of_dead {Step : State → State → Prop}
    {gain : State → State → ℝ} {s t : State} {h k : ℕ} {g : ℝ}
    (hdead : ∀ (mid : State) (g₁ : ℝ), ¬ Path Step gain s h mid g₁)
    (hp : Path Step gain s (h + k) t g) :
    False := by
  obtain ⟨mid, g₁, -, hpre, -, -⟩ := path_split hp
  exact hdead mid g₁ hpre

/-- Finite-enumeration form: if a finite set `S` enumerates every exact
`h`-step continuation (prefix gain and end state), then every future
path of length at least `h` has gain at most
`LA_h = max over S of (prefix gain + Pot (end state))`, as a
`WithBot ℝ` value; the empty (dead) enumeration gives `⊥`, so no
future path exists in that case. -/
theorem future_gain_le_LA {Step : State → State → Prop}
    {gain : State → State → ℝ} {Pot : State → ℝ} {s t : State}
    {h k : ℕ} {g : ℝ} {ι : Type*} (S : Finset ι)
    (pref : ι → ℝ) (endState : ι → State)
    (hPot : ∀ (mid u : State) (n : ℕ) (g₂ : ℝ),
      Path Step gain mid n u g₂ → g₂ ≤ Pot mid)
    (henum : ∀ (mid : State) (g₁ : ℝ), Path Step gain s h mid g₁ →
      ∃ i ∈ S, pref i = g₁ ∧ endState i = mid)
    (hp : Path Step gain s (h + k) t g) :
    (g : WithBot ℝ) ≤ S.sup (fun i => ((pref i + Pot (endState i) : ℝ) : WithBot ℝ)) := by
  obtain ⟨mid, g₁, g₂, hpre, hsuf, hsum⟩ := path_split hp
  obtain ⟨i, hiS, hipref, hiend⟩ := henum mid g₁ hpre
  have h2 := hPot mid t k g₂ hsuf
  have hle : g ≤ pref i + Pot (endState i) := by
    rw [hsum, hipref, hiend]; linarith [h2]
  calc (g : WithBot ℝ) ≤ ((pref i + Pot (endState i) : ℝ) : WithBot ℝ) := by
        exact_mod_cast hle
    _ ≤ S.sup (fun i => ((pref i + Pot (endState i) : ℝ) : WithBot ℝ)) :=
        Finset.le_sup (f := fun i => ((pref i + Pot (endState i) : ℝ) : WithBot ℝ)) hiS

/-- The dead enumeration is exactly `⊥`. -/
theorem LA_empty {ι : Type*} (pref : ι → ℝ) (Pot : State → ℝ)
    (endState : ι → State) :
    (∅ : Finset ι).sup
        (fun i => ((pref i + Pot (endState i) : ℝ) : WithBot ℝ)) = ⊥ := by
  simp

end ExactLookaheadPotSoundness
