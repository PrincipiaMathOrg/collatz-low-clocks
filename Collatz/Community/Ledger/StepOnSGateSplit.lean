import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # Per-label split of Step on S into a divergence gate and a cycle gate

Part lean-a160b2da5d50 (note n-acfe19de25). With `T = shortcutStep`:
* `D n`: the `T`-orbit of `n` is unbounded;
* `N n`: the `T`-orbit of `n` is bounded and never reaches `1`
  (equivalently, it enters a cycle not containing `1`).
Both labels are `T`-invariant and false at `1`. Applying the landed
`OneFamilyPaperSourceRule.constant_of_S` to each label gives
* `divergence_gate_iff`: the `(2;1,4)` comparisons for `D` on `S` ⟺ no positive divergent orbit;
* `cycle_gate_iff`: the same comparisons for `N` on `S` ⟺ no positive orbit trapped in a cycle avoiding `1`;
* `collatz_iff_gates`: the conjecture (positive form) ⟺ both gate families.
Nothing about `S` is proved here: this only makes the split available. -/

namespace CollatzConjecture.StepOnSGateSplit
open OneFamilyChainEndToEnd

/-- The shortcut orbit of `n` is bounded. -/
def OrbitBounded (n : ℕ) : Prop := ∃ M, ∀ m, shortcutStep^[m] n ≤ M

/-- Divergence label: the shortcut orbit of `n` is unbounded. -/
def D (n : ℕ) : Prop := ¬ OrbitBounded n

/-- Cycle label: the shortcut orbit of `n` is bounded and never reaches `1`. -/
def N (n : ℕ) : Prop := OrbitBounded n ∧ ¬ ReachesOne n

/-- The `(2;1,4)` comparisons for a label `P` on the sparse set `S`. -/
def Gates (P : ℕ → Prop) : Prop :=
  ∀ c, 0 < c → TriplingMersenneSupport.S c → (P c ↔ P (9 * c - 1))

theorem orbitBounded_step (n : ℕ) : OrbitBounded n ↔ OrbitBounded (shortcutStep n) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun m => by rw [← Function.iterate_succ_apply]; exact hM _⟩
  · rintro ⟨M, hM⟩
    refine ⟨max n M, fun m => ?_⟩
    cases m with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply]
      exact le_max_of_le_right (hM m)

theorem D_step (n : ℕ) : D n ↔ D (shortcutStep n) := not_congr (orbitBounded_step n)

theorem N_step (n : ℕ) : N n ↔ N (shortcutStep n) :=
  and_congr (orbitBounded_step n) (not_congr (reachesOne_shortcut_invariant n))

theorem orbit_one (m : ℕ) : shortcutStep^[m] 1 = 1 ∨ shortcutStep^[m] 1 = 2 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; unfold shortcutStep; decide
    · left; unfold shortcutStep; decide

theorem orbitBounded_one : OrbitBounded 1 :=
  ⟨2, fun m => by rcases orbit_one m with h | h <;> omega⟩

theorem reachesOne_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

theorem orbitBounded_of_reachesOne {n : ℕ} (h : ReachesOne n) : OrbitBounded n := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut n).mp h
  refine ⟨2 + ∑ k ∈ Finset.range i, shortcutStep^[k] n, fun m => ?_⟩
  rcases lt_or_ge m i with hlt | hge
  · have := Finset.single_le_sum (f := fun k => shortcutStep^[k] n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hlt)
    omega
  · have heq : shortcutStep^[m] n = shortcutStep^[m - i] 1 := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    rw [heq]
    rcases orbit_one (m - i) with h1 | h1 <;> omega

/-- For any shortcut-invariant label false at `1`, the gates on `S` hold iff the label is
false at every positive integer. -/
theorem gates_iff_none {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h1 : ¬ P 1) :
    Gates P ↔ ∀ n, 0 < n → ¬ P n := by
  constructor
  · intro g n hn hPn
    exact h1 ((OneFamilyPaperSourceRule.constant_of_S hp g n hn).mp hPn)
  · intro h c hc _
    have h9 : 0 < 9 * c - 1 := by omega
    exact ⟨fun x => absurd x (h c hc), fun x => absurd x (h _ h9)⟩

/-- (a) The divergence gate: comparisons for `D` on `S` ⟺ no positive divergent shortcut orbit. -/
theorem divergence_gate_iff : Gates D ↔ ∀ n, 0 < n → ¬ D n :=
  gates_iff_none D_step (fun h => h orbitBounded_one)

/-- (b) The cycle gate: comparisons for `N` on `S` ⟺ no positive bounded shortcut orbit
avoiding `1`. -/
theorem cycle_gate_iff : Gates N ↔ ∀ n, 0 < n → ¬ N n :=
  gates_iff_none N_step (fun h => h.2 reachesOne_one)

/-- (c) The conjecture (positive form) ⟺ both gate families on `S`. -/
theorem collatz_iff_gates : (∀ n, 0 < n → ReachesOne n) ↔ Gates D ∧ Gates N := by
  rw [divergence_gate_iff, cycle_gate_iff]
  constructor
  · intro h
    exact ⟨fun n hn hD => hD (orbitBounded_of_reachesOne (h n hn)),
      fun n hn hN => hN.2 (h n hn)⟩
  · rintro ⟨hD, hN⟩ n hn
    have hb : OrbitBounded n := by
      by_contra hb
      exact hD n hn hb
    by_contra hr
    exact hN n hn ⟨hb, hr⟩

#print axioms divergence_gate_iff
#print axioms cycle_gate_iff
#print axioms collatz_iff_gates

end CollatzConjecture.StepOnSGateSplit
