import Mathlib

/-!
Abstract coupling core for the presence-state frontier mechanism
(paper note n-b186cb4eec).  The concrete coin step, pruning rule and
the identification with the Collatz presence state are explicit
hypotheses / caller data here: what is proved is that deterministic
suffix evolution transports two-step catch-up equality, that a
ga-reset makes the ga components agree thereafter, that a frontier
contained in another frontier plus one exceptional state has
subsingleton difference, and the two-step arithmetic
`((3^(d+1)-1)/2 - 3^d)/2 = (3^d-1)/4`.
No Gamma/mu claim is made.
-/

namespace CouplingLemmaAbstract

section DeterministicRun

variable {α : Type*} (step : α → Bool → α)

/-- Run a coin suffix from a state. -/
def run (s : α) (u : List Bool) : α := u.foldl step s

theorem run_nil (s : α) : run step s [] = s := rfl

theorem run_cons (s : α) (c : Bool) (u : List Bool) :
    run step s (c :: u) = run step (step s c) u := rfl

/-- Deterministic suffix evolution: equal states stay equal. -/
theorem run_eq_of_eq {s t : α} (h : s = t) (u : List Bool) :
    run step s u = run step t u := by rw [h]

/-- Two-step catch-up coupling: if the `00` prefix at depth `d` and
the `01` prefix at depth `d+1` reach the same state, then every coin
suffix `u` gives `state_d(00u) = state_{d+1}(01u)`. -/
theorem coupling {initD initD1 : α}
    (hcatch : step (step initD false) false
      = step (step initD1 false) true)
    (u : List Bool) :
    run step initD (false :: false :: u)
      = run step initD1 (false :: true :: u) := by
  show run step (step (step initD false) false) u
      = run step (step (step initD1 false) true) u
  rw [hcatch]

/-- Append form of suffix transport. -/
theorem run_append (s : α) (u v : List Bool) :
    run step s (u ++ v) = run step (run step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => exact ih (s := step s c)

end DeterministicRun

section CoreGa

variable {β : Type*}
variable (coreStep : β → Bool → β)
variable (gaStep : β → Bool → ℕ → ℕ)

/-- Presence state: core `(h,b,sw)` plus the `ga` counter.  The core
evolution is independent of `ga`; `ga` updates from core, coin and
its previous value. -/
def stepCG (s : β × ℕ) (c : Bool) : β × ℕ :=
  (coreStep s.1 c, gaStep s.1 c s.2)

theorem runCG_core (b : β) (g : ℕ) (u : List Bool) :
    (run (stepCG coreStep gaStep) (b, g) u).1
      = run coreStep b u := by
  induction u generalizing b g with
  | nil => rfl
  | cons c u ih => exact ih (b := coreStep b c) (g := gaStep b c g)

/-- The `(h,b,sw)` cores agree for every suffix, whatever the initial
`ga` values (e.g. `ga = 0` versus the sentinel `ga = 9`). -/
theorem core_eq_of_ga_variant (b : β) (g g' : ℕ) (u : List Bool) :
    (run (stepCG coreStep gaStep) (b, g) u).1
      = (run (stepCG coreStep gaStep) (b, g') u).1 := by
  rw [runCG_core, runCG_core]

/-- If at some suffix step the `ga` update is a reset (independent of
the previous `ga`), then the full states agree from that step on:
an a-odd reset in `u` makes the two `ga` values equal thereafter. -/
theorem state_eq_after_reset (b : β) (g g' : ℕ)
    (pre : List Bool) (c : Bool) (post : List Bool)
    (hreset : ∀ x y : ℕ,
      gaStep (run coreStep b pre) c x
        = gaStep (run coreStep b pre) c y) :
    run (stepCG coreStep gaStep) (b, g) (pre ++ c :: post)
      = run (stepCG coreStep gaStep) (b, g') (pre ++ c :: post) := by
  rw [run_append, run_append]
  have hcore : (run (stepCG coreStep gaStep) (b, g) pre).1
      = run coreStep b pre := runCG_core coreStep gaStep b g pre
  have hcore' : (run (stepCG coreStep gaStep) (b, g') pre).1
      = run coreStep b pre := runCG_core coreStep gaStep b g' pre
  have hstep : stepCG coreStep gaStep
        (run (stepCG coreStep gaStep) (b, g) pre) c
      = stepCG coreStep gaStep
        (run (stepCG coreStep gaStep) (b, g') pre) c := by
    apply Prod.ext
    · show coreStep (run (stepCG coreStep gaStep) (b, g) pre).1 c
          = coreStep (run (stepCG coreStep gaStep) (b, g') pre).1 c
      rw [hcore, hcore']
    · show gaStep (run (stepCG coreStep gaStep) (b, g) pre).1 c
            (run (stepCG coreStep gaStep) (b, g) pre).2
          = gaStep (run (stepCG coreStep gaStep) (b, g') pre).1 c
            (run (stepCG coreStep gaStep) (b, g') pre).2
      rw [hcore, hcore']
      exact hreset _ _
  show run (stepCG coreStep gaStep)
      (stepCG coreStep gaStep (run (stepCG coreStep gaStep) (b, g) pre) c)
      post
    = run (stepCG coreStep gaStep)
      (stepCG coreStep gaStep (run (stepCG coreStep gaStep) (b, g') pre) c)
      post
  rw [hstep]

/-- Without a reset, capped `ga` (`min 4 ·`) never reaches the
sentinel value `9`: the exceptional path stays distinct. -/
theorem capped_ga_ne_sentinel (n : ℕ) : min 4 n ≠ 9 := by omega

theorem sentinel_ne_capped (n : ℕ) : (9 : ℕ) ≠ min 4 n := by omega

end CoreGa

section FrontierDiff

variable {α : Type*}

/-- If frontier `A` is contained in frontier `B` plus one exceptional
state `e`, then `A \ B` is a subsingleton: the pruned frontier
difference has at most one state. -/
theorem frontier_diff_subsingleton {A B : Set α} {e : α}
    (h : A ⊆ insert e B) : (A \ B).Subsingleton := by
  intro x hx y hy
  have hxe : x = e := by
    rcases h hx.1 with rfl | hxB
    · rfl
    · exact absurd hxB hx.2
  have hye : y = e := by
    rcases h hy.1 with rfl | hyB
    · rfl
    · exact absurd hyB hy.2
  rw [hxe, hye]

/-- Membership form: every state of `A` outside `B` is the exceptional
state. -/
theorem eq_exceptional_of_mem_diff {A B : Set α} {e x : α}
    (h : A ⊆ insert e B) (hx : x ∈ A \ B) : x = e := by
  rcases h hx.1 with rfl | hxB
  · rfl
  · exact absurd hxB hx.2

end FrontierDiff

section TwoStepArithmetic

/-- The `d+1` two-step value: `((3^(d+1)-1)/2 - 3^d)/2 = (3^d-1)/4`
over `ℚ`, matching the `d` two-step value `(3^d-1)/4`. -/
theorem two_step_value (d : ℕ) :
    ((3 ^ (d + 1) - 1) / 2 - 3 ^ d) / 2 = ((3 : ℚ) ^ d - 1) / 4 := by
  rw [pow_succ]
  ring

/-- For even `d`, `3^d ≡ 1 [MOD 4]`, so `(3^d - 1)/4` is integral and
the first coin step has `bp = 0`. -/
theorem three_pow_even_mod_four {d : ℕ} (hd : Even d) :
    3 ^ d % 4 = 1 := by
  obtain ⟨m, rfl⟩ := hd
  have h1 : (3 : ℕ) ^ (m + m) = 9 ^ m := by
    rw [show m + m = 2 * m by ring, pow_mul]
    norm_num
  rw [h1]
  have h2 : 9 ^ m ≡ 1 ^ m [MOD 4] :=
    Nat.ModEq.pow m (by decide : (9 : ℕ) ≡ 1 [MOD 4])
  simpa [Nat.ModEq] using h2

/-- Integrality form: for even `d` there is `k` with `3^d = 4k + 1`,
hence `(3^d - 1)/2 = 2k` and `(3^d - 1)/4 = k` in `ℕ`. -/
theorem three_pow_even_eq {d : ℕ} (hd : Even d) :
    ∃ k : ℕ, 3 ^ d = 4 * k + 1 := by
  obtain ⟨m, rfl⟩ := hd
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨9 * k + 2, ?_⟩
    have h1 : (3 : ℕ) ^ (m + m + 2) = 9 * 3 ^ (m + m) := by
      rw [pow_add]
      ring
    rw [show m + 1 + (m + 1) = m + m + 2 by ring, h1, hk]
    ring

theorem two_step_nat {d k : ℕ} (hk : 3 ^ d = 4 * k + 1) :
    (3 ^ d - 1) / 2 = 2 * k ∧ (3 ^ d - 1) / 4 = k := by
  constructor <;> omega

end TwoStepArithmetic

section Q4Transfer

/-- Abstract `q4` monotonicity transfer: if every depth-`d` witness
maps to a depth-`(d+1)` witness (the coupling cases), and the
exceptional case is excluded by the pricing hypothesis
(`q ≥ 4 → oa ≥ 6` versus exceptional `oa = 1`), then
`q4 d → q4 (d+1)`.  All three inputs are explicit hypotheses. -/
theorem q4_mono_of_coupling {W : Type*} {q4d q4d1 : Prop}
    {witness : W → Prop} {exceptional : W → Prop}
    (hmap : ∀ w : W, witness w → ¬ exceptional w → q4d1)
    (hexcl : ∀ w : W, witness w → ¬ exceptional w)
    (hwit : q4d → ∃ w : W, witness w) :
    q4d → q4d1 := by
  intro h
  obtain ⟨w, hw⟩ := hwit h
  exact hmap w hw (hexcl w hw)

/-- Pricing contradiction shape: `oa = 1` is incompatible with
`oa ≥ 6`. -/
theorem exceptional_oa_contra {oa : ℕ} (h1 : oa = 1) (h6 : 6 ≤ oa) :
    False := by omega

end Q4Transfer

end CouplingLemmaAbstract
