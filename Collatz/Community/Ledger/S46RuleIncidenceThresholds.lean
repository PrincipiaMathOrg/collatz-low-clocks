import Mathlib

/-!
# S46 homogeneous rule-incidence thresholds under pi (lean-df23151c5afe)

Standalone `import Mathlib` file restating (not importing) the definitions of
`Collatz.Ledger.PowerAdjacentWalk` and `Collatz.Ledger.PowerAdjacentRules`
(`lowUp = 1163`, `lowDown = 1538`, `middleUp = 9714`, `middleDown = 9750`,
`topUp = 65536`, `topDown = 65536`).

Reference: note `n-15f3068ea7` (part `think-bb2579bf55ad`).
No `sorry`, no axioms beyond standard (`propext`, `Classical.choice`, `Quot.sound`), no `native_decide`.
-/

namespace S46RuleIncidenceThresholds

inductive Zone where
  | low | middle | top
  deriving DecidableEq

abbrev Slot := Zone × Bool

def cap : Slot → ℕ
  | (.low, true) => 1163
  | (.low, false) => 1538
  | (.middle, true) => 9714
  | (.middle, false) => 9750
  | (.top, true) => 65536
  | (.top, false) => 65536

theorem cap_le_max (r : Slot) : cap r ≤ 65536 := by
  rcases r with ⟨_ | _ | _, _ | _⟩ <;> decide

theorem cap_pos (r : Slot) : 0 < cap r := by
  rcases r with ⟨_ | _ | _, _ | _⟩ <;> decide

def core (v : ℕ) : ℕ := (4 * v - 1) / 9

/-- Exact residue characterization shared by all three zones of `PowerAdjacentWalk.In`. -/
def InAny (v : ℕ) : Prop := v % 9 = 7

theorem split_core {v : ℕ} (h : InAny v) : 4 * v = 9 * core v + 1 := by
  unfold InAny at h
  unfold core
  omega

/-- Part (1): The `+1` cancels identically. -/
theorem core_bound_of_force {r : Slot} {v M : ℕ} (hv : InAny v)
    (h : 4 * v ≤ cap r * M + 1) : 9 * core v ≤ cap r * M := by
  have hs := split_core hv
  omega

/-- Abstract predicate representing ordinary shortcut equivalence (`O`). -/
structure MovedBound (O : ℕ → ℕ → Prop) (Moved : ℕ → Prop) (L : ℕ) : Prop where
  symm : ∀ {x y}, O x y → O y x
  trans : ∀ {x y z}, O x y → O y z → O x z
  moved_of_equiv : ∀ {x y}, O x y → Moved x → Moved y
  lower : ∀ {n}, 0 < n → Moved n → L ≤ n

/-- Part (2a): If `v + 1` is moved (and `v + 1 ~_O core v`), then `9 * L ≤ cap r * M`. -/
theorem moved_succ_bound {O : ℕ → ℕ → Prop} {Moved : ℕ → Prop} {r : Slot} {v M L : ℕ}
    (mb : MovedBound O Moved L) (hv : InAny v)
    (hadj : O (v + 1) (core v)) (hf : 4 * v ≤ cap r * M + 1) (hm : Moved (v + 1)) :
    9 * L ≤ cap r * M := by
  have hs := split_core hv
  have hcp : 0 < core v := by omega
  have hmc : Moved (core v) := mb.moved_of_equiv hadj hm
  have hL : L ≤ core v := mb.lower hcp hmc
  have hc := core_bound_of_force hv hf
  have := Nat.mul_le_mul_left 9 hL
  omega

/-- Part (2b): If `v` is moved (and `v ~_O 3 * core v`), then `3 * L ≤ cap r * M`. -/
theorem moved_self_bound {O : ℕ → ℕ → Prop} {Moved : ℕ → Prop} {r : Slot} {v M L : ℕ}
    (mb : MovedBound O Moved L) (hv : InAny v)
    (hadj : O v (3 * core v)) (hf : 4 * v ≤ cap r * M + 1) (hm : Moved v) :
    3 * L ≤ cap r * M := by
  have hs := split_core hv
  have hcp : 0 < 3 * core v := by omega
  have hmc : Moved (3 * core v) := mb.moved_of_equiv hadj hm
  have hL : L ≤ 3 * core v := mb.lower hcp hmc
  have hc := core_bound_of_force hv hf
  have := Nat.mul_le_mul_left 3 hL
  omega

/-- Global safe region below `R`: if `65536 * M < 3 * R`, neither `v` nor `v + 1` can be moved. -/
theorem unmoved_of_small_M {O : ℕ → ℕ → Prop} {Moved : ℕ → Prop} {r : Slot} {v M R : ℕ}
    (mb : MovedBound O Moved R) (hv : InAny v)
    (hadj1 : O (v + 1) (core v)) (hadj0 : O v (3 * core v))
    (hf : 4 * v ≤ cap r * M + 1) (hsmall : 65536 * M < 3 * R) :
    ¬ Moved v ∧ ¬ Moved (v + 1) := by
  have hcap := Nat.mul_le_mul_right M (cap_le_max r)
  constructor
  · intro hm
    have := moved_self_bound mb hv hadj0 hf hm
    omega
  · intro hm
    have := moved_succ_bound mb hv hadj1 hf hm
    omega

/-- Part (3): Fixed-budget guard for `Walk_t`. Keeping the guard on the original instance,
`4 * (t r - 1) ≤ 3 * R` guarantees neither `v` nor `v + 1` is moved for any `v < t r`. -/
theorem fixed_budget_unmoved {O : ℕ → ℕ → Prop} {Moved : ℕ → Prop} {t : Slot → ℕ}
    {r : Slot} {v R : ℕ}
    (mb : MovedBound O Moved R) (hv : InAny v) (hlt : v < t r)
    (hadj1 : O (v + 1) (core v)) (hadj0 : O v (3 * core v))
    (hguard : 4 * (t r - 1) ≤ 3 * R) :
    ¬ Moved v ∧ ¬ Moved (v + 1) := by
  have hs := split_core hv
  have hle : v ≤ t r - 1 := by omega
  have h4v : 4 * v ≤ 3 * R := by omega
  constructor
  · intro hm
    have hL : R ≤ 3 * core v := mb.lower (by omega) (mb.moved_of_equiv hadj0 hm)
    omega
  · intro hm
    have hL : R ≤ core v := mb.lower (by omega) (mb.moved_of_equiv hadj1 hm)
    omega

/-- Part (4): In `PowerAdjacentRules.least`, `core a = m` with `0 < m < R`.
Then `a + 1` is never moved, and `a` is unmoved whenever `3 * m < R`. -/
theorem least_endpoints_unmoved {O : ℕ → ℕ → Prop} {Moved : ℕ → Prop} {a m R : ℕ}
    (mb : MovedBound O Moved R) (hm_pos : 0 < m) (hm_lt : m < R)
    (hadj1 : O (a + 1) m) (hadj0 : O a (3 * m)) :
    ¬ Moved (a + 1) ∧ (3 * m < R → ¬ Moved a) := by
  constructor
  · intro h
    have := mb.lower hm_pos (mb.moved_of_equiv hadj1 h)
    omega
  · intro h3 h
    have := mb.lower (by omega) (mb.moved_of_equiv hadj0 h)
    omega

/-- Exact Corner / Limit / Balance safe thresholds (for `x ≤ 203m`, `z ≤ 769m`, `9*min(x,z) ≤ 40m`). -/
theorem corner_thresholds {m x z R : ℕ} (hx : x ≤ 203 * m) (hz : z ≤ 769 * m)
    (hmin : 9 * min x z ≤ 40 * m) :
    (1827 * m < R → 9 * x < R) ∧
    (5481 * m < R → 27 * x < R) ∧
    (6921 * m < R → 9 * z < R) ∧
    (20763 * m < R → 27 * z < R) ∧
    (40 * m < R → 9 * min x z < R) ∧
    (120 * m < R → 27 * min x z < R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

/-- Strict ordering of all threshold ratios from `n-15f3068ea7` §3 (exact `ℚ` check). -/
theorem threshold_ordering :
    (3 : ℚ) / 65536 < 1 / 20763 ∧
    (1 : ℚ) / 20763 < 9 / 65536 ∧
    (9 : ℚ) / 65536 < 1 / 3250 ∧
    (1 : ℚ) / 3250 < 1 / 3238 ∧
    (1 : ℚ) / 3238 < 3 / 3250 ∧
    (3 : ℚ) / 3250 < 3 / 3238 ∧
    (3 : ℚ) / 3238 < 3 / 1538 ∧
    (3 : ℚ) / 1538 < 3 / 1163 ∧
    (3 : ℚ) / 1163 < 9 / 1538 ∧
    (9 : ℚ) / 1538 < 9 / 1163 ∧
    (9 : ℚ) / 1163 < 1 / 120 ∧
    (1 : ℚ) / 120 < 1 / 40 ∧
    (1 : ℚ) / 40 < 1 / 3 ∧
    (1 : ℚ) / 3 < 1 := by
  norm_num

end S46RuleIncidenceThresholds
