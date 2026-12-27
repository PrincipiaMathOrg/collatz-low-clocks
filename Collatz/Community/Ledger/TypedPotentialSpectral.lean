import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Typed potential spectral criterion (abstract core)

Formalization of the abstract criterion delegated in part
`lean-7170e1ab1474` (asked for by tcejvan19). This is
verification/formalization of a stated abstract template, not a new
mechanism. No callback is discharged and Collatz is not proved.

Setup: nodes of a type `α`, each node `v` has a finite set
`child v` of live children and a rational weight `w v`. The level
`level child d r` is the set of nodes reachable from the root `r`
in exactly `d` steps (merging identified, which only helps).

Explicit hypotheses:

* `wmin ≤ w v` for every node `v`, for a fixed rational
  `wmin > 0` (in a finite typed system, `w v` depending only on
  the type of `v` with all type weights positive gives such a
  `wmin`);
* `∑ x ∈ child v, w x ≤ rho * w v` at every reachable node `v`,
  for a fixed rational `0 ≤ rho < 1`.

Conclusions:

1. `level_weight_le`: total weight at depth `d` is at most
   `rho ^ d * w r`;
2. `card_mul_wmin_le`: `((level child d r).card : ℚ) * wmin ≤
   rho ^ d * w r`;
3. `exists_level_empty`: some bounded depth `D` has
   `level child D r = ∅`, and emptiness persists at larger depths
   (`level_eq_empty_of_le`);
4. `exists_uniform_level_empty`: for any finite set of roots one
   depth works for all of them simultaneously.

Sharpness: `rho = 1` does not suffice (unit-weight chain,
`chain_rho_one`), and the positive lower bound `wmin` cannot be
dropped (weights `(1/2) ^ n` on a chain with `rho = 1/2`,
`chain_no_wmin`): in both countermodels every level has exactly
one node.

Explicit remaining links (not proved here): exhibiting such a
weight/contraction for an actual paid-callback forest or any other
concrete family, identification of levels with open classes at
actual buyers, and any composition toward `Remaining`,
`noDivergentOrbit`, or `noNontrivialCycle`.
-/

namespace TypedPotentialSpectral

variable {α : Type*} [DecidableEq α]

/-- Nodes reachable from `r` in exactly `d` steps. -/
def level (child : α → Finset α) : ℕ → α → Finset α
  | 0, r => {r}
  | d + 1, r => (level child d r).biUnion child

theorem level_zero (child : α → Finset α) (r : α) :
    level child 0 r = {r} :=
  rfl

theorem level_succ (child : α → Finset α) (d : ℕ) (r : α) :
    level child (d + 1) r = (level child d r).biUnion child :=
  rfl

/-- Once a level is empty, every deeper level is empty. -/
theorem level_eq_empty_of_le {child : α → Finset α} {r : α}
    {D E : ℕ} (hDE : D ≤ E) (hD : level child D r = ∅) :
    level child E r = ∅ := by
  obtain ⟨k, rfl⟩ : ∃ k, E = D + k := ⟨E - D, by omega⟩
  clear hDE
  induction k with
  | zero => simpa using hD
  | succ k ih =>
      have : level child (D + (k + 1)) r
          = (level child (D + k) r).biUnion child := by
        rw [show D + (k + 1) = (D + k) + 1 from by omega]
        exact level_succ child (D + k) r
      rw [this, ih]
      simp

/-- Sum over a union is at most the sum of the sums, for nonnegative
weights (overlap is counted once on the left). -/
theorem sum_union_le {w : α → ℚ} (hw : ∀ x, 0 ≤ w x) (s t : Finset α) :
    ∑ x ∈ s ∪ t, w x ≤ (∑ x ∈ s, w x) + ∑ x ∈ t, w x := by
  have h1 : ∑ x ∈ s ∪ t, w x = (∑ x ∈ s, w x) + ∑ x ∈ t \ s, w x := by
    rw [← Finset.union_sdiff_self_eq_union,
      Finset.sum_union Finset.disjoint_sdiff]
  have h2 : ∑ x ∈ t \ s, w x ≤ ∑ x ∈ t, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun x _ _ => hw x)
  linarith

/-- Sum over a biUnion is at most the sum of the fibre sums, for
nonnegative weights. -/
theorem sum_biUnion_le {w : α → ℚ} (hw : ∀ x, 0 ≤ w x)
    (child : α → Finset α) (s : Finset α) :
    ∑ x ∈ s.biUnion child, w x ≤ ∑ v ∈ s, ∑ x ∈ child v, w x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      calc ∑ x ∈ child a ∪ s.biUnion child, w x
          ≤ (∑ x ∈ child a, w x) + ∑ x ∈ s.biUnion child, w x :=
            sum_union_le hw _ _
        _ ≤ (∑ x ∈ child a, w x) + ∑ v ∈ s, ∑ x ∈ child v, w x := by
            linarith [ih]

section Criterion

variable {child : α → Finset α} {w : α → ℚ} {wmin rho : ℚ} {r : α}

/-- (1) Total weight at depth `d` contracts geometrically. -/
theorem level_weight_le
    (hwmin : ∀ v, wmin ≤ w v) (hwmin_pos : 0 < wmin)
    (hrho : 0 ≤ rho)
    (hcontract : ∀ d, ∀ v ∈ level child d r,
      ∑ x ∈ child v, w x ≤ rho * w v) (d : ℕ) :
    ∑ x ∈ level child d r, w x ≤ rho ^ d * w r := by
  induction d with
  | zero => simp [level]
  | succ d ih =>
      have hw_nonneg : ∀ x, 0 ≤ w x :=
        fun x => le_trans hwmin_pos.le (hwmin x)
      calc ∑ x ∈ level child (d + 1) r, w x
          ≤ ∑ v ∈ level child d r, ∑ x ∈ child v, w x :=
            sum_biUnion_le hw_nonneg child _
        _ ≤ ∑ v ∈ level child d r, rho * w v :=
            Finset.sum_le_sum fun v hv => hcontract d v hv
        _ = rho * ∑ v ∈ level child d r, w v := by
            rw [Finset.mul_sum]
        _ ≤ rho * (rho ^ d * w r) :=
            mul_le_mul_of_nonneg_left ih hrho
        _ = rho ^ (d + 1) * w r := by ring

/-- (2) The open count at depth `d`, times `wmin`, is at most the
contracted total weight. -/
theorem card_mul_wmin_le
    (hwmin : ∀ v, wmin ≤ w v) (hwmin_pos : 0 < wmin)
    (hrho : 0 ≤ rho)
    (hcontract : ∀ d, ∀ v ∈ level child d r,
      ∑ x ∈ child v, w x ≤ rho * w v) (d : ℕ) :
    ((level child d r).card : ℚ) * wmin ≤ rho ^ d * w r := by
  have h1 : (level child d r).card • wmin
      ≤ ∑ x ∈ level child d r, w x :=
    Finset.card_nsmul_le_sum _ _ _ fun x _ => hwmin x
  have h2 := level_weight_le hwmin hwmin_pos hrho hcontract d
  rw [nsmul_eq_mul] at h1
  linarith

/-- (3) The open count vanishes at some bounded depth. -/
theorem exists_level_empty
    (hwmin : ∀ v, wmin ≤ w v) (hwmin_pos : 0 < wmin)
    (hrho : 0 ≤ rho) (hrho_lt : rho < 1)
    (hcontract : ∀ d, ∀ v ∈ level child d r,
      ∑ x ∈ child v, w x ≤ rho * w v) :
    ∃ D, level child D r = ∅ := by
  have hwr : 0 < w r := lt_of_lt_of_le hwmin_pos (hwmin r)
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one
    (show 0 < wmin / w r from div_pos hwmin_pos hwr) hrho_lt
  refine ⟨D, ?_⟩
  have hlt : rho ^ D * w r < wmin := (lt_div_iff₀ hwr).mp hD
  have hcard := card_mul_wmin_le hwmin hwmin_pos hrho hcontract D
  by_contra hne
  have hpos : 1 ≤ (level child D r).card :=
    Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hne)
  have hge : wmin ≤ ((level child D r).card : ℚ) * wmin := by
    have h1 : (1 : ℚ) ≤ (level child D r).card := by exact_mod_cast hpos
    calc wmin = 1 * wmin := (one_mul _).symm
      _ ≤ ((level child D r).card : ℚ) * wmin :=
          mul_le_mul_of_nonneg_right h1 hwmin_pos.le
  linarith

/-- (4) One bounded depth works simultaneously for any finite set
of roots. -/
theorem exists_uniform_level_empty
    (hwmin : ∀ v, wmin ≤ w v) (hwmin_pos : 0 < wmin)
    (hrho : 0 ≤ rho) (hrho_lt : rho < 1)
    (hcontract : ∀ r, ∀ d, ∀ v ∈ level child d r,
      ∑ x ∈ child v, w x ≤ rho * w v)
    (roots : Finset α) :
    ∃ D, ∀ r ∈ roots, level child D r = ∅ := by
  induction roots using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a roots ha ih =>
      obtain ⟨D₁, hD₁⟩ := exists_level_empty hwmin hwmin_pos hrho
        hrho_lt (hcontract a)
      obtain ⟨D₂, hD₂⟩ := ih
      refine ⟨max D₁ D₂, fun r hr => ?_⟩
      rw [Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact level_eq_empty_of_le (le_max_left _ _) hD₁
      · exact level_eq_empty_of_le (le_max_right _ _) (hD₂ r hr)

end Criterion

section Sharpness

/-- The successor chain: every level from `0` is a singleton. -/
theorem level_chain (d : ℕ) :
    level (fun n : ℕ => {n + 1}) d 0 = {d} := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [level_succ, ih]
      simp

/-- Sharpness in `rho`: with `rho = 1`, unit weights and `wmin = 1`
satisfy every hypothesis except `rho < 1`, yet no level is empty. -/
theorem chain_rho_one :
    (∀ v : ℕ, (1 : ℚ) ≤ (fun _ => 1) v)
      ∧ (∀ d, ∀ v ∈ level (fun n : ℕ => {n + 1}) d 0,
          ∑ x ∈ (fun n : ℕ => ({n + 1} : Finset ℕ)) v,
              (fun _ => (1 : ℚ)) x
            ≤ 1 * (fun _ => (1 : ℚ)) v)
      ∧ ∀ d, (level (fun n : ℕ => {n + 1}) d 0).card = 1 := by
  refine ⟨fun _ => le_refl 1, ?_, fun d => by rw [level_chain]; simp⟩
  intro d v _
  simp

/-- Sharpness in `wmin`: with weights `(1/2) ^ n` and `rho = 1/2`
the contraction holds with equality, but no positive `wmin` bounds
all weights below, and no level is empty. -/
theorem chain_no_wmin :
    (∀ d, ∀ v ∈ level (fun n : ℕ => {n + 1}) d 0,
        ∑ x ∈ (fun n : ℕ => ({n + 1} : Finset ℕ)) v,
            (fun n => (1 / 2 : ℚ) ^ n) x
          ≤ (1 / 2) * (fun n => (1 / 2 : ℚ) ^ n) v)
      ∧ (∀ wmin : ℚ, 0 < wmin →
          ¬ ∀ v : ℕ, wmin ≤ (1 / 2 : ℚ) ^ v)
      ∧ ∀ d, (level (fun n : ℕ => {n + 1}) d 0).card = 1 := by
  refine ⟨?_, ?_, fun d => by rw [level_chain]; simp⟩
  · intro d v _
    simp [pow_succ]
  · intro wmin hwmin hall
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hwmin
      (show (1 / 2 : ℚ) < 1 by norm_num)
    exact absurd (hall n) (not_le.mpr hn)

end Sharpness

end TypedPotentialSpectral

#print axioms TypedPotentialSpectral.level_weight_le
#print axioms TypedPotentialSpectral.card_mul_wmin_le
#print axioms TypedPotentialSpectral.exists_level_empty
#print axioms TypedPotentialSpectral.exists_uniform_level_empty
#print axioms TypedPotentialSpectral.chain_rho_one
#print axioms TypedPotentialSpectral.chain_no_wmin
