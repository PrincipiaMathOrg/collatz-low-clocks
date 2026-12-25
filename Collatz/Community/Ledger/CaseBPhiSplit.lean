-- CaseBPhiSplit.lean  (DRAFT ONLY -- not checked, not submitted)
-- Sections 3 and 6 of design-assembly-w6.md: slope (profitability) lemmas
-- for first-contact classes i = 0, 1, 3+r, and the phi-split / grouping
-- lemmas for the quadratic Kraft combine.
--
-- ⚠ IMPORTS UNVERIFIED.  Grounded facts used:
--   * SparseBlockKraftCount.lean header comment gives its landed path as
--     Collatz/Community/Ledger/SparseBlockKraftCount.lean, namespace
--     CollatzConjecture.SparseBlockKraftCount, containing affine_bound,
--     even_bound, blockB, blockB_pos, blockB_lower, profitable_of_paying.
--   * lean/QuadraticKraft.lean: namespace CollatzConjecture.QuadraticKraft,
--     phi, wt, phi_cons, phi_eq, sum_phi_le_one, slope_corollary.
--     Its landed module path is NOT known from the files read.
--   * lean/CaseBTrajectory.lean: namespace CollatzConjecture.CaseBTrajectory,
--     step_one, step_three_add_add_one.  Landed module path NOT known.
--   * shortcutStep / shortcutOddCount / shortcutOddCount_le are used
--     unqualified inside SparseBlockKraftCount, so they live in the root or
--     CollatzConjecture namespace; assumed visible here.
-- Replace the three imports below with the real landed paths before checking.
import Mathlib.Tactic
import Collatz.Community.Ledger.SparseBlockKraftCount
import Collatz.Community.Ledger.QuadraticKraft
import Collatz.Community.Ledger.CaseBTrajectory

namespace CollatzConjecture.CaseBPhiSplit

open Function Finset
open CollatzConjecture.SparseBlockKraftCount
  (affine_bound even_bound blockB blockB_pos blockB_lower)
open CollatzConjecture.QuadraticKraft (phi phi_cons phi_eq sum_phi_le_one)
open CollatzConjecture.CaseBTrajectory (step_one step_three_add_add_one)

set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

/-!
## 5. Phi split lemmas (design §6)

`phi` is QuadraticKraft's weight (`false ↦ 1/4`, `true ↦ 3/4`,
`phi w = 3 ^ (w.count true) / 4 ^ w.length`, `sum_phi_le_one` for
prefix-free sets).  Prefix-free is always in the form
`∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y`, matching `sum_phi_le_one`.
-/

theorem phi_nonneg (w : List Bool) : 0 ≤ phi w := by
  rw [phi_eq]; positivity

theorem phi_pos (w : List Bool) : 0 < phi w := by
  rw [phi_eq]; positivity

/-- `phi` is multiplicative over append: `phi (w₁ ++ w₂) = phi w₁ * phi w₂`.
(Also immediate from `phi_eq` + count/length append; induction is shorter.) -/
theorem phi_append (w₁ w₂ : List Bool) :
    phi (w₁ ++ w₂) = phi w₁ * phi w₂ := by
  induction w₁ with
  | nil => simp [phi]
  | cons b t ih =>
    rw [List.cons_append, phi_cons, phi_cons, ih]
    ring

/-- Head-`false` prefix-free sets have `phi`-sum `≤ 1/4` (the `i = 1`
class, design §6): `phi w = (1/4) * phi w.tail`, tails are prefix-free,
apply `sum_phi_le_one`.  Adapted from QuadraticKraft's (private)
`sum_phi_le_one_aux` head-split argument. -/
theorem sum_phi_head_false_le (S : Finset (List Bool))
    (hpf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y)
    (hhead : ∀ w ∈ S, w.head? = some false) :
    ∑ w ∈ S, phi w ≤ 1 / 4 := by
  have hcons : ∀ w ∈ S, w = false :: w.tail := by
    intro w hw
    have h := hhead w hw
    cases w with
    | nil => simp at h
    | cons c t =>
      have hc : c = false := by simpa using h
      subst hc
      rfl
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.tail = y.tail → x = y := by
    intro x hx y hy hxy
    rw [hcons x hx, hcons y hy, hxy]
  have hpfT : ∀ x ∈ S.image List.tail, ∀ y ∈ S.image List.tail,
      x ≠ y → ¬ x <+: y := by
    intro x hx y hy hxy hpre
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht⟩ := hpre
    have hne : w ≠ v := by
      intro h
      apply hxy
      rw [h]
    exact hpf w hw v hv hne ⟨t, by rw [hcons w hw, hcons v hv]; simp [ht]⟩
  have hsum : ∑ w ∈ S, phi w
      = (1 / 4) * ∑ t ∈ S.image List.tail, phi t := by
    calc ∑ w ∈ S, phi w = ∑ w ∈ S, (1 / 4) * phi w.tail :=
          Finset.sum_congr rfl fun w hw => by
            rw [hcons w hw]
            rfl
      _ = (1 / 4) * ∑ w ∈ S, phi w.tail := by rw [Finset.mul_sum]
      _ = (1 / 4) * ∑ t ∈ S.image List.tail, phi t := by
            -- ⚠ CHECK: `Finset.sum_image` hypothesis form (as used in
            -- QuadraticKraft.lean, so this should be right).
            rw [Finset.sum_image hinj]
  have hle := sum_phi_le_one (S.image List.tail) hpfT
  linarith

/-- Split a word at its `k`-th `true`: `w = w₁ ++ w₂` with
`w₁.count true = k`, and `w₁` either empty (`k = 0`) or ending in `true`
(stated as `w₁ = u ++ [true]`, which is what the §7 bridge consumes;
`w₁.getLast? = some true` follows).  Design §6 uses `k = r + 1`. -/
theorem exists_split_at_true_count (w : List Bool) (k : ℕ)
    (hk : k ≤ w.count true) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₁.count true = k
      ∧ (k = 0 ∧ w₁ = [] ∨ ∃ u, w₁ = u ++ [true]) := by
  induction w generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨[], [], rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | cons b t ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨[], b :: t, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · cases b with
      | false =>
        have hcount : (false :: t).count true = t.count true := by simp
        rw [hcount] at hk
        obtain ⟨w₁, w₂, ht, hc, hlast⟩ := ih k hk
        refine ⟨false :: w₁, w₂, by simp [ht], by simp [hc], ?_⟩
        rcases hlast with ⟨hk0', -⟩ | ⟨u, hu⟩
        · exact absurd hk0' hk0
        · exact Or.inr ⟨false :: u, by simp [hu]⟩
      | true =>
        have hcount : (true :: t).count true = t.count true + 1 := by simp
        rw [hcount] at hk
        by_cases hk1 : k = 1
        · subst hk1
          exact ⟨[true], t, rfl, by simp, Or.inr ⟨[], rfl⟩⟩
        · obtain ⟨w₁, w₂, ht, hc, hlast⟩ := ih (k - 1) (by omega)
          refine ⟨true :: w₁, w₂, by simp [ht], ?_, ?_⟩
          · have hcount' : (true :: w₁).count true = w₁.count true + 1 := by
              simp
            omega
          · rcases hlast with ⟨hk0', -⟩ | ⟨u, hu⟩
            · omega
            · exact Or.inr ⟨true :: u, by simp [hu]⟩

/-- Grouping lemma (design §6): if every `w ∈ S` splits as
`w = (split w).1 ++ (split w).2`, then
`∑ w ∈ S, phi w ≤ ∑ w₁ ∈ image of first components, phi w₁`.
Proof: group by `w₁ = (split w).1` (`Finset.sum_fiberwise_of_maps_to`);
on each fibre `phi w = phi w₁ * phi (split w).2`, the residuals
`{(split w).2}` are prefix-free (a prefix relation between residuals
lifts to one between the `w`'s, since they share the prefix `w₁`), so
the inner sum is `phi w₁ * (residual sum) ≤ phi w₁`. -/
theorem sum_phi_split_le (S : Finset (List Bool))
    (hpf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y)
    (split : List Bool → List Bool × List Bool)
    (hsplit : ∀ w ∈ S, w = (split w).1 ++ (split w).2) :
    ∑ w ∈ S, phi w
      ≤ ∑ w₁ ∈ S.image (fun w => (split w).1), phi w₁ := by
  classical
  have hgroup : ∑ w ∈ S, phi w
      = ∑ w₁ ∈ S.image (fun w => (split w).1),
          ∑ w ∈ S.filter (fun w => (split w).1 = w₁), phi w := by
    -- ⚠ CHECK: name/signature of `Finset.sum_fiberwise_of_maps_to`:
    -- `(∀ x ∈ s, g x ∈ t) → ∑ y ∈ t, ∑ x ∈ s.filter (g · = y), f x
    --   = ∑ x ∈ s, f x`.  Fallback: `Finset.sum_biUnion` over the fibres
    -- with pairwise disjointness, or induction on `S`.
    exact (Finset.sum_fiberwise_of_maps_to
      (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩) phi).symm
  rw [hgroup]
  apply Finset.sum_le_sum
  intro w₁ _
  set F := S.filter (fun w => (split w).1 = w₁) with hF
  set R := F.image (fun w => (split w).2) with hR
  have hinj : ∀ x ∈ F, ∀ y ∈ F, (split x).2 = (split y).2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨hxS, hx1⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hy1⟩ := Finset.mem_filter.mp hy
    rw [hsplit x hxS, hsplit y hyS, hx1, hy1, hxy]
  have hpfR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ x <+: y := by
    intro x hx y hy hxy hpre
    obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hwS, hw1⟩ := Finset.mem_filter.mp hwF
    obtain ⟨hvS, hv1⟩ := Finset.mem_filter.mp hvF
    obtain ⟨t, ht⟩ := hpre
    have hne : w ≠ v := by
      intro h
      apply hxy
      rw [h]
    have hpreS : w <+: v := by
      refine ⟨t, ?_⟩
      rw [hsplit w hwS, hsplit v hvS, hw1, hv1]
      simp [List.append_assoc, ht]
    exact hpf w hwS v hvS hne hpreS
  have hinner : ∑ w ∈ F, phi w = phi w₁ * ∑ u ∈ R, phi u := by
    calc ∑ w ∈ F, phi w = ∑ w ∈ F, phi w₁ * phi (split w).2 :=
          Finset.sum_congr rfl fun w hw => by
            obtain ⟨hwS, hw1⟩ := Finset.mem_filter.mp hw
            nth_rewrite 1 [hsplit w hwS]; rw [hw1, phi_append]
      _ = phi w₁ * ∑ w ∈ F, phi (split w).2 := by rw [Finset.mul_sum]
      _ = phi w₁ * ∑ u ∈ R, phi u := by rw [Finset.sum_image hinj]
  rw [hinner]
  calc phi w₁ * ∑ u ∈ R, phi u ≤ phi w₁ * 1 :=
        mul_le_mul_of_nonneg_left (sum_phi_le_one R hpfR) (phi_nonneg w₁)
    _ = phi w₁ := mul_one _

/-- The `i = 3 + r` form (design §6): for a prefix-free, head-`false` set
`S` in which every word has at least `r + 1` `true`s, there is a set `W₁`
of split prefixes — each with exactly `r + 1` `true`s, ending in `true`,
head `false`, and a prefix of some `w ∈ S` (the data the §7 bridge
needs) — with `∑ w ∈ S, phi w ≤ ∑ w₁ ∈ W₁, phi w₁`. -/
theorem sum_phi_split_at_count_le (S : Finset (List Bool))
    (hpf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y)
    (r : ℕ) (hcount : ∀ w ∈ S, r + 1 ≤ w.count true)
    (hhead : ∀ w ∈ S, w.head? = some false) :
    ∃ W₁ : Finset (List Bool),
      (∀ w₁ ∈ W₁, w₁.count true = r + 1
        ∧ (∃ u, w₁ = u ++ [true])
        ∧ w₁.head? = some false
        ∧ ∃ w ∈ S, w₁ <+: w)
      ∧ ∑ w ∈ S, phi w ≤ ∑ w₁ ∈ W₁, phi w₁ := by
  classical
  have hex : ∀ w : List Bool, ∃ w₁ w₂, w ∈ S →
      w = w₁ ++ w₂ ∧ w₁.count true = r + 1 ∧ ∃ u, w₁ = u ++ [true] := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨w₁, w₂, hw12, hc, hlast⟩ :=
        exists_split_at_true_count w (r + 1) (hcount w hw)
      rcases hlast with ⟨h0, -⟩ | ⟨u, hu⟩
      · omega
      · exact ⟨w₁, w₂, fun _ => ⟨hw12, hc, u, hu⟩⟩
    · exact ⟨[], [], fun h => absurd h hw⟩
  choose f g hfg using hex
  refine ⟨S.image f, ?_, ?_⟩
  · intro w₁ hw₁
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨hw12, hc, u, hu⟩ := hfg w hwS
    refine ⟨hc, ⟨u, hu⟩, ?_, ⟨w, hwS, ⟨g w, hw12.symm⟩⟩⟩
    have hheadw := hhead w hwS
    rw [hw12] at hheadw
    cases hf : f w with
    | nil => simp [hf] at hc
    | cons b t =>
      -- ⚠ CHECK: `head? ((b :: t) ++ g w)` reduces to `some b` under `simpa`.
      simpa [hf] using hheadw
  · -- ⚠ CHECK: image of `fun w => ((f w, g w)).1` vs image of `f`
    -- (defeq, but `simpa` may be needed).
    simpa using sum_phi_split_le S hpf (fun w => (f w, g w))
      (fun w hw => (hfg w hw).1)


end CollatzConjecture.CaseBPhiSplit
