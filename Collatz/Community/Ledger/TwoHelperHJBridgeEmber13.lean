-- * Two-helper H/J bridge for the guarded row-314 comparison at B = 82 + 4831838208 t.
-- Source: tcejvan19, findings n-2a36a26214. This rebuilds the pinned statement of
-- ryansandford's standalone draft (findings n-69d872d497); the original path
-- Collatz/Community/Ledger/TwoHelperHJBridge.lean was landed by ryansandford, so
-- this independent rebuild lands under a new name. The `run` evaluator and its
-- two private lemmas `eval`/`stable` are replicated from the landed
-- TriplingTiedUniformInterval.
--
-- With the shortcut T (even n ↦ n/2, odd n ↦ (3n+1)/2), U = 9B−1, H = 64B, J = 8U:
--   T^6 H = B, T^3 J = U, T^29 U = 182 + 3^21 t,
--   T^35 (9H−1) = T^32 (9J−1) = 533 + 3^22 t.
-- For any shortcut-invariant P and Q x := (P x ↔ P (9x−1)): Q H ∧ Q J ⇒ Q B,
-- neither alone (abstract propositional sharpness), Below + both cheap ⇒ Q B,
-- and exactly one arm reaching forces ¬Below ∨ max (rank H) (rank J) ≥ rank B.
-- Path/rank/Below are explicit hypotheses; neither row-314 callback is discharged.
import Collatz.Community.Ledger.TriplingTiedUniformInterval
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.TwoHelperHJBridgeEmber13
open Function
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

/-- The bridge buyer B = 82 + 9·2^29 t (82 mod 2304). -/
def B (t : ℕ) : ℕ := 82 + 4831838208 * t

/-- The upper arm U = 9B − 1. -/
def U (t : ℕ) : ℕ := 9 * B t - 1

/-- Helper H = 64B, reaching B in 6 shortcut steps. -/
def H (t : ℕ) : ℕ := 64 * B t

/-- Helper J = 8U, reaching U in 3 shortcut steps. -/
def J (t : ℕ) : ℕ := 8 * U t

theorem B_mod_2304 (t : ℕ) : B t % 2304 = 82 := by
  unfold B
  omega

theorem B_pos (t : ℕ) : 0 < B t := by
  unfold B
  omega

/-- Replicated from the private `eval` in TriplingTiedUniformInterval. -/
theorem run_eval (n y m q : ℕ) :
    shortcutStep^[n] (y + 2 ^ n * m * q) =
      (TriplingTiedUniformInterval.run n y (2 ^ n * m)).1 +
        (TriplingTiedUniformInterval.run n y (2 ^ n * m)).2 * q := by
  induction n generalizing y m with
  | zero => simp [TriplingTiedUniformInterval.run]
  | succ n ih =>
    have ar : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by
      rw [pow_succ']; ring
    have step := shortcutStep_add_double y (2 ^ n * m * q)
    rw [iterate_succ_apply, ar, show 2 * (2 ^ n * m) * q = 2 * (2 ^ n * m * q) by ring, step]
    by_cases e : y % 2 = 0
    · have even := Nat.even_iff.mpr e
      simp only [TriplingTiedUniformInterval.run, e, ite_true, even, shortcutStep, one_mul,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih _ _
    · have ne : ¬ Even y := fun hy => e (Nat.even_iff.mp hy)
      have st : 3 * (2 * (2 ^ n * m)) / 2 = 2 ^ n * (3 * m) := by
        rw [show 3 * (2 * (2 ^ n * m)) = (2 ^ n * (3 * m)) * 2 by ring,
          Nat.mul_div_cancel _ (by decide : 0 < 2)]
      simp only [TriplingTiedUniformInterval.run, ite_eq_right e, shortcutStep,
        ite_eq_right ne, st]
      rw [show 3 * (2 ^ n * m * q) = 2 ^ n * (3 * m) * q by ring]
      exact ih _ _

/-- Replicated from the private `stable` in TriplingTiedUniformInterval. -/
theorem stable {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply]
    exact (hp n).trans (ih _)

theorem contact_H (t : ℕ) : shortcutStep^[6] (H t) = B t := by
  have hf : H t = 5248 + 2 ^ 6 * 4831838208 * t := by
    have hp6 : (2 : ℕ) ^ 6 = 64 := by norm_num
    unfold H B
    rw [hp6]
    omega
  have hr1 : (TriplingTiedUniformInterval.run 6 5248 (2 ^ 6 * 4831838208)).1 = 82 := by
    decide
  have hr2 : (TriplingTiedUniformInterval.run 6 5248 (2 ^ 6 * 4831838208)).2 =
      4831838208 := by
    decide
  calc shortcutStep^[6] (H t) = 82 + 4831838208 * t := by
        rw [hf, run_eval, hr1, hr2]
    _ = B t := rfl

theorem contact_J (t : ℕ) : shortcutStep^[3] (J t) = U t := by
  have hf : J t = 5896 + 2 ^ 3 * (2 ^ 29 * 81) * t := by
    have hp3 : (2 : ℕ) ^ 3 = 8 := by norm_num
    have hp29 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
    unfold J U B
    rw [hp3, hp29]
    omega
  have hr1 : (TriplingTiedUniformInterval.run 3 5896 (2 ^ 3 * (2 ^ 29 * 81))).1 = 737 := by
    decide
  have hr2 : (TriplingTiedUniformInterval.run 3 5896 (2 ^ 3 * (2 ^ 29 * 81))).2 =
      2 ^ 29 * 81 := by
    decide
  calc shortcutStep^[3] (J t) = 737 + 2 ^ 29 * 81 * t := by
        rw [hf, run_eval, hr1, hr2]
    _ = U t := by
        have hp29 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
        unfold U B
        rw [hp29]
        omega

theorem contact_U29 (t : ℕ) : shortcutStep^[29] (U t) = 182 + 3 ^ 21 * t := by
  have hf : U t = 737 + 2 ^ 29 * 81 * t := by
    have hp29 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
    unfold U B
    rw [hp29]
    omega
  have hr1 : (TriplingTiedUniformInterval.run 29 737 (2 ^ 29 * 81)).1 = 182 := by
    decide
  have hr2 : (TriplingTiedUniformInterval.run 29 737 (2 ^ 29 * 81)).2 = 3 ^ 21 := by
    decide
  rw [hf, run_eval, hr1, hr2]

theorem contact_upperH (t : ℕ) :
    shortcutStep^[35] (9 * H t - 1) = 533 + 3 ^ 22 * t := by
  have hf : 9 * H t - 1 = 47231 + 2 ^ 35 * 81 * t := by
    have hp35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
    unfold H B
    rw [hp35]
    omega
  have hr1 : (TriplingTiedUniformInterval.run 35 47231 (2 ^ 35 * 81)).1 = 533 := by
    decide
  have hr2 : (TriplingTiedUniformInterval.run 35 47231 (2 ^ 35 * 81)).2 = 3 ^ 22 := by
    decide
  rw [hf, run_eval, hr1, hr2]

theorem contact_upperJ (t : ℕ) :
    shortcutStep^[32] (9 * J t - 1) = 533 + 3 ^ 22 * t := by
  have hf : 9 * J t - 1 = 53063 + 2 ^ 32 * 729 * t := by
    have hp32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    unfold J U B
    rw [hp32]
    omega
  have hr1 : (TriplingTiedUniformInterval.run 32 53063 (2 ^ 32 * 729)).1 = 533 := by
    decide
  have hr2 : (TriplingTiedUniformInterval.run 32 53063 (2 ^ 32 * 729)).2 = 3 ^ 22 := by
    decide
  rw [hf, run_eval, hr1, hr2]

theorem contact_upper_eq (t : ℕ) :
    shortcutStep^[35] (9 * H t - 1) = shortcutStep^[32] (9 * J t - 1) := by
  rw [contact_upperH, contact_upperJ]

/-- The comparison predicate at x for a shortcut-invariant label P. -/
def Q (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9 * x - 1)

theorem q_of_qH_qJ {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hH : Q P (H t)) (hJ : Q P (J t)) : Q P (B t) := by
  have e1 : P (H t) ↔ P (B t) := by
    have h := stable hp 6 (H t)
    rwa [contact_H] at h
  have e2 : P (9 * H t - 1) ↔ P (9 * J t - 1) := by
    have a := stable hp 35 (9 * H t - 1)
    have b := stable hp 32 (9 * J t - 1)
    rw [contact_upperH] at a
    rw [contact_upperJ] at b
    exact a.trans b.symm
  have e3 : P (J t) ↔ P (U t) := by
    have h := stable hp 3 (J t)
    rwa [contact_J] at h
  have hH' : P (H t) ↔ P (9 * H t - 1) := hH
  have hJ' : P (J t) ↔ P (9 * J t - 1) := hJ
  show P (B t) ↔ P (U t)
  exact e1.symm.trans (hH'.trans (e2.trans (hJ'.symm.trans e3)))

/-- Abstract sharpness: Q H alone does not force Q B (values on the three
contact classes are independent propositions in this propositional model). -/
theorem qH_alone_not_imp_abstract :
    ∃ b c u : Prop, (b ↔ c) ∧ ¬ (b ↔ u) :=
  ⟨True, True, False, Iff.rfl, by simp⟩

/-- Abstract sharpness: Q J alone does not force Q B. -/
theorem qJ_alone_not_imp_abstract :
    ∃ b c u : Prop, (u ↔ c) ∧ ¬ (b ↔ u) :=
  ⟨False, True, True, Iff.rfl, by simp⟩

/-- Both helpers are strictly cheaper than B iff both funded Path predicates hold,
given the explicit per-helper price↔Path hypotheses. -/
theorem both_cheap_iff_both_path {rank : ℕ → ℕ} {PathH PathJ : Prop} {t : ℕ}
    (hH : rank (H t) < rank (B t) ↔ PathH)
    (hJ : rank (J t) < rank (B t) ↔ PathJ) :
    (rank (H t) < rank (B t) ∧ rank (J t) < rank (B t)) ↔ (PathH ∧ PathJ) :=
  ⟨fun h => ⟨hH.1 h.1, hJ.1 h.2⟩, fun h => ⟨hH.2 h.1, hJ.2 h.2⟩⟩

/-- Specialisation at rank B = 2·previous + 1 (the live rank of the bridge buyer). -/
theorem both_cheap_iff_both_path_prev {rank : ℕ → ℕ} {PathH PathJ : Prop}
    {A t : ℕ} (hrB : rank (B t) = 2 * A + 1)
    (hH : rank (H t) < rank (B t) ↔ PathH)
    (hJ : rank (J t) < rank (B t) ↔ PathJ) :
    (rank (H t) < 2 * A + 1 ∧ rank (J t) < 2 * A + 1) ↔ (PathH ∧ PathJ) := by
  have h := both_cheap_iff_both_path hH hJ
  rwa [hrB] at h

/-- Below at B plus both helpers cheaper pays the comparison Q B. -/
theorem qB_of_below_both {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {rank : ℕ → ℕ} (t : ℕ)
    (hBelow : ∀ c, rank c < rank (B t) → Q P c)
    (hH : rank (H t) < rank (B t)) (hJ : rank (J t) < rank (B t)) :
    Q P (B t) :=
  q_of_qH_qJ hp t (hBelow _ hH) (hBelow _ hJ)

/-- Obstacle alternative: if exactly one helper arm reaches P, then either Below
fails at B or the dearer helper costs at least rank B. No third option. -/
theorem obstacle_exactly_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {rank : ℕ → ℕ} (t : ℕ)
    (hxor : (P (H t) ∧ ¬ P (J t)) ∨ (¬ P (H t) ∧ P (J t))) :
    (¬ ∀ c, rank c < rank (B t) → Q P c) ∨
      max (rank (H t)) (rank (J t)) ≥ rank (B t) := by
  by_cases hBelow : ∀ c, rank c < rank (B t) → Q P c
  · by_cases hcheap : rank (H t) < rank (B t) ∧ rank (J t) < rank (B t)
    · exfalso
      have hQB : P (B t) ↔ P (U t) :=
        qB_of_below_both hp t hBelow hcheap.1 hcheap.2
      have e1 : P (B t) ↔ P (H t) := by
        have h := stable hp 6 (H t)
        rw [contact_H] at h
        exact h.symm
      have e3 : P (J t) ↔ P (U t) := by
        have h := stable hp 3 (J t)
        rwa [contact_J] at h
      have heq : P (H t) ↔ P (J t) := e1.symm.trans (hQB.trans e3.symm)
      rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (heq.1 h1)
      · exact h1 (heq.2 h2)
    · right
      omega
  · left
    exact hBelow

/-- Reaching 1 by shortcut iteration. -/
def ReachesOne (n : ℕ) : Prop := ∃ k, shortcutStep^[k] n = 1

theorem reachesOne_invariant (n : ℕ) :
    ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have hn : n = 1 := by simpa using hk
      subst hn
      exact ⟨1, by decide⟩
    | succ k =>
      refine ⟨k, ?_⟩
      rw [Function.iterate_succ_apply] at hk
      exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hk

/-- The obstacle alternative at P = ReachesOne. -/
theorem obstacle_reachesOne {rank : ℕ → ℕ} (t : ℕ)
    (hxor : (ReachesOne (H t) ∧ ¬ ReachesOne (J t)) ∨
      (¬ ReachesOne (H t) ∧ ReachesOne (J t))) :
    (¬ ∀ c, rank c < rank (B t) → Q ReachesOne c) ∨
      max (rank (H t)) (rank (J t)) ≥ rank (B t) :=
  obstacle_exactly_one (P := ReachesOne) reachesOne_invariant t hxor

end CollatzConjecture.TwoHelperHJBridgeEmber13
