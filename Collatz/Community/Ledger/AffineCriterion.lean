import Collatz.Community.Ledger.AffineCriterionBase
import Collatz.Community.Ledger.AffineCriterionFlux
import Collatz.Community.Ledger.AffineCriterionSteer
import Collatz.Community.Ledger.AffineCriterionBasin
import Collatz.Community.Ledger.AffineCriterionTransfer
import Collatz.Community.Ledger.AffineCriterionEquidist

/-!
# General Elementary Affine Bidirectionality Criterion

Formalization of Matthew Hart's standalone affine criterion (`n-e3606f461d`,
reviewed in `n-ec8cde2a57`), generalizing `Collatz.Ledger.PowerHartRay` from
ternary power rays to arbitrary positive-slope integer affine forms `P, Q`.

## Main Theorems

* `hart_affine_same_norm`: if `P.norm = Q.norm`, any finitely-defective binary
  label agrees on `P` and `Q` on a tail.
* `hart_affine_bidirectionality`: if `P.norm ≠ Q.norm`, there exists `B : ℕ`
  depending only on `(P, Q)` such that for every finitely-defective binary
  label `g` with both colors having positive upper density, BOTH orientations
  of disagreement occur more than `X / (log X)^B` times on infinitely many
  dyadic octaves `X = 2^k`.
* `collatz_of_affine_rare_orientation`: for any `P, Q` with `P.norm ≠ Q.norm`,
  there exists `B : ℕ` such that rareness `O(2^k / (log 2^k)^B)` of either
  orientation of `ReachesOne` on dyadic octaves implies both official open
  steps `NoNontrivialCycle ∧ NoDivergentOrbit`.
* `collatz_of_affine_one_way_forward` / `collatz_of_affine_one_way_backward`:
  for any `P, Q` with `P.norm ≠ Q.norm` and any cutoff `N₀`, either one-way
  tail implication between `ReachesOne (P.evalNat n)` and
  `ReachesOne (Q.evalNat n)` implies `NoNontrivialCycle ∧ NoDivergentOrbit`.
* `collatz_of_nat_affine_one_way` and `collatz_iff_nat_affine_one_way`:
  natural-number form for `a * n + b` vs `c * n + d`, plus the concrete
  corollary for `19683 * n + 2021` vs `19683 * n + 2024`.

No nontrivial one-way implication or Collatz proof is claimed; this file
establishes the logical equivalence and bidirectionality criterion itself.
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- An odd-slope affine form is already normalized (`P.norm = P`). -/
theorem AffineForm.norm_of_odd {P : AffineForm} (ho : P.a % 2 = 1) : P.norm = P := by
  unfold AffineForm.norm
  rw [dite_eq_right (by omega)]

/-- Part 1 of Hart's Theorem: identical odd-slope normalizations imply eventual agreement. -/
theorem hart_affine_same_norm {g : ℕ → Bool} (hdef : HasFinDefects g)
    {P Q : AffineForm} (heq : P.norm = Q.norm) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, g (P.evalNat n) = g (Q.evalNat n) :=
  AffineForm.same_norm_eventually_eq hdef heq

/-- **Hart's General Affine Bidirectionality Theorem (`n-e3606f461d`, Theorem (1)).**
For any two positive-slope integer affine forms `P, Q` with distinct odd-slope
normalizations `P.norm ≠ Q.norm`, there exists `B : ℕ` depending ONLY on `(P, Q)`
such that for every finitely-defective binary label `g` whose two colors both
have positive upper density, BOTH orientations of disagreement exceed
`2^k / (log (2^k))^B` on infinitely many dyadic octaves `X = 2^k`. -/
theorem hart_affine_bidirectionality (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ B : ℕ, ∀ {g : ℕ → Bool},
      HasFinDefects g → HasPosUpperDensity g true → HasPosUpperDensity g false →
      (∀ k₀ : ℕ, ∃ k ≥ k₀,
        ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B <
          (orientCount g P Q true false (2 ^ k) : ℝ)) ∧
      (∀ k₀ : ℕ, ∃ k ≥ k₀,
        ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B <
          (orientCount g P Q false true (2 ^ k) : ℝ)) := by
  obtain ⟨hs⟩ := exists_steering_guarantee P Q hne
  obtain ⟨B, hB⟩ := exists_exponent_summable_adj hs
  refine ⟨B, fun {g} hdef h1 h0 => ?_⟩
  have heq : OddModEquidist g := oddModEquidist_of_transfer transfer_decay hdef
  constructor
  · by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hdy : RareOrientDyadic g P Q true false B :=
      ⟨max k₀ 2, le_max_right _ _, fun k hk => by
        simpa using hk₀ k (le_trans (le_max_left _ _) hk)⟩
    have htf : RareOrient g P Q true false B := hdy.toRareOrient
    have hft : RareOrient g P Q false true B := both_orientations_rare hdef heq P Q B htf
    exact not_both_pos_upper_density_of_summable_adj hdef (hB hdef htf hft) h1 h0
  · by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hdy : RareOrientDyadic g P Q false true B :=
      ⟨max k₀ 2, le_max_right _ _, fun k hk => by
        simpa using hk₀ k (le_trans (le_max_left _ _) hk)⟩
    have hft : RareOrient g P Q false true B := hdy.toRareOrient
    have htf : RareOrient g P Q true false B := both_orientations_rare_symm hdef heq P Q B hft
    exact not_both_pos_upper_density_of_summable_adj hdef (hB hdef htf hft) h1 h0

/-- Quantitative Collatz criterion: rareness of either orientation on dyadic octaves
implies both official open steps `NoNontrivialCycle ∧ NoDivergentOrbit`. -/
theorem collatz_of_affine_rare_orientation (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ B : ℕ,
      (RareOrientDyadic reachesOneBool P Q true false B →
        NoNontrivialCycle ∧ NoDivergentOrbit) ∧
      (RareOrientDyadic reachesOneBool P Q false true B →
        NoNontrivialCycle ∧ NoDivergentOrbit) := by
  obtain ⟨B, hB⟩ := hart_affine_bidirectionality P Q hne
  have hdef : HasFinDefects reachesOneBool := ⟨1, reachesOneBool_finDefect⟩
  refine ⟨B, ?_, ?_⟩
  · intro hrare
    by_contra hbad
    obtain ⟨h1, h0⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
    obtain ⟨k₀, _, hk₀⟩ := hrare
    obtain ⟨k, hk, hlt⟩ := (hB hdef h1 h0).1 k₀
    have hle := hk₀ k hk
    push_cast at hlt hle
    linarith
  · intro hrare
    by_contra hbad
    obtain ⟨h1, h0⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
    obtain ⟨k₀, _, hk₀⟩ := hrare
    obtain ⟨k, hk, hlt⟩ := (hB hdef h1 h0).2 k₀
    have hle := hk₀ k hk
    push_cast at hlt hle
    linarith

private theorem reachesOneBool_eq_true_iff (n : ℕ) :
    reachesOneBool n = true ↔ ReachesOne n := by
  classical
  unfold reachesOneBool
  simp

private theorem reachesOneBool_eq_false_iff (n : ℕ) :
    reachesOneBool n = false ↔ ¬ReachesOne n := by
  classical
  unfold reachesOneBool
  simp

/-- **Collatz One-Way Tail Criterion (forward direction).**
For any `P, Q` with `P.norm ≠ Q.norm` and any tail cutoff `N₀`,
`(∀ n ≥ N₀, ReachesOne (P.evalNat n) → ReachesOne (Q.evalNat n))`
implies both Collatz open steps. -/
theorem collatz_of_affine_one_way_forward {P Q : AffineForm} (hne : P.norm ≠ Q.norm)
    (N₀ : ℕ) (h : ∀ n ≥ N₀, ReachesOne (P.evalNat n) → ReachesOne (Q.evalNat n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨B, hfwd, _⟩ := collatz_of_affine_rare_orientation P Q hne
  apply hfwd
  refine ⟨max N₀ 2, le_max_right _ _, fun k hk => ?_⟩
  have hzero : orientCount reachesOneBool P Q true false (2 ^ k) = 0 := by
    unfold orientCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn ⟨hp, hq⟩
    have hge : N₀ ≤ n := by
      have h2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      have hN₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
      have hnlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
      omega
    exact (reachesOneBool_eq_false_iff _).mp hq
      (h n hge ((reachesOneBool_eq_true_iff _).mp hp))
  rw [hzero, Nat.cast_zero]
  have hlog : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_pos
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) hk)
    exact_mod_cast (show 1 < 2 ^ k by omega)
  positivity

/-- **Collatz One-Way Tail Criterion (backward direction).**
For any `P, Q` with `P.norm ≠ Q.norm` and any tail cutoff `N₀`,
`(∀ n ≥ N₀, ReachesOne (Q.evalNat n) → ReachesOne (P.evalNat n))`
implies both Collatz open steps. -/
theorem collatz_of_affine_one_way_backward {P Q : AffineForm} (hne : P.norm ≠ Q.norm)
    (N₀ : ℕ) (h : ∀ n ≥ N₀, ReachesOne (Q.evalNat n) → ReachesOne (P.evalNat n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_affine_one_way_forward hne.symm N₀ h

/-- **Natural-number convenience form of the Collatz one-way affine criterion.**
For any `a, c > 0`, `b, d : ℕ` whose odd-slope normalizations differ, and any
cutoff `N₀`, `∀ n ≥ N₀, ReachesOne (a * n + b) → ReachesOne (c * n + d)`
implies both Collatz open steps. -/
theorem collatz_of_nat_affine_one_way {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℕ)
    (hne : (AffineForm.mk a (b : ℤ) ha).norm ≠ (AffineForm.mk c (d : ℤ) hc).norm)
    (N₀ : ℕ)
    (h : ∀ n ≥ N₀, ReachesOne (a * n + b) → ReachesOne (c * n + d)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply collatz_of_affine_one_way_forward hne N₀
  intro n hn hp
  have hP : (AffineForm.mk a (b : ℤ) ha).evalNat n = a * n + b := by
    unfold AffineForm.evalNat AffineForm.eval
    norm_cast
  have hQ : (AffineForm.mk c (d : ℤ) hc).evalNat n = c * n + d := by
    unfold AffineForm.evalNat AffineForm.eval
    norm_cast
  rw [hQ]
  exact h n hn (hP ▸ hp)

/-- Equivalence form for positive natural affine progressions `a * n + b` and `c * n + d`. -/
theorem collatz_iff_nat_affine_one_way {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℕ)
    (hne : (AffineForm.mk a (b : ℤ) ha).norm ≠ (AffineForm.mk c (d : ℤ) hc).norm)
    (N₀ : ℕ) (hpos : 0 < c * N₀ + d) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ n ≥ N₀, ReachesOne (a * n + b) → ReachesOne (c * n + d)) := by
  refine ⟨fun ⟨hcyl, hdiv⟩ n hn _ => ?_, collatz_of_nat_affine_one_way ha hc b d hne N₀⟩
  have hqn : 0 < c * n + d := by
    have : c * N₀ ≤ c * n := Nat.mul_le_mul_left c hn
    omega
  exact collatz_of_open_steps hcyl hdiv (c * n + d) hqn

/-- Concrete example from `n-e3606f461d` / `n-90f18669db`: either one-way
implication between `19683 * n + 2021` and `19683 * n + 2024` on any tail is
equivalent to both Collatz open steps. -/
theorem collatz_iff_2021_to_2024 (N₀ : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ n ≥ N₀, ReachesOne (19683 * n + 2021) → ReachesOne (19683 * n + 2024)) := by
  have hne : (AffineForm.mk 19683 2021 (by decide)).norm ≠
      (AffineForm.mk 19683 2024 (by decide)).norm := by
    rw [AffineForm.norm_of_odd (by decide), AffineForm.norm_of_odd (by decide)]
    intro h
    have hb := congrArg AffineForm.b h
    norm_num at hb
  exact collatz_iff_nat_affine_one_way (by decide) (by decide) 2021 2024 hne N₀ (by omega)

#print axioms hart_affine_same_norm
#print axioms hart_affine_bidirectionality
#print axioms collatz_of_affine_rare_orientation
#print axioms collatz_of_affine_one_way_forward
#print axioms collatz_of_affine_one_way_backward
#print axioms collatz_of_nat_affine_one_way
#print axioms collatz_iff_nat_affine_one_way
#print axioms collatz_iff_2021_to_2024

end CollatzConjecture.AffineCriterion
