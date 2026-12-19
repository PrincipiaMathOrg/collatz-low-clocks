import Mathlib

/-! Kraft survivor / König dichotomy interface (lean-93ece029baac).

Abstract finite-frontier core only: frontier nodes carry dyadic Kraft
weights `2^(-depth)`, paid mass plus survivor mass `p` equals `1`,
a finite cover (empty frontier) holds iff `p = 0` for positive
weights, and the `beta`-potential is antitone in `beta` with value
the Kraft sum at `beta = 2`.  Identification with the concrete B15
survivor tree, branching bounds and any Collatz conclusion remain
unproved inputs. -/

namespace KraftSurvivor

open Finset

/-- Dyadic Kraft weight of a frontier node at depth `d`. -/
def weight (d : ℕ) : ℚ := (1 / 2) ^ d

theorem weight_pos (d : ℕ) : 0 < weight d := by
  unfold weight; positivity

/-- Survivor mass `p`: total Kraft weight of the frontier. -/
def survivor {ι : Type*} (frontier : Finset ι) (depth : ι → ℕ) : ℚ :=
  ∑ i ∈ frontier, weight (depth i)

theorem survivor_nonneg {ι : Type*} (frontier : Finset ι) (depth : ι → ℕ) :
    0 ≤ survivor frontier depth :=
  Finset.sum_nonneg fun i _ => le_of_lt (weight_pos _)

/-- Finite cover iff empty frontier: survivor mass vanishes
    exactly when there is no frontier node. -/
theorem survivor_eq_zero_iff {ι : Type*} (frontier : Finset ι)
    (depth : ι → ℕ) :
    survivor frontier depth = 0 ↔ frontier = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty hne
    have hle : weight (depth i) ≤ survivor frontier depth :=
      Finset.single_le_sum (fun j _ => le_of_lt (weight_pos (depth j))) hi
    rw [h] at hle
    exact not_lt_of_ge hle (weight_pos _)
  · intro h
    rw [h]
    rfl

/-- Paid + survivor dichotomy: if paid mass is defined by the
    Kraft identity `paid + p = 1`, then a finite cover
    (empty frontier) holds iff `paid = 1`, and a nonempty
    frontier forces `paid < 1`. -/
theorem paid_eq_one_iff_empty {ι : Type*} (frontier : Finset ι)
    (depth : ι → ℕ) {paid : ℚ}
    (hkraft : paid + survivor frontier depth = 1) :
    paid = 1 ↔ frontier = ∅ := by
  rw [← survivor_eq_zero_iff frontier depth]
  constructor <;> intro h <;> linarith

theorem paid_lt_one_of_nonempty {ι : Type*} {frontier : Finset ι}
    (hne : frontier.Nonempty) (depth : ι → ℕ) {paid : ℚ}
    (hkraft : paid + survivor frontier depth = 1) :
    paid < 1 := by
  have hpos : 0 < survivor frontier depth := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos (fun j _ => weight_pos (depth j)) ⟨i, hi⟩
  linarith

theorem paid_le_one {ι : Type*} (frontier : Finset ι) (depth : ι → ℕ)
    {paid : ℚ} (hkraft : paid + survivor frontier depth = 1) :
    paid ≤ 1 := by
  have := survivor_nonneg frontier depth
  linarith

/-- Splitting a frontier node into two children at depth `d+1`
    preserves Kraft mass: `2^(-d) = 2^(-(d+1)) + 2^(-(d+1))`.
    This is the local König/frontier refinement step. -/
theorem weight_split (d : ℕ) :
    weight d = weight (d + 1) + weight (d + 1) := by
  unfold weight
  rw [pow_succ]
  ring

/-- `beta`-potential of the frontier. -/
def potential {ι : Type*} (frontier : Finset ι) (depth : ι → ℕ)
    (beta : ℚ) : ℚ :=
  ∑ i ∈ frontier, (1 / beta) ^ depth i

/-- At `beta = 2` the potential is the Kraft survivor mass. -/
theorem potential_two {ι : Type*} (frontier : Finset ι) (depth : ι → ℕ) :
    potential frontier depth 2 = survivor frontier depth := rfl

/-- Potential threshold monotonicity: larger `beta` gives a
    smaller potential, so `{beta | potential ≤ c}` is upward
    closed above any positive threshold. -/
theorem potential_antitone {ι : Type*} (frontier : Finset ι)
    (depth : ι → ℕ) {b b' : ℚ} (hb : 0 < b) (h : b ≤ b') :
    potential frontier depth b' ≤ potential frontier depth b := by
  unfold potential
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀
  · exact le_of_lt (one_div_pos.mpr (lt_of_lt_of_le hb h))
  · exact one_div_le_one_div_of_le hb h

theorem potential_le_of_le {ι : Type*} (frontier : Finset ι)
    (depth : ι → ℕ) {b b' c : ℚ} (hb : 0 < b) (h : b ≤ b')
    (hc : potential frontier depth b ≤ c) :
    potential frontier depth b' ≤ c :=
  le_trans (potential_antitone frontier depth hb h) hc

/-- Exact dyadic sanity values. -/
theorem sanity :
    weight 0 = 1 ∧ weight 1 + weight 1 = 1
      ∧ weight 2 + weight 2 + weight 1 = 1 := by
  norm_num [weight]

end KraftSurvivor
