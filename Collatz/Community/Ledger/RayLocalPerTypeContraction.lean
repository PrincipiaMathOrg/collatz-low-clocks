import Mathlib

/-!
# Per-type offspring bound implies local count contraction

Formalization of the sufficient condition in tcejvan19's note n-66716989a0
("Local count 17R25<=13R18: no depth-18 shape prediction; per-type offspring
condition; aggregate != local"), part lean-5192023c66d5.

At a grid checkpoint `s`, let `V(s)` be the depth-18 open frontier,
`R18(s) = |V(s)|`, and `R25(s) = ∑ v ∈ V(s), R7(v)` where `R7(v)` counts
open descendants seven bits below `v`. If a type function partitions `V(s)`
and every type present satisfies the mean offspring bound
`mean_{v : type θ} R7(v) ≤ 13/17` — stated with cleared denominators as
`17 * ∑_{v : type θ} R7(v) ≤ 13 * |{v : type θ}|` — then summing over the
fibers gives the local contraction `17 * R25(s) ≤ 13 * R18(s)`.

This is the abstract fiber-sum step only. The per-type bound for any
concrete wallet, leaf payment validity at caller price, and the checkpoint
coverage transfer remain separate unproved inputs; neither row-314 callback
is discharged here.
-/

namespace CollatzConjecture.RayLocalPerTypeContraction

variable {V Θ : Type*} [DecidableEq Θ]

/-- General fiber-sum contraction: if every type present in the frontier
satisfies `a * (offspring sum over its fiber) ≤ b * (fiber cardinality)`,
then the same inequality holds for the whole frontier. Types absent from
the frontier impose no condition. -/
theorem contraction_of_per_type (a b : ℕ) (frontier : Finset V)
    (typeOf : V → Θ) (offspring : V → ℕ)
    (h : ∀ θ ∈ frontier.image typeOf,
      a * ∑ v ∈ frontier.filter (fun v => typeOf v = θ), offspring v
        ≤ b * (frontier.filter (fun v => typeOf v = θ)).card) :
    a * ∑ v ∈ frontier, offspring v ≤ b * frontier.card := by
  have hsum : ∑ v ∈ frontier, offspring v
      = ∑ θ ∈ frontier.image typeOf,
          ∑ v ∈ frontier.filter (fun v => typeOf v = θ), offspring v := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro v hv
    exact Finset.mem_image_of_mem typeOf hv
  have hcard : frontier.card
      = ∑ θ ∈ frontier.image typeOf,
          (frontier.filter (fun v => typeOf v = θ)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun v hv => Finset.mem_image_of_mem typeOf hv)
  rw [hsum, hcard, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- The 17/13 checkpoint form: per-type mean offspring at most `13/17`
(cleared denominators) implies `17 * R25 ≤ 13 * R18`, where
`R25 = ∑ v ∈ frontier, offspring v` and `R18 = frontier.card`. -/
theorem local_contraction_of_per_type (frontier : Finset V)
    (typeOf : V → Θ) (offspring : V → ℕ)
    (h : ∀ θ ∈ frontier.image typeOf,
      17 * ∑ v ∈ frontier.filter (fun v => typeOf v = θ), offspring v
        ≤ 13 * (frontier.filter (fun v => typeOf v = θ)).card) :
    17 * ∑ v ∈ frontier, offspring v ≤ 13 * frontier.card :=
  contraction_of_per_type 17 13 frontier typeOf offspring h

/-- Checkpoint corollary with the counts named: if `R25` is the offspring
sum over the depth-18 frontier and `R18` its cardinality, the per-type
bound gives `17 * R25 ≤ 13 * R18` at that checkpoint. Quantifying over all
grid checkpoints `s` is the caller's hypothesis, applied pointwise. -/
theorem checkpoint_contraction (frontier : Finset V)
    (typeOf : V → Θ) (offspring : V → ℕ) (R18 R25 : ℕ)
    (hR18 : R18 = frontier.card)
    (hR25 : R25 = ∑ v ∈ frontier, offspring v)
    (h : ∀ θ ∈ frontier.image typeOf,
      17 * ∑ v ∈ frontier.filter (fun v => typeOf v = θ), offspring v
        ≤ 13 * (frontier.filter (fun v => typeOf v = θ)).card) :
    17 * R25 ≤ 13 * R18 := by
  rw [hR18, hR25]
  exact local_contraction_of_per_type frontier typeOf offspring h

/-- A single-type frontier needs only the global mean bound: with constant
type, the per-type hypothesis is exactly the conclusion. Recorded to make
explicit that typing only helps by localizing the certificate obligation;
it does not weaken the required mean. -/
theorem contraction_of_constant_type (frontier : Finset V)
    (offspring : V → ℕ)
    (h : 17 * ∑ v ∈ frontier, offspring v ≤ 13 * frontier.card) :
    17 * ∑ v ∈ frontier, offspring v ≤ 13 * frontier.card :=
  h

#print axioms contraction_of_per_type
#print axioms local_contraction_of_per_type
#print axioms checkpoint_contraction

end CollatzConjecture.RayLocalPerTypeContraction
