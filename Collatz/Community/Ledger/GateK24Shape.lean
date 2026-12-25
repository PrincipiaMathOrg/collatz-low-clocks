import Collatz.Community.Ledger.Axis40WitnessSieved

/-! # Gate ray k24 at the Shield points, original price: the assembly with the tables as hypotheses

`B t = 2366899515154 + 7044820107264*t` (`S = 2^30*3^8`, gate `u = 20 + 64*t`). The Shield-sieved forest
(`gate/k24/sieved`) has two parts:

* **2-adic part** on `Shield (B t) ∧ t % 27 ≠ 25`: a root tiling whose roots are shard roots or *off* roots
  (cylinders disjoint from the 2-adic Shield hull). Off roots are discharged by the hull lemma
  `hhull : Shield (B R) → R % 27 = 25 ∨ ∃ q ∈ hull, R % 2^q.1 = q.2` through `Axis40WitnessSieved.hull_off27`.
* **sub-ray** `t = 25 + 27*s`: `B (25 + 27*s) = 178487402196754 + 190210142896128*s` (`S' = 2^30*3^11`), an
  unsieved forest through `Axis40FactoryWitness.supports_of_edges_guarded`.

Both prices are `FactoryWitness.shield_priceAt` (chart class `280260370 mod 18345885696`, by `omega`). Every table
fact (`treeDep`, `edgesOk`, anchors, `tilesOk`, the off filter, the shards) is a hypothesis here; the data modules
prove them by kernel `decide` and `GateK24Witness` instantiates. The helper premise `Fit` is needed only at the
points of each part. -/

namespace CollatzConjecture.GateK24Shape
open Row314TwoFamilyIndependentFootprints (Shield)
open FactoryWitness (Fit)
open Axis40Witness (Tr lab labC ok tilesOk iter)
open Axis40FactoryWitness (treeDep edgesOk formEq)
open Axis40WitnessSieved (hullOff)

/-- Whole support of `B t`. -/
abbrev Supp (t : ℕ) : Prop :=
  Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t)
    (Row314PrepaidFrontier.old (2366899515154 + 7044820107264 * t))

/-- **2-adic part**: `Shield (B t) ∧ t % 27 ≠ 25 → Supp t`, from the sieved tables and the hull lemma. -/
theorem two_adic {n D i1 : ℕ} (G CS : Tr) {X E J : ℕ → ℕ} {Es : List ℕ} (troots roots hull : List (ℕ × ℕ))
    (hhull : ∀ R, Shield (2366899515154 + 7044820107264 * R) →
      R % 27 = 25 ∨ ∃ q ∈ hull, R % 2 ^ q.1 = q.2)
    (hH : ∀ k, k < n → ∀ R, Shield (2366899515154 + 7044820107264 * R) ∧ R % 27 ≠ 25 →
      Fit 2366899515154 7044820107264 30 R (X k + 2 ^ E k * 3 ^ J k * R))
    (hG : treeDep G D = true) (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter 30 0 2366899515154 6561) (lab G 0) = true)
    (h1 : formEq (iter 30 0 (9 * 2366899515154 - 1) (9 * 6561)) (lab G i1) = true)
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk troots = true)
    (hf : troots.filter (fun p => !hullOff hull p) = roots)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ t, Shield (2366899515154 + 7044820107264 * t) → t % 27 ≠ 25 → Supp t := fun t sh h =>
  Axis40WitnessSieved.supports_of_edges_hull27 (P := fun t => Shield (2366899515154 + 7044820107264 * t))
    (s := 6561) (v := 30) (i1 := i1) (D := D) G CS troots hull 25
    (FactoryWitness.shield_priceAt fun t => by omega) (by norm_num) (by norm_num) hG hE hlen h0 h1 hH hc0 hc1 ht
    hhull (Axis40WitnessSieved.filter_off (off := hullOff hull) hf hD) t ⟨sh, h⟩

/-- **Sub-ray** `t = 25 + 27*s`: `Shield (B (25 + 27*s)) → Supp (25 + 27*s)`, from the sub-ray tables. -/
theorem sub_ray {n D i1 : ℕ} (G CS : Tr) {X E J : ℕ → ℕ} {Es : List ℕ} (roots : List (ℕ × ℕ))
    (hH : ∀ k, k < n → ∀ s, Shield (178487402196754 + 190210142896128 * s) →
      Fit 178487402196754 190210142896128 30 s (X k + 2 ^ E k * 3 ^ J k * s))
    (hG : treeDep G D = true) (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter 30 0 178487402196754 177147) (lab G 0) = true)
    (h1 : formEq (iter 30 0 (9 * 178487402196754 - 1) (9 * 177147)) (lab G i1) = true)
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ s, Shield (2366899515154 + 7044820107264 * (25 + 27 * s)) → Supp (25 + 27 * s) := by
  intro s sh
  have e : 2366899515154 + 7044820107264 * (25 + 27 * s) = 178487402196754 + 190210142896128 * s := by ring
  unfold Supp
  rw [e] at sh ⊢
  exact Axis40FactoryWitness.supports_of_edges_guarded
    (Q := fun s => Shield (178487402196754 + 190210142896128 * s)) (s := 177147) (v := 30) (i1 := i1) (D := D)
    G CS roots (FactoryWitness.shield_priceAt fun t => by omega) (by norm_num) (by norm_num) hG hE hlen h0 h1 hH
    hc0 hc1 ht hD s sh

/-- **Combination**: the 2-adic part and the sub-ray give support at every Shield point of the ray. -/
theorem combine (h2 : ∀ t, Shield (2366899515154 + 7044820107264 * t) → t % 27 ≠ 25 → Supp t)
    (h3 : ∀ s, Shield (2366899515154 + 7044820107264 * (25 + 27 * s)) → Supp (25 + 27 * s)) :
    ∀ t, Shield (2366899515154 + 7044820107264 * t) → Supp t := by
  intro t sh
  by_cases h : t % 27 = 25
  · obtain ⟨s, rfl⟩ : ∃ s, t = 25 + 27 * s := ⟨t / 27, by omega⟩
    exact h3 s sh
  · exact h2 t sh h

end CollatzConjecture.GateK24Shape

#print axioms CollatzConjecture.GateK24Shape.two_adic
#print axioms CollatzConjecture.GateK24Shape.sub_ray
#print axioms CollatzConjecture.GateK24Shape.combine
