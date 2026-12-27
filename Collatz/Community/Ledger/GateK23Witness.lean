import Collatz.Community.Ledger.Axis40WitnessSieved
import Collatz.Community.Ledger.GateK23Pack13

section
/-! # Gate ray k23 at the Shield points, original price: the assembly with the tables as hypotheses

`B t = 605694488338 + 3522410053632*t` (`S = 2^29*3^8`). The Shield-sieved forest (`gate/k23/sieved`) has two parts:

* **2-adic part** on `Shield (B t) ∧ t % 27 ≠ 10`: a root tiling whose roots are shard roots or *off* roots
  (cylinders disjoint from the 2-adic Shield hull). Off roots are discharged by the hull lemma
  `hhull : Shield (B R) → R % 27 = 10 ∨ ∃ q ∈ hull, R % 2^q.1 = q.2` through `Axis40WitnessSieved.hull_off27`.
* **sub-ray** `t = 10 + 27*s`: `B (10 + 27*s) = 35829795024658 + 95105071448064*s` (`S' = 2^29*3^11`), an
  unsieved forest through `Axis40FactoryWitness.supports_of_edges_guarded`.

Both prices are `FactoryWitness.shield_priceAt` (chart class `280260370 mod 18345885696`, by `omega`) at `e = 30`;
the label normal forms are the `29`-step ones (`v = v2(S) = 29`). Every table fact (`treeDep`, `edgesOk`,
anchors, `tilesOk`, the off filter, the shards) is a hypothesis here; the data modules prove them by kernel `decide`
and `GateK23Witness` instantiates. The helper premise `Fit` is needed only at the points of each part. -/

namespace CollatzConjecture.GateK23Shape
open Row314TwoFamilyIndependentFootprints (Shield)
open FactoryWitness (Fit)
open Axis40Witness (Tr lab labC ok tilesOk iter)
open Axis40FactoryWitness (treeDep edgesOk formEq)
open Axis40WitnessSieved (hullOff)

/-- Whole support of `B t`. -/
abbrev Supp (t : ℕ) : Prop :=
  Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)
        (Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t))

/-- **2-adic part**: `Shield (B t) ∧ t % 27 ≠ 10 → Supp t`, from the sieved tables and the hull lemma. -/
theorem two_adic {n D i1 : ℕ} (G CS : Tr) {X E J : ℕ → ℕ} {Es : List ℕ} (troots roots hull : List (ℕ × ℕ))
    (hhull : ∀ R, Shield (605694488338 + 3522410053632 * R) →
      R % 27 = 10 ∨ ∃ q ∈ hull, R % 2 ^ q.1 = q.2)
    (hH : ∀ k, k < n → ∀ R, Shield (605694488338 + 3522410053632 * R) ∧ R % 27 ≠ 10 →
      Fit 605694488338 3522410053632 30 R (X k + 2 ^ E k * 3 ^ J k * R))
    (hG : treeDep G D = true) (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter 29 0 605694488338 6561) (lab G 0) = true)
    (h1 : formEq (iter 29 0 (9 * 605694488338 - 1) (9 * 6561)) (lab G i1) = true)
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk troots = true)
    (hf : troots.filter (fun p => !hullOff hull p) = roots)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ t, Shield (605694488338 + 3522410053632 * t) → t % 27 ≠ 10 → Supp t := fun t sh h =>
  Axis40WitnessSieved.supports_of_edges_hull27 (P := fun t => Shield (605694488338 + 3522410053632 * t))
    (s := 6561) (v := 29) (i1 := i1) (D := D) G CS troots hull 10
    (FactoryWitness.shield_priceAt fun t => by omega) (by norm_num) (by norm_num) hG hE hlen h0 h1 hH hc0 hc1 ht
    hhull (Axis40WitnessSieved.filter_off (off := hullOff hull) hf hD) t ⟨sh, h⟩

/-- **Sub-ray** `t = 10 + 27*s`: `Shield (B (10 + 27*s)) → Supp (10 + 27*s)`, from the sub-ray tables. -/
theorem sub_ray {n D i1 : ℕ} (G CS : Tr) {X E J : ℕ → ℕ} {Es : List ℕ} (roots : List (ℕ × ℕ))
    (hH : ∀ k, k < n → ∀ s, Shield (35829795024658 + 95105071448064 * s) →
      Fit 35829795024658 95105071448064 30 s (X k + 2 ^ E k * 3 ^ J k * s))
    (hG : treeDep G D = true) (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (iter 29 0 35829795024658 177147) (lab G 0) = true)
    (h1 : formEq (iter 29 0 (9 * 35829795024658 - 1) (9 * 177147)) (lab G i1) = true)
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ s, Shield (605694488338 + 3522410053632 * (10 + 27 * s)) → Supp (10 + 27 * s) := by
  intro s sh
  have e : 605694488338 + 3522410053632 * (10 + 27 * s) = 35829795024658 + 95105071448064 * s := by ring
  unfold Supp
  rw [e] at sh ⊢
  exact Axis40FactoryWitness.supports_of_edges_guarded
    (Q := fun s => Shield (35829795024658 + 95105071448064 * s)) (s := 177147) (v := 29) (i1 := i1) (D := D)
    G CS roots (FactoryWitness.shield_priceAt fun t => by omega) (by norm_num) (by norm_num) hG hE hlen h0 h1 hH
    hc0 hc1 ht hD s sh

/-- **Combination**: the 2-adic part and the sub-ray give support at every Shield point of the ray. -/
theorem combine (h2 : ∀ t, Shield (605694488338 + 3522410053632 * t) → t % 27 ≠ 10 → Supp t)
    (h3 : ∀ s, Shield (605694488338 + 3522410053632 * (10 + 27 * s)) → Supp (10 + 27 * s)) :
    ∀ t, Shield (605694488338 + 3522410053632 * t) → Supp t := by
  intro t sh
  by_cases h : t % 27 = 10
  · obtain ⟨s, rfl⟩ : ∃ s, t = 10 + 27 * s := ⟨t / 27, by omega⟩
    exact h3 s sh
  · exact h2 t sh h

end CollatzConjecture.GateK23Shape

#print axioms CollatzConjecture.GateK23Shape.two_adic
#print axioms CollatzConjecture.GateK23Shape.sub_ray
#print axioms CollatzConjecture.GateK23Shape.combine
end

/-! # Gate ray k23 at every Shield point, original price (`e = 30`)

`B t = 605694488338 + 3522410053632*t` (`S = 2^29*3^8`). The Shield-sieved forest `gate/k23/sieved`, encoded over the landed
Axis40 checker:

* 2-adic part (`t % 27 ≠ 10`): 40,536 chain leaves in 394 shard roots plus 1,062 off roots (`GateK23Witness`:
  20,201-label table, 15,123 helpers `GateK23Helpers`); off roots by `hullOff` against the 117-cylinder hull.
* sub-ray `t = 10 + 27*s`: 25,248 chain leaves in 186 shard roots (`GateK23SubWitness`: 16,215-label table,
  11,902 helpers `GateK23SubHelpers`) (re-derived on the pool restricted to labels `a < 2^75`, which the 96-bit word needs).

`supports_of_hull` takes the hull lemma `hhull` (HS's `GateShieldHull.hull_sound_k23`, same statement and same
hull list) and the helper premises `Fit` at the points of each part as explicit hypotheses. -/

namespace CollatzConjecture.GateK23
open Row314TwoFamilyIndependentFootprints (Shield)

/-- **Gate ray k23, every Shield point**, from the hull lemma and the helper premises. -/
theorem supports_of_hull
    (hhull : ∀ R, Shield (605694488338 + 3522410053632 * R) →
      R % 27 = 10 ∨ ∃ q ∈ GateK23Witness.hull, R % 2 ^ q.1 = q.2)
    (hH : ∀ k, k < 15123 → ∀ R, Shield (605694488338 + 3522410053632 * R) ∧ R % 27 ≠ 10 →
      FactoryWitness.Fit 605694488338 3522410053632 30 R
        (GateK23Helpers.X k + 2 ^ GateK23Helpers.E k * 3 ^ GateK23Helpers.J k * R))
    (hH' : ∀ k, k < 11902 → ∀ s, Shield (35829795024658 + 95105071448064 * s) →
      FactoryWitness.Fit 35829795024658 95105071448064 30 s
        (GateK23SubHelpers.X k + 2 ^ GateK23SubHelpers.E k * 3 ^ GateK23SubHelpers.J k * s)) :
    ∀ t, Shield (605694488338 + 3522410053632 * t) →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)
        (Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)) :=
  GateK23Shape.combine
    (GateK23Shape.two_adic (n := 15123) (D := 11) (i1 := 8) GateK23Witness.G GateK23Witness.CS
      (X := GateK23Helpers.X) (E := GateK23Helpers.E) (J := GateK23Helpers.J)
      GateK23Witness.troots GateK23Witness.roots GateK23Witness.hull hhull hH
      GateK23Witness.G_dep GateK23Witness.Es_ok GateK23Witness.Es_length GateK23Witness.G_form0
      GateK23Witness.G_form8 GateK23Witness.G_lab0_comp GateK23Witness.G_lab8_comp GateK23Witness.troots_tile
      GateK23Witness.troots_filter GateK23Witness.all_ok)
    (GateK23Shape.sub_ray (n := 11902) (D := 10) (i1 := 20) GateK23SubWitness.G GateK23SubWitness.CS
      (X := GateK23SubHelpers.X) (E := GateK23SubHelpers.E) (J := GateK23SubHelpers.J)
      GateK23SubWitness.roots hH'
      GateK23SubWitness.G_dep GateK23SubWitness.Es_ok GateK23SubWitness.Es_length GateK23SubWitness.G_form0
      GateK23SubWitness.G_form20 GateK23SubWitness.G_lab0_comp GateK23SubWitness.G_lab20_comp
      GateK23SubWitness.roots_tile GateK23SubWitness.all_ok)

/-- `supports_of_hull` from the unguarded helper premises `Ready` of both helper tables. -/
theorem supports_of_ready
    (hhull : ∀ R, Shield (605694488338 + 3522410053632 * R) →
      R % 27 = 10 ∨ ∃ q ∈ GateK23Witness.hull, R % 2 ^ q.1 = q.2)
    (hR : GateK23Helpers.Ready) (hR' : GateK23SubHelpers.Ready) :
    ∀ t, Shield (605694488338 + 3522410053632 * t) →
      Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)
        (Row314PrepaidFrontier.old (605694488338 + 3522410053632 * t)) :=
  supports_of_hull hhull (fun k hk R _ => by have h := hR k hk R; unfold GateK23Helpers.Y at h; exact h)
    (fun k hk s _ => by have h := hR' k hk s; unfold GateK23SubHelpers.Y at h; exact h)

end CollatzConjecture.GateK23

#print axioms CollatzConjecture.GateK23.supports_of_hull
#print axioms CollatzConjecture.GateK23.supports_of_ready
