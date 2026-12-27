import Collatz.Community.Ledger.FactoryWitnessSound
import Collatz.Community.Ledger.Ray40ChartClassSource

/-! # Factory witness soundness with a pointwise price

`FactoryWitnessSound` takes the buyer price `BuyerPrice A S e` on the whole family `B t = A + S*t`. On the two
3-adic neighbour rays of ray 40 the price holds only at Shield points (`Ray40ChartClassSource.shield_price`); off
Shield, `Ray40ChartClassSource.not_source` holds and no certificate is needed. This module restates the conclusion
pointwise: under `BuyerPriceAt Q A S e` (price at the points `Q t`) the same data give
`∀ R, Q R → Supports old (A+S*R) (old (A+S*R))`.

* `old_priced_at` is the landed `old_priced` at the one-point family `A' = A+S*t`, `S' = 0`.
* `supports_at` is `leaf_sound`/`shard_sound`/`assembly` at one `R`, from the landed buyer-independent
  `Ray40Witness.tiles_sound`, `cover_sound`, `chain_sound`.
* `Fit` carries no price or Shield content, so the helper premise of `labelsSoundFit_of_edges` stays `∀ R`.
* `shield_priceAt`: the pointwise price `Q t := Shield (A+S*t)` on the chart class `280260370 mod 18345885696`,
  from `shield_price`; `nb1_priceAt`/`nb2_priceAt` for `A = 12934129676050`, `19978949783314`,
  `S = 2^30*3^9` (`nb(e,n) = B(n+1)`). -/

namespace CollatzConjecture.FactoryWitness

open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Ray40Witness (Tr lab labC labS labA leaf ok tilesOk)

/-- The buyer's closed-form original price at the points `t` with `Q t`. -/
def BuyerPriceAt (Q : ℕ → Prop) (A S e : ℕ) : Prop :=
  ∀ t, Q t → Row314PrepaidFrontier.old (A+S*t) = Row314CostedPointed.K*(2^e*(A+S*t))

theorem buyerPrice_iff_at {A S e : ℕ} : BuyerPrice A S e ↔ BuyerPriceAt (fun _ => True) A S e :=
  ⟨fun h t _ => h t, fun h t => h t trivial⟩

/-- `old_priced` at one point: the landed lemma for the one-point family `A+S*t + 0*u`. -/
theorem old_priced_at {Q : ℕ → Prop} {A S e : ℕ} (hp : BuyerPriceAt Q A S e) {t c : ℕ} (ht : Q t)
    (fit : Fit A S e t c) :
    0<c ∧ c%9=1 ∧ Row314PrepaidFrontier.old c<Row314PrepaidFrontier.old (A+S*t) := by
  have hp0 : BuyerPrice (A+S*t) 0 e := fun u => by
    rw [Nat.zero_mul, Nat.add_zero]; exact hp t ht
  obtain ⟨fl, five, nr, lt⟩ := fit
  have h := old_priced hp0 (t := 0) ⟨fl, five, nr, by rw [Nat.zero_mul, Nat.add_zero]; exact lt⟩
  rw [Nat.zero_mul, Nat.add_zero] at h
  exact h

/-- `LabelsSound` at one `R` (so `LabelsSound A S i1 G = ∀ R, LabelsSoundAt A S i1 G R`). -/
def LabelsSoundAt (A S i1 : ℕ) (G : Tr) (R : ℕ) : Prop := ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
  (∀ y, 0 < y → y % 9 = 1 → Row314PrepaidFrontier.old y < Row314PrepaidFrontier.old (A + S*R) → (P y ↔ P (9*y-1))) →
  (∀ i j, labC (lab G i) = labC (lab G j) → (P (labA (lab G i) + labS (lab G i) * R) ↔ P (labA (lab G j) + labS (lab G j) * R))) ∧
  (P (labA (lab G 0) + labS (lab G 0) * R) ↔ P (A + S*R)) ∧
  (P (labA (lab G i1) + labS (lab G i1) * R) ↔ P (9*(A + S*R) - 1))

/-- `labelsSound_of_fit` at one point `R` with `Q R`. -/
theorem labelsSound_at {Q : ℕ → Prop} {A S e i1 : ℕ} {G : Tr} (hp : BuyerPriceAt Q A S e)
    (h : LabelsSoundFit A S e i1 G) {R : ℕ} (hR : Q R) : LabelsSoundAt A S i1 G R := fun P inv below =>
  h R P inv fun y fit => by
    obtain ⟨pos, nine, lt⟩ := old_priced_at hp hR fit
    exact below y pos nine lt

/-- **Support at one `R`**: `LabelsSoundAt` at `R`, the anchors, the root tiling and one accepted shard per
root. -/
theorem supports_at {A S i1 R : ℕ} (G CS : Tr) (roots : List (ℕ × ℕ)) (h0 : labC (lab G 0) = 0)
    (h1 : labC (lab G i1) = 1) (hLS : LabelsSoundAt A S i1 G R) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) := by
  unfold tilesOk at ht
  split at ht
  · rename_i h
    obtain ⟨p, hp, hpR⟩ :=
      (Ray40Witness.tiles_sound 48 0 0 roots [] h).2 R (by rw [Nat.pow_zero, Nat.mod_one])
    obtain ⟨D, hok⟩ := hD p hp
    unfold ok at hok
    split at hok
    · rename_i h'
      obtain ⟨d, r, x, hl, hr⟩ := Ray40Witness.cover_sound G CS 48 p.1 p.2 D [] h' R hpR
      intro P inv below
      obtain ⟨hC, hB0, hBi1⟩ := hLS P inv below
      unfold leaf at hl
      obtain ⟨i, hi, hq⟩ := Ray40Witness.chain_sound G CS inv hr hC _ _ _ _ hl ⟨i1, h1, hBi1⟩
      exact hB0.symm.trans ((hC 0 i (by rw [h0, hi])).trans hq)
    · simp at hok
  · simp at ht

/-- **Pointwise factory soundness** (`hcert_of_shards_fit` with `BuyerPriceAt`). -/
theorem hcert_of_shards_fit_at {Q : ℕ → Prop} {A S e i1 : ℕ} (G CS : Tr) (roots : List (ℕ × ℕ))
    (hp : BuyerPriceAt Q A S e) (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1)
    (hLS : LabelsSoundFit A S e i1 G) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Q R → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) := fun _ hR =>
  supports_at G CS roots h0 h1 (labelsSound_at hp hLS hR) ht hD

/-- **Pointwise factory soundness from an edge table** (`supports_of_edges` with `BuyerPriceAt`; the other
premises are unchanged, `Fit` for the listed helpers still for every `R`). -/
theorem supports_of_edges_at {Q : ℕ → Prop} {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ}
    {Es : List ℕ} (roots : List (ℕ × ℕ)) (hp : BuyerPriceAt Q A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1)
    (ht : tilesOk roots = true) (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Q R → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) :=
  hcert_of_shards_fit_at G CS roots hp hc0 hc1
    (labelsSoundFit_of_edges hS hA hG hE hlen h0 h1 hH) ht hD

/-! ## Guarded helper premise: `Fit` only at the points `Q R` -/

/-- `labelsSoundFit_of_edges` at one point `R` with `Q R`, with `Fit` for the listed helpers only at the points
`Q R` (the landed `edges_equiv`, `edgesOk_cover`, `lab_mod`, `form_P`). -/
theorem labelsSoundAt_of_edges {Q : ℕ → Prop} {A S s v e i1 D n : ℕ} {G CS : Tr} {X E J : ℕ → ℕ}
    {Es : List ℕ} (hp : BuyerPriceAt Q A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Q R → Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R)) {R : ℕ} (hR : Q R) :
    LabelsSoundAt A S i1 G R := by
  intro P inv below
  have hl : ∀ k, k < n → (P (X k + 2 ^ E k * 3 ^ J k * R) ↔ P (9 * (X k + 2 ^ E k * 3 ^ J k * R) - 1)) :=
    fun k hk => by
      obtain ⟨pos, nine, lt⟩ := old_priced_at hp hR (hH k hk R hR)
      exact below _ pos nine lt
  have hall : ∀ i, i < 2 ^ (D + 4) → ∃ r, edgeOk G CS n X E J i r = true := fun i hi =>
    edgesOk_cover Es 0 hE i (Nat.zero_le _) (by rw [hlen]; omega)
  have heq := edges_equiv inv hl hall
  have hpos : 0 < 2 ^ (D + 4) := pow_pos (by norm_num) _
  refine ⟨fun i j hij => ?_, ?_, ?_⟩
  · rw [lab_mod hG i, lab_mod hG j] at hij ⊢
    have hi := heq (i % 2 ^ (D + 4)) (Nat.mod_lt _ hpos)
    have hj := heq (j % 2 ^ (D + 4)) (Nat.mod_lt _ hpos)
    have hh : hd G CS (i % 2 ^ (D + 4)) = hd G CS (j % 2 ^ (D + 4)) := by unfold hd; rw [hij]
    rw [hh] at hi
    exact hi.trans hj.symm
  · rw [form_P inv h0, hS]
  · rw [form_P inv h1, hS]
    have : 9 * A - 1 + 2 ^ v * (9 * s) * R = 9 * (A + 2 ^ v * s * R) - 1 := by
      have : 2 ^ v * (9 * s) * R = 9 * (2 ^ v * s * R) := by ring
      rw [this]
      generalize 2 ^ v * s * R = z
      omega
    rw [this]

/-- **Pointwise factory soundness from an edge table, guarded helper premise**: as `supports_of_edges_at`, with
`Fit` for the listed helpers needed only at the points `Q R`. -/
theorem supports_of_edges_guarded {Q : ℕ → Prop} {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ}
    {Es : List ℕ} (roots : List (ℕ × ℕ)) (hp : BuyerPriceAt Q A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Q R → Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1)
    (ht : tilesOk roots = true) (hD : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Q R → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) := fun _ hR =>
  supports_at G CS roots hc0 hc1 (labelsSoundAt_of_edges hp hS hA hG hE hlen h0 h1 hH hR) ht hD

/-! ## The pointwise price on the ray-40 chart class -/

/-- On the chart class `280260370 mod 18345885696`, the price holds at the Shield points (`shield_price`). -/
theorem shield_priceAt {A S : ℕ} (chart : ∀ t, (A + S*t) % 18345885696 = 280260370) :
    BuyerPriceAt (fun t => Shield (A + S*t)) A S 30 := fun t sh =>
  Ray40ChartClassSource.shield_price Extra (chart t) sh

/-- Neighbour `e = 1`: `nb(1,n) = B(n+1)`, `B t = 12934129676050 + 2^30*3^9*t`. -/
theorem nb1_priceAt :
    BuyerPriceAt (fun t => Shield (12934129676050 + 21134460321792*t)) 12934129676050 21134460321792 30 :=
  shield_priceAt fun t => by omega

/-- Neighbour `e = 2`: `nb(2,n) = B(n+1)`, `B t = 19978949783314 + 2^30*3^9*t`. -/
theorem nb2_priceAt :
    BuyerPriceAt (fun t => Shield (19978949783314 + 21134460321792*t)) 19978949783314 21134460321792 30 :=
  shield_priceAt fun t => by omega

end CollatzConjecture.FactoryWitness

#print axioms CollatzConjecture.FactoryWitness.old_priced_at
#print axioms CollatzConjecture.FactoryWitness.supports_at
#print axioms CollatzConjecture.FactoryWitness.hcert_of_shards_fit_at
#print axioms CollatzConjecture.FactoryWitness.supports_of_edges_at
#print axioms CollatzConjecture.FactoryWitness.supports_of_edges_guarded
#print axioms CollatzConjecture.FactoryWitness.nb1_priceAt
#print axioms CollatzConjecture.FactoryWitness.nb2_priceAt
