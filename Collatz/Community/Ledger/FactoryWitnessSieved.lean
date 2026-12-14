import Collatz.Community.Ledger.FactoryWitnessSound
import Collatz.Community.Ledger.FactoryWitnessPointwise

/-! # Factory witness soundness with off-`Q` roots (sieved forests)

`FactoryWitnessPointwise.supports_of_edges_guarded` needs one accepted shard for every root of the tiling. On a
family where only the points `Q R` (e.g. `Q R := Shield (A+S*R) ∧ R % 27 ≠ r`) must be supported, a root
cylinder `R % 2^dep = res` that contains no `Q` point needs no chain. This module lets each root carry either
a shard or an off-proof, selected by a Bool table `off`:

* `hD : ∀ p ∈ roots, off p = false → ∃ D, ok G CS p.1 p.2 D = true` (a shard, as before);
* `hoff : ∀ p ∈ roots, off p = true → ∀ R, R % 2^p.1 = p.2 → ¬ Q R` (no `Q` point on the root).

`tilesOk`, `tiles_sound`, `cover_sound`, `chain_sound` and `ok` are the landed ones, untouched.

* `sieve_of_cover`: the checker-free core (any covering family of 2-adic cylinders).
* `supports_of_edges_sieved`: `supports_of_edges_guarded` with the `off` table.
* `hullOff hull p`: decidable residue arithmetic, `p` is disjoint from every cylinder of `hull`.
  `hull_off` / `hull_off27` turn a `hull_sound` lemma (`Q R → R in some hull cylinder`, optionally
  `∨ R % 27 = r` with `Q R → R % 27 ≠ r`) into `hoff` for `off := hullOff hull`.
* `supports_of_edges_hull` / `supports_of_edges_hull27`: the combination; a concrete ray then needs only its
  `hull_sound` lemma and `decide` on the tables (`tilesOk roots`, and `filter_off` for the shard roots).
* `buyerPriceAt_sub`: `BuyerPriceAt` is antitone in `Q` (e.g. from `shield_priceAt` to `Shield ∧ R%27 ≠ r`). -/

namespace CollatzConjecture.FactoryWitness

open Ray40Witness (Tr lab labC labS labA leaf ok tilesOk)

/-! ## Checker-free core -/

/-- **Sieve core.** If the cylinders `roots` cover `ℕ`, every root either supports `T` on its cylinder
(`off p = false`) or has no `Q` point (`off p = true`), then `Q R → T R`. -/
theorem sieve_of_cover {Q T : ℕ → Prop} (roots : List (ℕ × ℕ)) (off : ℕ × ℕ → Bool)
    (hcov : ∀ R, ∃ p ∈ roots, R % 2 ^ p.1 = p.2)
    (hD : ∀ p ∈ roots, off p = false → ∀ R, R % 2 ^ p.1 = p.2 → T R)
    (hoff : ∀ p ∈ roots, off p = true → ∀ R, R % 2 ^ p.1 = p.2 → ¬ Q R) :
    ∀ R, Q R → T R := by
  intro R hR
  obtain ⟨p, hp, hpR⟩ := hcov R
  cases hof : off p
  · exact hD p hp hof R hpR
  · exact absurd hR (hoff p hp hof R hpR)

/-- An accepted root tiling covers every `R`. -/
theorem tilesOk_cover {roots : List (ℕ × ℕ)} (ht : tilesOk roots = true) :
    ∀ R, ∃ p ∈ roots, R % 2 ^ p.1 = p.2 := by
  intro R
  unfold tilesOk at ht
  split at ht
  · rename_i h
    exact (Ray40Witness.tiles_sound 48 0 0 roots [] h).2 R (by rw [Nat.pow_zero, Nat.mod_one])
  · simp at ht

/-- Shard roots from the Bool table: the roots with `off p = false` are the listed `shards`. -/
theorem filter_off {α : Type} {off : α → Bool} {P : α → Prop} {roots shards : List α}
    (hf : roots.filter (fun p => !off p) = shards) (hs : ∀ p ∈ shards, P p) :
    ∀ p ∈ roots, off p = false → P p := fun p hp hof =>
  hs p (hf ▸ List.mem_filter.mpr ⟨hp, by rw [hof]; rfl⟩)

/-! ## The sieved factory theorem -/

/-- `shard_sound` at one point `R` with `LabelsSoundAt`. -/
theorem shard_sound_at {A S i1 R : ℕ} (G CS : Tr) (h0 : labC (lab G 0) = 0) (h1 : labC (lab G i1) = 1)
    (hLS : LabelsSoundAt A S i1 G R) {dep res : ℕ} {D : List ℕ} (hok : ok G CS dep res D = true)
    (hR : R % 2 ^ dep = res) :
    Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old (A + S * R)
      (Row314PrepaidFrontier.old (A + S * R)) := by
  unfold ok at hok
  split at hok
  · rename_i h'
    obtain ⟨d, r, x, hl, hr⟩ := Ray40Witness.cover_sound G CS 48 dep res D [] h' R hR
    intro P inv below
    obtain ⟨hC, hB0, hBi1⟩ := hLS P inv below
    unfold leaf at hl
    obtain ⟨i, hi, hq⟩ := Ray40Witness.chain_sound G CS inv hr hC _ _ _ _ hl ⟨i1, h1, hBi1⟩
    exact hB0.symm.trans ((hC 0 i (by rw [h0, hi])).trans hq)
  · simp at hok

/-- **Sieved pointwise factory soundness from an edge table**: as `supports_of_edges_guarded`, except that a
root with `off p = true` carries no shard but an off-proof (no `Q` point on its cylinder). -/
theorem supports_of_edges_sieved {Q : ℕ → Prop} {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ}
    {Es : List ℕ} (roots : List (ℕ × ℕ)) (off : ℕ × ℕ → Bool) (hp : BuyerPriceAt Q A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Q R → Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk roots = true)
    (hD : ∀ p ∈ roots, off p = false → ∃ D, ok G CS p.1 p.2 D = true)
    (hoff : ∀ p ∈ roots, off p = true → ∀ R, R % 2 ^ p.1 = p.2 → ¬ Q R) :
    ∀ R, Q R → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) := by
  intro R hR
  obtain ⟨p, hp', hpR⟩ := tilesOk_cover ht R
  cases hof : off p
  · obtain ⟨D', hok⟩ := hD p hp' hof
    exact shard_sound_at G CS hc0 hc1 (labelsSoundAt_of_edges hp hS hA hG hE hlen h0 h1 hH hR) hok hpR
  · exact absurd hR (hoff p hp' hof R hpR)

/-! ## Off-proofs from a hull: decidable residue arithmetic -/

/-- The 2-adic cylinders `R % 2^p.1 = p.2` and `R % 2^q.1 = q.2` are disjoint: their residues differ modulo
`2^min`. -/
def cylDisj (p q : ℕ × ℕ) : Bool :=
  !Nat.beq (p.2 % 2 ^ (cond (Nat.ble p.1 q.1) p.1 q.1)) (q.2 % 2 ^ (cond (Nat.ble p.1 q.1) p.1 q.1))

/-- The root `p` is disjoint from every cylinder of `hull`. -/
def hullOff (hull : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool := hull.all (cylDisj p)

theorem cylDisj_sound {p q : ℕ × ℕ} (h : cylDisj p q = true) {R : ℕ} (hp : R % 2 ^ p.1 = p.2) :
    R % 2 ^ q.1 ≠ q.2 := by
  intro hq
  unfold cylDisj at h
  generalize hm : cond (Nat.ble p.1 q.1) p.1 q.1 = m at h
  have hmp : m ≤ p.1 ∧ m ≤ q.1 := by
    subst hm
    cases hb : Nat.ble p.1 q.1
    · have : ¬ p.1 ≤ q.1 := fun h' => absurd (Nat.ble_eq.mpr h') (by rw [hb]; decide)
      simp only [Bool.cond_false]; omega
    · have := Nat.ble_eq.mp hb
      simp only [Bool.cond_true]; omega
  have dp : 2 ^ m ∣ 2 ^ p.1 := Nat.pow_dvd_pow 2 hmp.1
  have dq : 2 ^ m ∣ 2 ^ q.1 := Nat.pow_dvd_pow 2 hmp.2
  have ep : p.2 % 2 ^ m = R % 2 ^ m := by rw [← hp, Nat.mod_mod_of_dvd R dp]
  have eq : q.2 % 2 ^ m = R % 2 ^ m := by rw [← hq, Nat.mod_mod_of_dvd R dq]
  rw [ep, eq, Nat.beq_refl] at h
  exact absurd h (by decide)

/-- **Off-proof from a hull.** If every `Q` point lies in a hull cylinder and the root `p` is disjoint from all
of them (`hullOff hull p`), then `p` has no `Q` point. -/
theorem hull_off {Q : ℕ → Prop} (hull : List (ℕ × ℕ)) (hs : ∀ R, Q R → ∃ q ∈ hull, R % 2 ^ q.1 = q.2)
    {p : ℕ × ℕ} (h : hullOff hull p = true) : ∀ R, R % 2 ^ p.1 = p.2 → ¬ Q R := by
  intro R hpR hQ
  obtain ⟨q, hq, hqR⟩ := hs R hQ
  exact cylDisj_sound (List.all_eq_true.mp h q hq) hpR hqR

/-- **Off-proof from a hull and a split 3-adic class.** `hull_sound` in the form
`Q R → R % 27 = r ∨ R in some hull cylinder`, and `Q R → R % 27 ≠ r` (the class `r` is the sub-ray). -/
theorem hull_off27 {Q : ℕ → Prop} (hull : List (ℕ × ℕ)) (r : ℕ)
    (hs : ∀ R, Q R → R % 27 = r ∨ ∃ q ∈ hull, R % 2 ^ q.1 = q.2) (hr : ∀ R, Q R → R % 27 ≠ r)
    {p : ℕ × ℕ} (h : hullOff hull p = true) : ∀ R, R % 2 ^ p.1 = p.2 → ¬ Q R :=
  hull_off hull (fun R hQ => (hs R hQ).resolve_left (hr R hQ)) h

/-- `BuyerPriceAt` is antitone in the point predicate. -/
theorem buyerPriceAt_sub {Q Q' : ℕ → Prop} {A S e : ℕ} (hp : BuyerPriceAt Q A S e) (hq : ∀ t, Q' t → Q t) :
    BuyerPriceAt Q' A S e := fun t ht => hp t (hq t ht)

/-- **Sieved factory soundness with a hull**: `supports_of_edges_sieved` with `off := hullOff hull`; the
off-proofs come from `hull_sound` alone. -/
theorem supports_of_edges_hull {Q : ℕ → Prop} {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ}
    {Es : List ℕ} (roots hull : List (ℕ × ℕ)) (hp : BuyerPriceAt Q A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, Q R → Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk roots = true)
    (hs : ∀ R, Q R → ∃ q ∈ hull, R % 2 ^ q.1 = q.2)
    (hD : ∀ p ∈ roots, hullOff hull p = false → ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, Q R → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) :=
  supports_of_edges_sieved G CS roots (hullOff hull) hp hS hA hG hE hlen h0 h1 hH hc0 hc1 ht hD
    fun _ _ h => hull_off hull hs h

/-- **Sieved factory soundness with a hull and a split class `R % 27 = r`**, for
`Q R := P R ∧ R % 27 ≠ r` where `hull_sound : P R → R % 27 = r ∨ R in some hull cylinder`. -/
theorem supports_of_edges_hull27 {P : ℕ → Prop} {A S s v e i1 D n : ℕ} (G CS : Tr) {X E J : ℕ → ℕ}
    {Es : List ℕ} (roots hull : List (ℕ × ℕ)) (r : ℕ) (hp : BuyerPriceAt P A S e)
    (hS : S = 2 ^ v * s) (hA : 0 < A) (hG : treeDep G D = true)
    (hE : edgesOk G CS n X E J 0 Es = true) (hlen : Es.length = 2 ^ (D + 4))
    (h0 : formEq (Ray40Witness.iter v 0 A s) (lab G 0) = true)
    (h1 : formEq (Ray40Witness.iter v 0 (9 * A - 1) (9 * s)) (lab G i1) = true)
    (hH : ∀ k, k < n → ∀ R, P R ∧ R % 27 ≠ r → Fit A S e R (X k + 2 ^ E k * 3 ^ J k * R))
    (hc0 : labC (lab G 0) = 0) (hc1 : labC (lab G i1) = 1) (ht : tilesOk roots = true)
    (hs : ∀ R, P R → R % 27 = r ∨ ∃ q ∈ hull, R % 2 ^ q.1 = q.2)
    (hD : ∀ p ∈ roots, hullOff hull p = false → ∃ D, ok G CS p.1 p.2 D = true) :
    ∀ R, P R ∧ R % 27 ≠ r → Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
      (A + S * R) (Row314PrepaidFrontier.old (A + S * R)) :=
  supports_of_edges_hull G CS roots hull (buyerPriceAt_sub hp fun _ h => h.1) hS hA hG hE hlen h0 h1 hH
    hc0 hc1 ht (fun R hQ => (hs R hQ.1).resolve_left hQ.2) hD

/-! ## Sanity checks of the decidable tables (kernel `decide`) -/

example : hullOff [(3, 5), (4, 2)] (2, 0) = true := by decide
example : hullOff [(3, 5), (4, 2)] (5, 21) = false := by decide
example : tilesOk [(1, 0), (2, 1), (2, 3)] = true := by decide
example : [(1, 0), (2, 1), (2, 3)].filter (fun p => !hullOff [(2, 3)] p) = [(2, 3)] := by decide

end CollatzConjecture.FactoryWitness

#print axioms CollatzConjecture.FactoryWitness.sieve_of_cover
#print axioms CollatzConjecture.FactoryWitness.supports_of_edges_sieved
#print axioms CollatzConjecture.FactoryWitness.hull_off
#print axioms CollatzConjecture.FactoryWitness.hull_off27
#print axioms CollatzConjecture.FactoryWitness.supports_of_edges_hull
#print axioms CollatzConjecture.FactoryWitness.supports_of_edges_hull27
