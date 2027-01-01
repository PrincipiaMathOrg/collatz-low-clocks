import Mathlib
import Collatz.Community.Ledger.CycleProductIdentity

/-!
# The norm relaxation: the cycle product identity does not imply being a cycle
(cycle-nonlinear §3.1, §4.2; critic-166 items 2, 4)

`CycleProductIdentity.cycle_poly` says that around a cycle with steps
`2^(e i) x_{i+1} = 3 x_i + d` (odd-type) the *norm* identity
`∏_{odd i} (3 x_i + d) = 2^(∑ e i) · ∏_{odd i} x_i` holds.  This file shows:

* **(1) Explicit example.**  `X = {7, 71, 883, 1177, 1325}` (all prime to 6) satisfies
  `∏ (3X+1) = 2^8 · ∏ X` (`example_prod`, `example_coprime_six`), but `3·7+1 = 2·11` with `11`
  odd and `11 ∉ X` (`example_oddpart_seven`).
* **(2) Product identity ⇏ cycle.**  `productIdentity_not_cycle`: there are `x : ℕ → ℤ`
  (`5`-periodic, nonzero, values `X`) and `e` satisfying *exactly the conclusion of
  `cycle_poly`* with `L = 5`, `odd = True`, `d = 1`, `∑ e = 8`, while no sequence `y` with values
  in `X` and any period `L ≥ 1` satisfies the odd-type step relation `2^(e' i) y_{i+1} = 3 y_i + 1`
  for any exponents `e'` (`no_cycle_in_X`).  So `X` (in any order, with any exponents) is not a
  cycle of the shortcut map `x ↦ (3x+1)/2^e`.  The only step relations available inside `X` are
  `1177 → 883 → 1325` (`step_in_X`).
* **(3) The d-adic tower.**  For a multiset `s` of `K` elements of a commutative ring with
  `∏ (3X + d) = 2^S ∏ X`:
  `d · ∑_{i<K} d^(K−1−i) 3^i e_i(s) = (2^S − 3^K) · ∏ s` (`tower`), which is (T) of
  cycle-nonlinear §3.1 times `d` (reindex `i = K − j`).  Over `ℤ`, with `D = 2^S − 3^K = d q`,
  `d ≠ 0`: `∑_{i<K} d^(K−1−i) 3^i e_i = q · e_K` (`tower_int`); its first level is the harmonic
  congruence `d ∣ 3^(K−1) e_{K−1}(s) − q · e_K(s)` (`harmonic_congr`, i.e.
  `3^{K−1} ∑ X^{−1} ≡ D/d (mod d)` when `∏ X` is a unit mod `d`), and `d ∣ D` when
  `IsCoprime d (∏ s)` (`dvd_D`).  `tower_of_cycle` feeds the hypotheses of `cycle_poly` directly.
  For `d = 1` all of this is a tautology (critic-166 item 2: (T) is equivalent to (P) for `d ≠ 0`).
-/

namespace CollatzConjecture.NormRelaxation

open Finset Polynomial

/-! ## (1) The explicit example -/

/-- The five elements of the example, as a list of naturals. -/
def Xs : List ℕ := [7, 71, 883, 1177, 1325]

theorem example_prod : (Xs.map fun x => 3 * x + 1).prod = 2 ^ 8 * Xs.prod := by
  norm_num [Xs]

theorem example_coprime_six : ∀ x ∈ Xs, Nat.Coprime x 6 := by
  simp only [Xs, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem example_nodup : Xs.Nodup := by decide

/-- `oddpart(3·7+1) = 11 ∉ X`. -/
theorem example_oddpart_seven : 3 * 7 + 1 = 2 * 11 ∧ ¬ 2 ∣ 11 ∧ 11 ∉ Xs := by decide

/-- The odd-part images: `f(X) = {11, 107, 1325, 883, 497} ≠ X`. -/
theorem example_images :
    3 * 7 + 1 = 2 ^ 1 * 11 ∧ 3 * 71 + 1 = 2 ^ 1 * 107 ∧ 3 * 883 + 1 = 2 ^ 1 * 1325 ∧
    3 * 1177 + 1 = 2 ^ 2 * 883 ∧ 3 * 1325 + 1 = 2 ^ 3 * 497 ∧ 1177 = 11 * 107 ∧ 497 = 7 * 71 := by
  norm_num

/-! ## (2) The landed product identity does not imply being a cycle -/

/-- The example as a `5`-periodic integer sequence. -/
def xs (i : ℕ) : ℤ := ((Xs.map (fun n : ℕ => (n : ℤ))).getD (i % 5) 0)

/-- The exponents `v₂(3x_i+1)`, summing to `8`. -/
def es (i : ℕ) : ℕ := [1, 1, 1, 2, 3].getD (i % 5) 0

/-- Membership in `X`, as integers. -/
def InX (y : ℤ) : Prop := y = 7 ∨ y = 71 ∨ y = 883 ∨ y = 1177 ∨ y = 1325

/-- The only odd-type step relations `2^e y = 3x + 1` with `x, y ∈ X` are
`1177 → 883` and `883 → 1325`. -/
theorem step_in_X {x y : ℤ} {e : ℕ} (hx : InX x) (hy : InX y) (h : 2 ^ e * y = 3 * x + 1) :
    (x = 1177 ∧ y = 883) ∨ (x = 883 ∧ y = 1325) := by
  have hy1 : 1 ≤ y := by rcases hy with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hx1 : x ≤ 1325 := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have he : e < 12 := by
    by_contra hc
    have h2 : (2 : ℤ) ^ 12 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  interval_cases e <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> revert h <;> norm_num

/-- **No cycle of the shortcut map lives in `X`**: for any period `L ≥ 1`, any sequence `y`
with `y L = y 0` and values in `X`, and any exponents `e'`, the odd-type step relation
`2^(e' i) y_{i+1} = 3 y_i + 1` fails for some `i < L`. -/
theorem no_cycle_in_X (L : ℕ) (hL : 0 < L) (y : ℕ → ℤ) (e' : ℕ → ℕ) (hper : y L = y 0)
    (hX : ∀ i < L, InX (y i)) : ¬ ∀ i < L, 2 ^ e' i * y (i + 1) = 3 * y i + 1 := by
  intro hstep
  -- every `y (i+1)`, `i < L`, is again in `X`
  have hX' : ∀ i < L, InX (y (i + 1)) := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) L with h | h
    · exact hX _ h
    · have : i + 1 = L := by omega
      rw [this, hper]; exact hX 0 hL
  -- every `y i`, `i < L`, is a target, hence `883` or `1325`
  have htgt : ∀ i < L, y i = 883 ∨ y i = 1325 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := step_in_X (hX (L - 1) (by omega)) (hX' (L - 1) (by omega))
        (hstep (L - 1) (by omega))
      rw [Nat.sub_add_cancel hL, hper] at this
      omega
    · have := step_in_X (hX (i - 1) (by omega)) (hX' (i - 1) (by omega))
        (hstep (i - 1) (by omega))
      rw [Nat.sub_add_cancel hi0] at this
      omega
  -- every `y i` is also a source, hence `1177` or `883`; so `y 0 = 883` and `y 1 = 1325`
  have h0 := step_in_X (hX 0 hL) (hX' 0 hL) (hstep 0 hL)
  simp only [zero_add] at h0
  have h1 : y 1 = 883 ∨ y 1 = 1325 := by
    rcases Nat.lt_or_ge 1 L with h | h
    · exact htgt 1 h
    · have : L = 1 := by omega
      subst this; rw [hper]; exact htgt 0 hL
  have hsrc1 : InX (y 1) := hX' 0 hL
  rcases Nat.lt_or_ge 1 L with h | h
  · have := step_in_X (hX 1 h) (hX' 1 h) (hstep 1 h)
    have := htgt 0 hL
    omega
  · have : L = 1 := by omega
    subst this
    rw [hper] at h0
    omega

theorem xs_periodic (i : ℕ) : xs (i + 5) = xs i := by
  simp [xs, Nat.add_mod_right]

theorem xs_InX (i : ℕ) : InX (xs i) := by
  have : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold xs InX
  interval_cases i % 5 <;> simp [Xs]

/-- **The product identity of `CycleProductIdentity.cycle_poly` does not imply being a cycle.**
With `L = 5`, `odd = True`, `d = 1`, the sequence `xs` (values `7, 71, 883, 1177, 1325`) and
exponents `es` (sum `8`) satisfy the periodicity and nonvanishing hypotheses and *the conclusion*
of `cycle_poly`, but no arrangement of `X` (any period `L ≥ 1`, any exponents) satisfies its step
hypothesis `hstep`. -/
theorem productIdentity_not_cycle :
    ∃ (x : ℕ → ℤ) (e : ℕ → ℕ),
      x 5 = x 0 ∧ (∀ i < 5, x i ≠ 0) ∧ ∑ i ∈ range 5, e i = 8 ∧
      (∏ i ∈ (range 5).filter (fun _ => True), (3 * x i + 1)
        = 2 ^ (∑ i ∈ range 5, e i) * ∏ i ∈ (range 5).filter (fun _ => True), x i) ∧
      ∀ (L : ℕ) (y : ℕ → ℤ) (e' : ℕ → ℕ), 0 < L → y L = y 0 →
        (∀ i < L, ∃ j < 5, y i = x j) →
        ¬ ∀ i < L, 2 ^ e' i * y (i + 1) = (if True then 3 * y i + 1 else y i) := by
  refine ⟨xs, es, by simpa using xs_periodic 0, ?_, by decide, ?_, ?_⟩
  · intro i hi
    rcases xs_InX i with h | h | h | h | h <;> rw [h] <;> norm_num
  · simp [Finset.prod_range_succ, Finset.sum_range_succ, xs, es, Xs]
  · intro L y e' hL hper hy
    simp only [ite_true]
    exact no_cycle_in_X L hL y e' hper fun i hi => by
      obtain ⟨j, -, hj⟩ := hy i hi
      rw [hj]; exact xs_InX j

/-! ## (3) The d-adic tower -/

section Tower

variable {R : Type*} [CommRing R]

theorem esymm_map_mul (a : R) (s : Multiset R) (n : ℕ) :
    (s.map (fun x => a * x)).esymm n = a ^ n * s.esymm n := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  rw [Multiset.mem_powersetCard] at ht
  have := Multiset.prod_map_mul (m := t) (f := fun _ => a) (g := fun x => x)
  simp only [Multiset.map_const', Multiset.prod_replicate, Multiset.map_id'] at this
  simp only [Function.comp_apply, this, ht.2]

/-- Expansion `∏ (a X + d) = ∑_{j ≤ K} a^j e_j(s) d^(K−j)`. -/
theorem prod_map_mul_add (a d : R) (s : Multiset R) :
    (s.map fun x => a * x + d).prod
      = ∑ j ∈ range (Multiset.card s + 1), a ^ j * s.esymm j * d ^ (Multiset.card s - j) := by
  have h := congrArg (Polynomial.eval d)
    (Multiset.prod_X_add_C_eq_sum_esymm (s.map (fun x => a * x)))
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Multiset.card_map, esymm_map_mul] at h
  rw [show (fun x => a * x + d) = fun x => d + a * x from funext fun x => add_comm _ _, h]

theorem esymm_card (s : Multiset R) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

/-- **The d-adic tower (T), times `d`.**  If `∏ (3X + d) = 2^S ∏ X` over a multiset `s` of size
`K`, then `d · ∑_{i<K} d^(K−1−i) 3^i e_i(s) = (2^S − 3^K) ∏ s`. -/
theorem tower (s : Multiset R) (d : R) (S : ℕ)
    (hP : (s.map fun x => 3 * x + d).prod = 2 ^ S * s.prod) :
    d * ∑ i ∈ range (Multiset.card s),
        d ^ (Multiset.card s - 1 - i) * 3 ^ i * s.esymm i
      = (2 ^ S - 3 ^ Multiset.card s) * s.prod := by
  rw [prod_map_mul_add, sum_range_succ, Nat.sub_self, pow_zero, mul_one, esymm_card] at hP
  have h : ∑ j ∈ range (Multiset.card s), 3 ^ j * s.esymm j * d ^ (Multiset.card s - j)
      = d * ∑ i ∈ range (Multiset.card s), d ^ (Multiset.card s - 1 - i) * 3 ^ i * s.esymm i := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [show Multiset.card s - j = (Multiset.card s - 1 - j) + 1 by omega, pow_succ]
    ring
  rw [← h]
  linear_combination hP

/-- The tower over `ℤ`, divided by `d`: with `D = 2^S − 3^K = d q`, `d ≠ 0`,
`∑_{i<K} d^(K−1−i) 3^i e_i(s) = q · e_K(s)`. -/
theorem tower_int (s : Multiset ℤ) (d q : ℤ) (S : ℕ) (hd : d ≠ 0)
    (hq : 2 ^ S - 3 ^ Multiset.card s = d * q)
    (hP : (s.map fun x => 3 * x + d).prod = 2 ^ S * s.prod) :
    ∑ i ∈ range (Multiset.card s), d ^ (Multiset.card s - 1 - i) * 3 ^ i * s.esymm i
      = q * s.prod := by
  apply mul_left_cancel₀ hd
  rw [tower s d S hP, hq, mul_assoc]

/-- `d ∣ D` when `∏ s` is prime to `d` (from (P) mod `d`). -/
theorem dvd_D (s : Multiset ℤ) (d : ℤ) (S : ℕ) (hcop : IsCoprime d s.prod)
    (hP : (s.map fun x => 3 * x + d).prod = 2 ^ S * s.prod) :
    d ∣ 2 ^ S - 3 ^ Multiset.card s :=
  hcop.dvd_of_dvd_mul_right ⟨_, (tower s d S hP).symm⟩

/-- **Harmonic congruence** (first level of the tower): with `D = d q`, `d ≠ 0`, `K ≥ 1`,
`3^(K−1) e_{K−1}(s) ≡ q · e_K(s) (mod d)`.  When `∏ s` is a unit mod `d` this is
`3^(K−1) ∑ X^(−1) ≡ D/d (mod d)`. -/
theorem harmonic_congr (s : Multiset ℤ) (d q : ℤ) (S : ℕ) (hd : d ≠ 0)
    (hK : 1 ≤ Multiset.card s) (hq : 2 ^ S - 3 ^ Multiset.card s = d * q)
    (hP : (s.map fun x => 3 * x + d).prod = 2 ^ S * s.prod) :
    d ∣ 3 ^ (Multiset.card s - 1) * s.esymm (Multiset.card s - 1) - q * s.prod := by
  have h := tower_int s d q S hd hq hP
  obtain ⟨k, hk⟩ : ∃ k, Multiset.card s = k + 1 := ⟨_, (Nat.sub_add_cancel hK).symm⟩
  rw [hk, sum_range_succ] at h
  rw [hk, Nat.add_sub_cancel, ← h, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    show ∀ a b : ℤ, a - (b + a) = -b from fun a b => by ring, dvd_neg]
  refine dvd_sum fun i hi => ?_
  have hi := mem_range.1 hi
  rw [show k - i = (k - i - 1) + 1 by omega, pow_succ]
  exact Dvd.intro_left (d ^ (k - i - 1) * 3 ^ i * s.esymm i) (by ring)

end Tower

/-- **Bridge from the landed identity.**  Under the hypotheses of
`CycleProductIdentity.cycle_poly`, the multiset `s` of odd-type values satisfies the product
identity in the multiset form used by `tower`, hence the tower (T)·d. -/
theorem tower_of_cycle {R : Type*} [CommRing R] [IsDomain R] (x : ℕ → R) (L : ℕ)
    (odd : ℕ → Prop) [DecidablePred odd] (e : ℕ → ℕ) (d : R)
    (hx : ∀ i < L, ¬ odd i → x i ≠ 0) (hper : x L = x 0)
    (hstep : ∀ i < L, 2 ^ e i * x (i + 1) = if odd i then 3 * x i + d else x i) :
    let s := ((range L).filter odd).val.map x
    (s.map fun y => 3 * y + d).prod = 2 ^ (∑ i ∈ range L, e i) * s.prod ∧
    d * ∑ i ∈ range (Multiset.card s), d ^ (Multiset.card s - 1 - i) * 3 ^ i * s.esymm i
      = (2 ^ (∑ i ∈ range L, e i) - 3 ^ Multiset.card s) * s.prod := by
  intro s
  have hP : (s.map fun y => 3 * y + d).prod = 2 ^ (∑ i ∈ range L, e i) * s.prod := by
    have := CycleProductIdentity.cycle_poly x L odd e d hx hper hstep
    simpa [s, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def] using this
  exact ⟨hP, tower s d _ hP⟩

end CollatzConjecture.NormRelaxation

#print axioms CollatzConjecture.NormRelaxation.example_prod
#print axioms CollatzConjecture.NormRelaxation.productIdentity_not_cycle
#print axioms CollatzConjecture.NormRelaxation.tower
#print axioms CollatzConjecture.NormRelaxation.harmonic_congr
#print axioms CollatzConjecture.NormRelaxation.dvd_D
#print axioms CollatzConjecture.NormRelaxation.tower_of_cycle
