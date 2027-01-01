import Collatz.Community.Ledger.EffectiveUnitSums

/-!
# Grouped unit relations with distinct 2-adic valuations: separation-free effective bound

lean-151. CONDITIONAL only on `hS : SchmidtSubspaceEffective` (through lean-150's
`EffectiveUnitSums.unitSum_bound`). **No valuation-separation (gap `g_B`) hypothesis.**

* `sum_ne_zero_of_val_injOn`: a non-empty sum of non-zero integers whose 2-adic valuations
  are pairwise distinct is non-zero (the minimal valuation is attained exactly once).
* `nonDeg_of_erase`: if `∑_{s} w = 0` and every non-empty subsum avoiding one index `i₀`
  is non-zero, then no non-empty proper subsum vanishes (complement trick).
* `nonDeg_of_val_injOn_erase` / `nonDeg_of_pos_erase`: non-degeneracy from distinct
  valuations (all terms but one) or from a common strict sign (all terms but one).
* **`grouped_unitSum_bound`**: `∑_{l∈s} w_l = 0`, `w_l ≠ 0` with prime-to-6 part `≤ U`,
  `ν₂(w_l)` pairwise distinct for `l ≠ i₀` ⇒ `|w_l| ≤ Fb (#s) U · |gcd w|`, together with the
  ratio form `|w_l| ≤ Fb (#s) U · |w_j|` and the primitive form `|w_l| ≤ Fb (#s) U`.
* **`grouped_orbit_relation_bound`** (the shape of abc-unlock §2, Theorem A, step 1):
  `x₀ + ∑_{b<B} x_b = X` with `2^{α_b} ∥ x_b`, `α` injective, `2^β ∣ X`, `α_b < β`, and all
  of `x₀, x_b, X` with prime-to-6 part `≤ U`. Then every term is `≤ Fb (B+2) U · |gcd|`;
  `_log2`: `log₂ |term| ≤ log₂ Fb(B+2,U) + log₂ |gcd|`; `_primitive(_log2)` for `gcd = 1`.
* **`grouped_pos_relation_bound`** (the shape of abc-unlock §3, Theorem A′): the same with
  `x₀ > 0`, `x_b > 0` and no valuation hypothesis at all (positivity gives non-degeneracy).

* **`orbit_identity`** (for any sequence with `2x_{k+1} = x_k` (x_k even) or `3x_k + 1` (odd)):
  `2^N (x_N+1) = 3^O (x_0+1) + ∑_{p<N even} 2^p 3^{o(p)}`; **`tOrbit_bound` / `tOrbit_top_bound`**:
  with singleton clusters, every term is `≤ Fb(#E+2, max(x_0+1, x_N+1)) · |gcd|`.

Cluster instantiation (documented, not formalised here). For the 9/8 system (Theorem A),
`x_b = 8^{a_b}·9^{n−1−ω_b}·c_b` with `c_b` prime to 6, so `ν₂(x_b) = 3a_b` (distinct), and
`X = 8ⁿ G_n` has `ν₂ ≥ 3n > 3a_b`; `x₀ = 9ⁿ G_0`. For `T(x) = x/2, (3x+1)/2` (Theorem A′)
use `u = x + 1`: `2u' = 3u` (odd step), `2u' = u + 1` (even step), so
`2^N u_N = 3^O u_0 + ∑_{p even date} 2^p 3^{o(p)}`, all terms positive. In both cases `U` must
bound the prime-to-6 parts of `x₀` and `X` as well as the cluster cofactors `c_b`, which is
the price of the Evertse route relative to the `lemmaS_gap` route (which needs `g_B`).
-/

namespace CollatzConjecture.Ledger.GroupedUnitRelation

open Finset CollatzConjecture.Ledger.EffectiveUnitSums
open RatPlacesHeights RunArcLemmaS RunArcDescent Height

attribute [local irreducible] Cst

section General

variable {ι : Type*} [DecidableEq ι]

/-- A non-empty sum of non-zero integers with pairwise distinct 2-adic valuations is non-zero:
the minimal valuation is attained exactly once. -/
theorem sum_ne_zero_of_val_injOn (R : Finset ι) (w : ι → ℤ) (hR : R.Nonempty)
    (hw : ∀ i ∈ R, w i ≠ 0) (hinj : Set.InjOn (fun i => padicValInt 2 (w i)) (R : Set ι)) :
    ∑ i ∈ R, w i ≠ 0 := by
  obtain ⟨i, hi, hmin⟩ := R.exists_min_image (fun i => padicValInt 2 (w i)) hR
  set m := padicValInt 2 (w i) with hm
  have hrest : (2 : ℤ) ^ (m + 1) ∣ ∑ j ∈ R.erase i, w j := by
    refine Finset.dvd_sum fun j hj => ?_
    obtain ⟨hji, hjR⟩ := mem_erase.mp hj
    have hlt : m < padicValInt 2 (w j) :=
      lt_of_le_of_ne (hmin j hjR) (fun h => hji (hinj (mem_coe.mpr hjR) (mem_coe.mpr hi) h.symm))
    have := (padicValInt_dvd_iff (p := 2) (m + 1) (w j)).2 (Or.inr hlt)
    simpa using this
  have hnot : ¬ (2 : ℤ) ^ (m + 1) ∣ w i := by
    intro h
    have h' : ((2 : ℕ) : ℤ) ^ (m + 1) ∣ w i := by simpa using h
    rcases (padicValInt_dvd_iff (p := 2) (m + 1) (w i)).1 h' with h0 | hle
    · exact hw i hi h0
    · omega
  intro hsum
  rw [← add_sum_erase R w hi] at hsum
  apply hnot
  have : w i = -∑ j ∈ R.erase i, w j := by linarith
  rw [this]
  exact (dvd_neg).mpr hrest

/-- Complement trick: if `∑_s w = 0` and every non-empty subsum avoiding `i₀` is non-zero,
then no non-empty proper subsum of `w` over `s` vanishes. -/
theorem nonDeg_of_erase (s : Finset ι) (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (i₀ : ι)
    (h : ∀ R ⊆ s.erase i₀, R.Nonempty → ∑ l ∈ R, w l ≠ 0) : NonDeg s w := by
  intro Q hQs hQne hQs' hQ0
  by_cases hi : i₀ ∈ Q
  · have hsub : s \ Q ⊆ s.erase i₀ := fun l hl => by
      obtain ⟨hls, hlQ⟩ := mem_sdiff.mp hl
      exact mem_erase.mpr ⟨fun h' => hlQ (h' ▸ hi), hls⟩
    have hne : (s \ Q).Nonempty :=
      sdiff_nonempty.mpr fun h' => hQs' (Subset.antisymm hQs h')
    apply h _ hsub hne
    have := sum_sdiff hQs (f := w)
    rw [hQ0, add_zero, hsum] at this
    exact this
  · have hsub : Q ⊆ s.erase i₀ := fun l hl =>
      mem_erase.mpr ⟨fun h' => hi (h' ▸ hl), hQs hl⟩
    exact h Q hsub hQne hQ0

/-- Non-degeneracy from distinct 2-adic valuations of all terms but one. -/
theorem nonDeg_of_val_injOn_erase (s : Finset ι) (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0)
    (hw : ∀ l ∈ s, w l ≠ 0) (i₀ : ι)
    (hinj : Set.InjOn (fun i => padicValInt 2 (w i)) ((s.erase i₀ : Finset ι) : Set ι)) :
    NonDeg s w :=
  nonDeg_of_erase s w hsum i₀ fun R hR hne =>
    sum_ne_zero_of_val_injOn R w hne (fun i hi => hw i (mem_of_mem_erase (hR hi)))
      (hinj.mono (coe_subset.mpr hR))

/-- Non-degeneracy when all terms but one are positive. -/
theorem nonDeg_of_pos_erase (s : Finset ι) (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (i₀ : ι)
    (hpos : ∀ l ∈ s.erase i₀, 0 < w l) : NonDeg s w :=
  nonDeg_of_erase s w hsum i₀ fun _R hR hne => (sum_pos (fun i hi => hpos i (hR hi)) hne).ne'

omit [DecidableEq ι] in
theorem natAbs_gcd_le (s : Finset ι) (w : ι → ℤ) {j : ι} (hj : j ∈ s) (h0 : w j ≠ 0) :
    (s.gcd w).natAbs ≤ (w j).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hj))

/-- **Grouped unit relation, separation-free (conditional on `SchmidtSubspaceEffective`).**
`∑_{l∈s} w_l = 0`, each `w_l` non-zero with prime-to-6 part `≤ U`, and the 2-adic valuations
`ν₂(w_l)` (`l ∈ s`, `l ≠ i₀`) pairwise distinct. Then `|w_l| ≤ Fb (#s) U · |gcd w|`. -/
theorem grouped_unitSum_bound (hS : SchmidtSubspaceEffective) {U : ℕ} (s : Finset ι)
    (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (hsm : ∀ l ∈ s, Sm U (w l)) (i₀ : ι)
    (hinj : Set.InjOn (fun i => padicValInt 2 (w i)) ((s.erase i₀ : Finset ι) : Set ι)) :
    ∀ l ∈ s, (w l).natAbs ≤ Fb s.card U * (s.gcd w).natAbs :=
  unitSum_bound hS s.card U s w le_rfl hsum
    (nonDeg_of_val_injOn_erase s w hsum (fun l hl => (hsm l hl).1) i₀ hinj) hsm

/-- Ratio form: `|w_l| ≤ Fb (#s) U · |w_j|` for all `l, j ∈ s`. -/
theorem grouped_unitSum_ratio (hS : SchmidtSubspaceEffective) {U : ℕ} (s : Finset ι)
    (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (hsm : ∀ l ∈ s, Sm U (w l)) (i₀ : ι)
    (hinj : Set.InjOn (fun i => padicValInt 2 (w i)) ((s.erase i₀ : Finset ι) : Set ι)) :
    ∀ l ∈ s, ∀ j ∈ s, (w l).natAbs ≤ Fb s.card U * (w j).natAbs := fun l hl j hj =>
  (grouped_unitSum_bound hS s w hsum hsm i₀ hinj l hl).trans
    (Nat.mul_le_mul_left _ (natAbs_gcd_le s w hj (hsm j hj).1))

/-- Primitive form: `gcd w = 1` gives `|w_l| ≤ Fb (#s) U`. -/
theorem grouped_unitSum_primitive (hS : SchmidtSubspaceEffective) {U : ℕ} (s : Finset ι)
    (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (hsm : ∀ l ∈ s, Sm U (w l)) (i₀ : ι)
    (hinj : Set.InjOn (fun i => padicValInt 2 (w i)) ((s.erase i₀ : Finset ι) : Set ι))
    (hprim : s.gcd w = 1) : ∀ l ∈ s, (w l).natAbs ≤ Fb s.card U := fun l hl => by
  simpa [hprim] using grouped_unitSum_bound hS s w hsum hsm i₀ hinj l hl

/-- Positive variant: all terms but `w_{i₀}` positive; no valuation hypothesis. -/
theorem pos_unitSum_bound (hS : SchmidtSubspaceEffective) {U : ℕ} (s : Finset ι)
    (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (hsm : ∀ l ∈ s, Sm U (w l)) (i₀ : ι)
    (hpos : ∀ l ∈ s.erase i₀, 0 < w l) :
    ∀ l ∈ s, (w l).natAbs ≤ Fb s.card U * (s.gcd w).natAbs :=
  unitSum_bound hS s.card U s w le_rfl hsum (nonDeg_of_pos_erase s w hsum i₀ hpos) hsm

end General

section Orbit

/-- The `B + 2` terms `x₀, x_0, …, x_{B−1}, −X` of the grouped relation `x₀ + ∑ x_b = X`. -/
def gw {B : ℕ} (x₀ : ℤ) (x : Fin B → ℤ) (X : ℤ) : Option (Option (Fin B)) → ℤ
  | none => x₀
  | some none => -X
  | some (some b) => x b

theorem gw_sum {B : ℕ} (x₀ : ℤ) (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) :
    ∑ i, gw x₀ x X i = 0 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [gw]
  linarith

theorem card_terms (B : ℕ) : (univ : Finset (Option (Option (Fin B)))).card = B + 2 := by
  simp

theorem padicValInt_eq_of_exact {a : ℤ} {k : ℕ} (h1 : (2 : ℤ) ^ k ∣ a)
    (h2 : ¬ (2 : ℤ) ^ (k + 1) ∣ a) : padicValInt 2 a = k := by
  have ha : a ≠ 0 := fun h => h2 (h ▸ dvd_zero _)
  have e1 := (padicValInt_dvd_iff (p := 2) k a).1 (by simpa using h1)
  have e2 : ¬ (k + 1 ≤ padicValInt 2 a) := fun h =>
    h2 (by simpa using (padicValInt_dvd_iff (p := 2) (k + 1) a).2 (Or.inr h))
  rcases e1 with h0 | h0
  · exact absurd h0 ha
  · omega

theorem gw_injOn {B : ℕ} (x₀ : ℤ) (x : Fin B → ℤ) (X : ℤ) (α : Fin B → ℕ) (β : ℕ)
    (hα : Function.Injective α) (hx : ∀ b, (2 : ℤ) ^ α b ∣ x b ∧ ¬ (2 : ℤ) ^ (α b + 1) ∣ x b)
    (hX : (2 : ℤ) ^ β ∣ X) (hX0 : X ≠ 0) (hαβ : ∀ b, α b < β) :
    Set.InjOn (fun i => padicValInt 2 (gw x₀ x X i))
      (((univ : Finset (Option (Option (Fin B)))).erase none : Finset _) : Set _) := by
  have hvx : ∀ b, padicValInt 2 (gw x₀ x X (some (some b))) = α b := fun b =>
    padicValInt_eq_of_exact (hx b).1 (hx b).2
  have hvX : β ≤ padicValInt 2 (gw x₀ x X (some none)) := by
    have := (padicValInt_dvd_iff (p := 2) β (-X)).1 (by simpa using (dvd_neg).mpr hX)
    rcases this with h0 | h0
    · exact absurd (neg_eq_zero.mp h0) hX0
    · simpa [gw] using h0
  intro i hi j hj hij
  simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    true_and] at hi hj
  simp only at hij
  rcases i with _ | _ | b
  · exact absurd rfl hi
  · rcases j with _ | _ | c
    · exact absurd rfl hj
    · rfl
    · rw [hvx] at hij; have := hαβ c; omega
  · rcases j with _ | _ | c
    · exact absurd rfl hj
    · rw [hvx] at hij; have := hαβ b; omega
    · rw [hvx, hvx] at hij; rw [hα hij]

/-- **Grouped orbit relation, separation-free (conditional on `SchmidtSubspaceEffective`).**
`x₀ + ∑_{b<B} x_b = X`, `2^{α_b} ∥ x_b` with the `α_b` pairwise distinct, `2^β ∣ X ≠ 0` with
`β > α_b`, and `x₀, x_b, X` each non-zero with prime-to-6 part `≤ U`. Then every term (`x₀`,
`x_b`, `−X`) has absolute value `≤ Fb (B+2) U · |gcd|`. No separation of the `α_b` is needed. -/
theorem grouped_orbit_relation_bound (hS : SchmidtSubspaceEffective) {B U : ℕ} (x₀ : ℤ)
    (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) (α : Fin B → ℕ) (β : ℕ)
    (hα : Function.Injective α) (hx : ∀ b, (2 : ℤ) ^ α b ∣ x b ∧ ¬ (2 : ℤ) ^ (α b + 1) ∣ x b)
    (hX : (2 : ℤ) ^ β ∣ X) (hαβ : ∀ b, α b < β)
    (hsm0 : Sm U x₀) (hsmx : ∀ b, Sm U (x b)) (hsmX : Sm U X) :
    ∀ i, (gw x₀ x X i).natAbs ≤ Fb (B + 2) U * (univ.gcd (gw x₀ x X)).natAbs := by
  intro i
  have hsm : ∀ l ∈ (univ : Finset (Option (Option (Fin B)))), Sm U (gw x₀ x X l) := by
    rintro (_ | _ | b) _
    · exact hsm0
    · exact ⟨neg_ne_zero.mpr hsmX.1, fun m hm hd => hsmX.2 m hm (dvd_neg.mp hd)⟩
    · exact hsmx b
  have h := grouped_unitSum_bound hS univ (gw x₀ x X) (gw_sum x₀ x X hrel) hsm none
    (gw_injOn x₀ x X α β hα hx hX hsmX.1 hαβ) i (mem_univ i)
  rwa [card_terms] at h

/-- `log₂` form: `log₂ |term| ≤ log₂ Fb(B+2, U) + log₂ |gcd|`. -/
theorem grouped_orbit_relation_log2 (hS : SchmidtSubspaceEffective) {B U : ℕ} (x₀ : ℤ)
    (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) (α : Fin B → ℕ) (β : ℕ)
    (hα : Function.Injective α) (hx : ∀ b, (2 : ℤ) ^ α b ∣ x b ∧ ¬ (2 : ℤ) ^ (α b + 1) ∣ x b)
    (hX : (2 : ℤ) ^ β ∣ X) (hαβ : ∀ b, α b < β)
    (hsm0 : Sm U x₀) (hsmx : ∀ b, Sm U (x b)) (hsmX : Sm U X) (i : Option (Option (Fin B))) :
    Real.logb 2 (gw x₀ x X i).natAbs ≤
      Real.logb 2 (Fb (B + 2) U) + Real.logb 2 (univ.gcd (gw x₀ x X)).natAbs := by
  have h := grouped_orbit_relation_bound hS x₀ x X hrel α β hα hx hX hαβ hsm0 hsmx hsmX i
  have hi0 : gw x₀ x X i ≠ 0 := by
    rcases i with _ | _ | b
    · exact hsm0.1
    · exact neg_ne_zero.mpr hsmX.1
    · exact (hsmx b).1
  have hpos : (0 : ℝ) < (gw x₀ x X i).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr hi0
  have hprod : (0 : ℝ) < (Fb (B + 2) U : ℝ) * ((univ.gcd (gw x₀ x X)).natAbs : ℝ) :=
    hpos.trans_le (by exact_mod_cast h)
  have hF : (0 : ℝ) < (Fb (B + 2) U : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fb (B + 2) U)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
  have hG : (0 : ℝ) < ((univ.gcd (gw x₀ x X)).natAbs : ℝ) := pos_of_mul_pos_right hprod hF.le
  rw [← Real.logb_mul hF.ne' hG.ne']
  exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h)

/-- Primitive form: if `gcd = 1`, every term is `≤ Fb (B+2) U`. -/
theorem grouped_orbit_relation_primitive (hS : SchmidtSubspaceEffective) {B U : ℕ} (x₀ : ℤ)
    (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) (α : Fin B → ℕ) (β : ℕ)
    (hα : Function.Injective α) (hx : ∀ b, (2 : ℤ) ^ α b ∣ x b ∧ ¬ (2 : ℤ) ^ (α b + 1) ∣ x b)
    (hX : (2 : ℤ) ^ β ∣ X) (hαβ : ∀ b, α b < β)
    (hsm0 : Sm U x₀) (hsmx : ∀ b, Sm U (x b)) (hsmX : Sm U X)
    (hprim : univ.gcd (gw x₀ x X) = 1) :
    ∀ i, (gw x₀ x X i).natAbs ≤ Fb (B + 2) U := fun i => by
  simpa [hprim] using grouped_orbit_relation_bound hS x₀ x X hrel α β hα hx hX hαβ hsm0 hsmx hsmX i

/-- Primitive `log₂` form: `log₂ (largest term) ≤ log₂ Fb(B+2, U)`. -/
theorem grouped_orbit_relation_primitive_log2 (hS : SchmidtSubspaceEffective) {B U : ℕ}
    (x₀ : ℤ) (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) (α : Fin B → ℕ) (β : ℕ)
    (hα : Function.Injective α) (hx : ∀ b, (2 : ℤ) ^ α b ∣ x b ∧ ¬ (2 : ℤ) ^ (α b + 1) ∣ x b)
    (hX : (2 : ℤ) ^ β ∣ X) (hαβ : ∀ b, α b < β)
    (hsm0 : Sm U x₀) (hsmx : ∀ b, Sm U (x b)) (hsmX : Sm U X)
    (hprim : univ.gcd (gw x₀ x X) = 1) (i : Option (Option (Fin B))) :
    Real.logb 2 (gw x₀ x X i).natAbs ≤ Real.logb 2 (Fb (B + 2) U) := by
  have h := grouped_orbit_relation_log2 hS x₀ x X hrel α β hα hx hX hαβ hsm0 hsmx hsmX i
  rwa [hprim, Int.natAbs_one, Nat.cast_one, Real.logb_one, add_zero] at h

/-- **Positive grouped relation (shape of Theorem A′), separation- and valuation-free.**
`x₀ + ∑ x_b = X` with `x₀ > 0`, `x_b > 0`, all of prime-to-6 part `≤ U`
(`X > 0` follows). Every term is `≤ Fb (B+2) U · |gcd|`. -/
theorem grouped_pos_relation_bound (hS : SchmidtSubspaceEffective) {B U : ℕ} (x₀ : ℤ)
    (x : Fin B → ℤ) (X : ℤ) (hrel : x₀ + ∑ b, x b = X) (h0 : 0 < x₀) (hxp : ∀ b, 0 < x b)
    (hsm0 : Sm U x₀) (hsmx : ∀ b, Sm U (x b)) (hsmX : Sm U X) :
    ∀ i, (gw x₀ x X i).natAbs ≤ Fb (B + 2) U * (univ.gcd (gw x₀ x X)).natAbs := by
  intro i
  have hsm : ∀ l ∈ (univ : Finset (Option (Option (Fin B)))), Sm U (gw x₀ x X l) := by
    rintro (_ | _ | b) _
    · exact hsm0
    · exact ⟨neg_ne_zero.mpr hsmX.1, fun m hm hd => hsmX.2 m hm (dvd_neg.mp hd)⟩
    · exact hsmx b
  have hpos : ∀ l ∈ (univ : Finset (Option (Option (Fin B)))).erase (some none),
      0 < gw x₀ x X l := by
    rintro (_ | _ | b) hl
    · exact h0
    · exact absurd rfl (mem_erase.mp hl).1
    · exact hxp b
  have h := pos_unitSum_bound hS univ (gw x₀ x X) (gw_sum x₀ x X hrel) hsm (some none) hpos i
    (mem_univ i)
  rwa [card_terms] at h

end Orbit

/-! ### The map `T(x) = x/2, (3x+1)/2`: orbit identity in `u = x + 1` and singleton clusters -/

section TOrbit
/-- Even dates `p < N` of the sequence `x`. -/
def evenDates (x : ℕ → ℤ) (N : ℕ) : Finset ℕ := (range N).filter (fun p => 2 ∣ x p)
/-- Number of odd dates `q < N`. -/
def oddCount (x : ℕ → ℤ) (N : ℕ) : ℕ := ((range N).filter (fun q => ¬ 2 ∣ x q)).card
/-- Number of odd dates `q` with `p < q < N`. -/
def oddAfter (x : ℕ → ℤ) (p N : ℕ) : ℕ := ((range N).filter (fun q => p < q ∧ ¬ 2 ∣ x q)).card

theorem orbit_identity (x : ℕ → ℤ)
    (hstep : ∀ k, (2 ∣ x k ∧ 2 * x (k + 1) = x k) ∨ (¬ 2 ∣ x k ∧ 2 * x (k + 1) = 3 * x k + 1)) :
    ∀ N, 2 ^ N * (x N + 1) = 3 ^ oddCount x N * (x 0 + 1) +
      ∑ p ∈ evenDates x N, 2 ^ p * 3 ^ oddAfter x p N := by
  intro N
  induction N with
  | zero => simp [oddCount, evenDates]
  | succ N ih =>
    have hNr : N ∉ range N := by simp
    rcases hstep N with ⟨he, h2⟩ | ⟨ho, h2⟩
    · have hE : evenDates x (N + 1) = insert N (evenDates x N) := by
        simp only [evenDates, range_add_one, filter_insert, he, ite_true]
      have hO : oddCount x (N + 1) = oddCount x N := by
        simp only [oddCount, range_add_one, filter_insert, he, not_true_eq_false, ite_false]
      have hA : ∀ p, oddAfter x p (N + 1) = oddAfter x p N := fun p => by
        simp only [oddAfter, range_add_one, filter_insert, he, not_true_eq_false, and_false,
          ite_false]
      have hAN : oddAfter x N (N + 1) = 0 := by
        simp only [oddAfter, card_eq_zero, filter_eq_empty_iff, mem_range]
        intro q hq h; omega
      have hNE : N ∉ evenDates x N := fun h => hNr (mem_filter.mp h).1
      rw [hE, sum_insert hNE, hO, hAN]
      simp only [hA]
      rw [pow_zero, mul_one, pow_succ]
      have : (2:ℤ) ^ N * 2 * (x (N + 1) + 1) = 2 ^ N * (x N + 1) + 2 ^ N := by
        rw [mul_assoc, mul_add, h2]; ring
      rw [this, ih]; ring
    · have hE : evenDates x (N + 1) = evenDates x N := by
        simp only [evenDates, range_add_one, filter_insert, ho, ite_false]
      have hO : oddCount x (N + 1) = oddCount x N + 1 := by
        have : N ∉ (range N).filter (fun q => ¬ 2 ∣ x q) := fun h => hNr (mem_filter.mp h).1
        simp only [oddCount, range_add_one, filter_insert, ho, not_false_eq_true, ite_true, card_insert_of_notMem this]
      have hA : ∀ p ∈ evenDates x N, oddAfter x p (N + 1) = oddAfter x p N + 1 := fun p hp => by
        have hpN : p < N := mem_range.mp (mem_filter.mp hp).1
        have : N ∉ (range N).filter (fun q => p < q ∧ ¬ 2 ∣ x q) :=
          fun h => hNr (mem_filter.mp h).1
        simp only [oddAfter, range_add_one, filter_insert, hpN, ho, not_false_eq_true, and_self, ite_true,
          card_insert_of_notMem this]
      rw [hE, hO, sum_congr rfl fun p hp => by rw [hA p hp]]
      have : (2:ℤ) ^ (N + 1) * (x (N + 1) + 1) = 3 * (2 ^ N * (x N + 1)) := by
        rw [pow_succ, mul_assoc, mul_add, h2]; ring
      rw [this, ih, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun p _ => by ring

/-- Terms of the `T`-orbit relation in `u = x + 1`: `3^O u_0`, `−2^N u_N`, `2^p 3^{o(p)}`. -/
def tTerm (x : ℕ → ℤ) (N : ℕ) : Option (Option ℕ) → ℤ
  | none => 3 ^ oddCount x N * (x 0 + 1)
  | some none => -(2 ^ N * (x N + 1))
  | some (some p) => 2 ^ p * 3 ^ oddAfter x p N

/-- `p ↦ some (some p)`. -/
def ssEmb : ℕ ↪ Option (Option ℕ) :=
  ⟨fun p => some (some p), fun _ _ h => Option.some_injective _ (Option.some_injective _ h)⟩

@[simp] theorem ssEmb_apply (p : ℕ) : ssEmb p = some (some p) := rfl

/-- Support: `none`, `some none` and the even dates. -/
def tSupp (x : ℕ → ℤ) (N : ℕ) : Finset (Option (Option ℕ)) :=
  insert none (insert (some none) ((evenDates x N).map ssEmb))

theorem tSupp_card (x : ℕ → ℤ) (N : ℕ) : (tSupp x N).card = (evenDates x N).card + 2 := by
  unfold tSupp
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_map]

theorem tTerm_sum (x : ℕ → ℤ)
    (hstep : ∀ k, (2 ∣ x k ∧ 2 * x (k + 1) = x k) ∨ (¬ 2 ∣ x k ∧ 2 * x (k + 1) = 3 * x k + 1))
    (N : ℕ) : ∑ l ∈ tSupp x N, tTerm x N l = 0 := by
  unfold tSupp
  rw [sum_insert (by simp), sum_insert (by simp), sum_map]
  simp only [ssEmb_apply, tTerm]
  rw [orbit_identity x hstep N]; ring

theorem tTerm_pos (x : ℕ → ℤ) (h0 : 0 ≤ x 0) (N : ℕ) :
    ∀ l ∈ (tSupp x N).erase (some none), 0 < tTerm x N l := by
  rintro (_ | _ | p) hl
  · simp only [tTerm]; positivity
  · exact absurd rfl (mem_erase.mp hl).1
  · simp only [tTerm]; positivity

theorem tTerm_top_pos (x : ℕ → ℤ)
    (hstep : ∀ k, (2 ∣ x k ∧ 2 * x (k + 1) = x k) ∨ (¬ 2 ∣ x k ∧ 2 * x (k + 1) = 3 * x k + 1))
    (h0 : 0 ≤ x 0) (N : ℕ) : 0 < x N + 1 := by
  have h := orbit_identity x hstep N
  have h1 : 0 < 3 ^ oddCount x N * (x 0 + 1) +
      ∑ p ∈ evenDates x N, (2:ℤ) ^ p * 3 ^ oddAfter x p N := by
    have : (0:ℤ) ≤ ∑ p ∈ evenDates x N, (2:ℤ) ^ p * 3 ^ oddAfter x p N :=
      sum_nonneg fun _ _ => by positivity
    have : (0:ℤ) < 3 ^ oddCount x N * (x 0 + 1) := by positivity
    linarith
  rw [← h] at h1
  exact pos_of_mul_pos_right h1 (by positivity)


/-- **Orbit form for `T(x) = x/2, (3x+1)/2` (singleton clusters), separation-free.**
For a `T`-orbit `x_0 ≥ 0, x_1, …, x_N` (any sequence satisfying the two step relations), with
`U = max(x_0 + 1, x_N + 1)` and `E` the even dates `< N`, every term of
`2^N(x_N+1) = 3^O(x_0+1) + ∑_{p∈E} 2^p 3^{o(p)}` is `≤ Fb(#E + 2, U) · |gcd|`. -/
theorem tOrbit_bound (hS : SchmidtSubspaceEffective) (x : ℕ → ℤ)
    (hstep : ∀ k, (2 ∣ x k ∧ 2 * x (k + 1) = x k) ∨ (¬ 2 ∣ x k ∧ 2 * x (k + 1) = 3 * x k + 1))
    (h0 : 0 ≤ x 0) (N : ℕ) :
    ∀ l ∈ tSupp x N, (tTerm x N l).natAbs ≤
      Fb ((evenDates x N).card + 2) (max (x 0 + 1).natAbs (x N + 1).natAbs) *
        ((tSupp x N).gcd (tTerm x N)).natAbs := by
  have hN := tTerm_top_pos x hstep h0 N
  set U := max (x 0 + 1).natAbs (x N + 1).natAbs
  have hU1 : 1 ≤ U := le_max_of_le_left (Int.natAbs_pos.mpr (by omega))
  have hsm : ∀ l ∈ tSupp x N, Sm U (tTerm x N l) := by
    rintro (_ | _ | p) _
    · have := sm_of_eq (U := U) (a := 0) (b := oddCount x N) (u := x 0 + 1) (by omega)
        (le_max_left _ _)
      simpa [tTerm] using this
    · have h := sm_of_eq (U := U) (a := N) (b := 0) (u := x N + 1) (by omega)
        (le_max_right _ _)
      simp only [pow_zero, mul_one] at h
      exact ⟨neg_ne_zero.mpr h.1, fun m hm hd => h.2 m hm (dvd_neg.mp hd)⟩
    · have := sm_of_eq (U := U) (a := p) (b := oddAfter x p N) (u := 1) one_ne_zero
        (by simpa using hU1)
      simpa [tTerm] using this
  have h := pos_unitSum_bound hS (tSupp x N) (tTerm x N) (tTerm_sum x hstep N) hsm (some none)
    (tTerm_pos x h0 N)
  rwa [tSupp_card] at h

/-- Headline instance: `2^N (x_N + 1) ≤ Fb(#E + 2, U) · |gcd|`. -/
theorem tOrbit_top_bound (hS : SchmidtSubspaceEffective) (x : ℕ → ℤ)
    (hstep : ∀ k, (2 ∣ x k ∧ 2 * x (k + 1) = x k) ∨ (¬ 2 ∣ x k ∧ 2 * x (k + 1) = 3 * x k + 1))
    (h0 : 0 ≤ x 0) (N : ℕ) :
    (2 ^ N * (x N + 1)).natAbs ≤
      Fb ((evenDates x N).card + 2) (max (x 0 + 1).natAbs (x N + 1).natAbs) *
        ((tSupp x N).gcd (tTerm x N)).natAbs := by
  have h := tOrbit_bound hS x hstep h0 N (some none) (by simp [tSupp])
  simpa [tTerm] using h

end TOrbit

end CollatzConjecture.Ledger.GroupedUnitRelation
