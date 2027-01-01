import Collatz.Community.Ledger.RunArcBound
import Collatz.Community.Ledger.RunArcLemmaS

/-!
# Theorem A-eff (break-B7): the descent, Proposition E, and the unconditional-on-(SE) bound

Discharges the Step-4 hypothesis `h4` of `card_le_of_stepFour` (lean-121, `RunArcBound`) with
`lemmaS` (lean-121, `RunArcLemmaS`). The only non-standard input is the hypothesis
`hS : SchmidtSubspaceEffective` (verbatim lsernau/abc-lean statement; never an axiom).

* **Part 1.** `RatBd l B` (`l = p/q`, `|q|, |pⱼ| ≤ B`); `RatBd.sub` (`2B²`), `RatBd.logHeight_le`
  (`h(1 : l) ≤ log B`), `exists_int_of_logHeight` (Lemma S (a) ⇒ integer `z` with `|zⱼ| ≤ e^h`).
* **Part 2.** `substL z k` (case (a): eliminate `X_k` along `z ⬝ x′ = 0`): dot products,
  spanning and `RatBd (2BZ)` are preserved. `linearIndependent_idxB` (lex-first basis).
* **Part 3.** Constants `qN`, `Bseq`, `etaB`, `Kc`, `c0`; `Node`; `node_step` (one application
  of Lemma S with forms `{G_a}_A ∪ {λ_a}_A ∪ {λ_b}_B`, `R ≤ 3d`); `descent`; **`propE`**.
* **Part 4.** `Xpt` (`X_i = 3^{Φ_{i+1}}2^{E_{i+1}}τ_i`), `GvZ_Xpt`, `padic2_Xpt`, `padic3_Xpt`;
  **`stepFour_of_propE`**: `StepFourBound` with `κ = c_0(N,t)·Hb^{−1/(t+1)}`.
* **Part 5.** **`box_bound`**: `|X_i| ≤ Hbox = (r+1)·3^{f_1+⋯+f_r}·2^{e_1+⋯+e_r}·R_max` in the box.
* **Part 6.** **`theoremA_eff`**: `#S ≤ 2^{r+1} Ĥ^{r+1} F`, `Ĥ = 2^{r+2}/κ`
  (`HhatEff_eq`: `= 2^{r+2} exp(K_{r+1,t}(r+2)) Hbox^{1/(t+1)}`).
* **Part 7.** `log_Bseq_le` (`log B_s ≤ β^s − 1`, `β = 3·4^N(N+1)²`), `Kc_le`
  (`K ≤ 4·C(N,3N,t)·β^{N−1}`), **`theoremA_eff_explicit`** (closed-form `Ĥ`).
-/

namespace CollatzConjecture.Ledger.RunArcDescent

open CollatzConjecture.Ledger.RunArcPieces CollatzConjecture.Ledger.RunArcBound
  CollatzConjecture.Ledger.RunArcLemmaS CollatzConjecture.Ledger.RatPlacesHeights Finset Height

-- `Cst` is a huge explicit power of 2; never let `whnf`/`isDefEq` unfold it.
attribute [local irreducible] Cst

/-! ## Part 1. Heights through integer bounds -/

/-- `l = p / q` with `q ≠ 0` and `|q|, |pⱼ| ≤ B` (integers). -/
def RatBd {d : ℕ} (l : Fin d → ℚ) (B : ℝ) : Prop :=
  ∃ q : ℤ, q ≠ 0 ∧ ∃ p : Fin d → ℤ, (∀ j, l j = p j / q) ∧ |(q : ℝ)| ≤ B ∧ ∀ j, |(p j : ℝ)| ≤ B

theorem RatBd.one_le {d : ℕ} {l : Fin d → ℚ} {B : ℝ} (h : RatBd l B) : 1 ≤ B := by
  obtain ⟨q, hq, -, -, hB, -⟩ := h
  have : (1 : ℝ) ≤ |(q : ℝ)| := by
    have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
    exact_mod_cast this
  linarith

theorem RatBd.mono {d : ℕ} {l : Fin d → ℚ} {B B' : ℝ} (h : RatBd l B) (hB : B ≤ B') :
    RatBd l B' := by
  obtain ⟨q, hq, p, hl, h1, h2⟩ := h
  exact ⟨q, hq, p, hl, h1.trans hB, fun j => (h2 j).trans hB⟩

theorem ratBd_single {d : ℕ} (j : Fin d) : RatBd (Pi.single j (1 : ℚ)) 1 := by
  refine ⟨1, one_ne_zero, Pi.single j 1, fun i => ?_, by simp, fun i => ?_⟩
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]

theorem RatBd.sub {d : ℕ} {a b : Fin d → ℚ} {B : ℝ} (ha : RatBd a B) (hb : RatBd b B) :
    RatBd (a - b) (2 * B ^ 2) := by
  have hB := ha.one_le
  obtain ⟨q, hq, p, hl, h1, h2⟩ := ha
  obtain ⟨q', hq', p', hl', h1', h2'⟩ := hb
  refine ⟨q * q', mul_ne_zero hq hq', fun j => p j * q' - p' j * q, fun j => ?_, ?_, fun j => ?_⟩
  · simp only [Pi.sub_apply, hl, hl']
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    have : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'
    push_cast
    field_simp
  · push_cast
    rw [abs_mul]
    nlinarith [abs_nonneg (q : ℝ), abs_nonneg (q' : ℝ)]
  · push_cast
    have e1 : |(p j : ℝ) * q'| ≤ B * B := by
      rw [abs_mul]; exact mul_le_mul (h2 j) h1' (abs_nonneg _) (by linarith)
    have e2 : |(p' j : ℝ) * q| ≤ B * B := by
      rw [abs_mul]; exact mul_le_mul (h2' j) h1 (abs_nonneg _) (by linarith)
    calc |(p j : ℝ) * q' - p' j * q| ≤ |(p j : ℝ) * q'| + |(p' j : ℝ) * q| := abs_sub _ _
      _ ≤ 2 * B ^ 2 := by nlinarith

/-- lean-119's `logHeight_le_of_int`: a non-zero integer vector with entries `≤ A` has
`logHeight ≤ log A`. -/
theorem logHeight_le_of_int {k : ℕ} (w : Fin k → ℤ) (hw : w ≠ 0) {A : ℝ}
    (hA : ∀ i, (|w i| : ℝ) ≤ A) :
    Height.logHeight (((↑) : ℤ → ℚ) ∘ w) ≤ Real.log A := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have : Nonempty (Fin k) := ⟨i₀⟩
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i₀, mem_univ _⟩
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd w hne
  set G := univ.gcd w
  have hG : G ≠ 0 := by
    intro h0
    have := hg i₀ (mem_univ _)
    rw [h0, zero_mul] at this
    exact hi₀ this
  have hfun : (((↑) : ℤ → ℚ) ∘ w) = (G : ℚ) • (((↑) : ℤ → ℚ) ∘ g) := by
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg i (mem_univ _)]; push_cast; ring
  rw [hfun, Height.logHeight_smul_eq_logHeight _ (by exact_mod_cast hG),
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hg1]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => |g j|)
  rw [← hi]
  have hgi : g i ≠ 0 := by
    intro h0
    have hle : ∀ j, |g j| ≤ |g i| := fun j => by
      rw [hi]; exact le_ciSup (f := fun j => |g j|) (Finite.bddAbove_range _) j
    have : ∀ j ∈ (univ : Finset (Fin k)), g j = 0 := fun j _ => by
      have := hle j; rw [h0, abs_zero] at this; exact abs_nonpos_iff.mp this
    rw [Finset.gcd_eq_zero_iff.mpr this] at hg1
    exact zero_ne_one hg1
  have hpos : (0 : ℝ) < |(g i : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hgi
  apply Real.log_le_log (by push_cast; exact hpos)
  have h1 : |(g i : ℝ)| ≤ |(w i : ℝ)| := by
    have := hg i (mem_univ _)
    rw [this]; push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(G : ℝ)| := by
      have : (1 : ℤ) ≤ |G| := Int.one_le_abs hG
      exact_mod_cast this
    nlinarith [abs_nonneg (g i : ℝ)]
  push_cast
  exact h1.trans (by simpa using hA i)

/-- `h(1 : l) ≤ log B` when `l = p / q` with `|q|, |pⱼ| ≤ B`. -/
theorem RatBd.logHeight_le {d : ℕ} {l : Fin d → ℚ} {B : ℝ} (h : RatBd l B) :
    logHeight (Fin.cons 1 l : Fin (d + 1) → ℚ) ≤ Real.log B := by
  obtain ⟨q, hq, p, hl, h1, h2⟩ := h
  have hfun : (((↑) : ℤ → ℚ) ∘ (Fin.cons q p : Fin (d + 1) → ℤ)) =
      (q : ℚ) • (Fin.cons 1 l : Fin (d + 1) → ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Function.comp_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, hl]
      have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
      field_simp
  rw [← Height.logHeight_smul_eq_logHeight _ (show (q : ℚ) ≠ 0 by exact_mod_cast hq), ← hfun]
  apply logHeight_le_of_int
  · intro h0; have := congrFun h0 0; simp at this; exact hq this
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using h2 j

/-- From `logHeight y ≤ h`: a non-zero integer multiple `z` of `y` with `|zⱼ| ≤ exp h`. -/
theorem exists_int_of_logHeight {d : ℕ} {y : Fin d → ℚ} (hy : y ≠ 0) {h : ℝ}
    (hh : logHeight y ≤ h) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ (∃ c : ℚ, c ≠ 0 ∧ ((↑) : ℤ → ℚ) ∘ z = c • y) ∧
      ∀ j, |(z j : ℝ)| ≤ Real.exp h := by
  classical
  obtain ⟨z, hz, c, hc, hzc⟩ := exists_primitive hy
  have := nonempty_of_gcd hz
  have hz0 : z ≠ 0 := by
    intro h0
    have : ∀ j ∈ (univ : Finset (Fin d)), z j = 0 := fun j _ => by rw [h0]; rfl
    rw [Finset.gcd_eq_zero_iff.mpr this] at hz
    exact zero_ne_one hz
  refine ⟨z, hz0, ⟨c, hc, hzc⟩, fun j => ?_⟩
  have hlog : logHeight y = Real.log (((⨆ i, |z i|) : ℤ) : ℝ) := by
    rw [← Height.logHeight_smul_eq_logHeight _ hc, ← hzc,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one hz]
  have hj : |z j| ≤ ⨆ i, |z i| := le_ciSup (f := fun i => |z i|) (Finite.bddAbove_range _) j
  have hpos : (0 : ℝ) < (((⨆ i, |z i|) : ℤ) : ℝ) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz0 (funext h)
    have : |z i₀| ≤ ⨆ i, |z i| := le_ciSup (f := fun i => |z i|) (Finite.bddAbove_range _) i₀
    have : (0 : ℤ) < |z i₀| := abs_pos.mpr hi₀
    exact_mod_cast (by omega : (0 : ℤ) < ⨆ i, |z i|)
  have : (((⨆ i, |z i|) : ℤ) : ℝ) ≤ Real.exp h := by
    rw [← Real.exp_log hpos, ← hlog]; exact Real.exp_le_exp.mpr hh
  calc |(z j : ℝ)| = ((|z j| : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast hj
    _ ≤ _ := this


/-! ## Part 2. The substitution step and the lex-first basis -/

section Subst

variable {d : ℕ} (z : Fin (d + 1) → ℤ) (k : Fin (d + 1))

/-- Eliminating coordinate `k` along `z ⬝ x = 0`: `l ↦ (l_{s j} − l_k z_{s j} / z_k)_j`,
`s = k.succAbove`. -/
noncomputable def substL : (Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun l j := l (k.succAbove j) - l k * z (k.succAbove j) / z k
  map_add' a b := by funext j; simp only [Pi.add_apply]; ring
  map_smul' c a := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem substL_apply (l : Fin (d + 1) → ℚ) (j : Fin d) :
    substL z k l j = l (k.succAbove j) - l k * z (k.succAbove j) / z k := rfl

theorem substL_surjective : Function.Surjective (substL z k) := by
  intro w
  refine ⟨Fin.insertNth k 0 w, funext fun j => ?_⟩
  simp [substL_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem substL_dot (hk : z k ≠ 0) (l : Fin (d + 1) → ℚ) (x : Fin (d + 1) → ℤ)
    (hzx : (((↑) : ℤ → ℚ) ∘ z) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = 0) :
    substL z k l ⬝ᵥ (((↑) : ℤ → ℚ) ∘ (x ∘ k.succAbove)) = l ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) := by
  have hk' : (z k : ℚ) ≠ 0 := by exact_mod_cast hk
  simp only [dotProduct, Function.comp_apply] at hzx ⊢
  rw [Fin.sum_univ_succAbove _ k] at hzx
  rw [Fin.sum_univ_succAbove (fun i => l i * (x i : ℚ)) k]
  simp only [substL_apply, sub_mul, Finset.sum_sub_distrib]
  have : ∑ j : Fin d, l k * (z (k.succAbove j) : ℚ) / z k * x (k.succAbove j) =
      l k / z k * ∑ j : Fin d, (z (k.succAbove j) : ℚ) * x (k.succAbove j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, show ∑ j : Fin d, (z (k.succAbove j) : ℚ) * x (k.succAbove j) = -(z k * x k) by
    linarith]
  field_simp
  ring

theorem substL_ratBd (hk : z k ≠ 0) {l : Fin (d + 1) → ℚ} {B Z : ℝ} (hl : RatBd l B)
    (hz : ∀ j, |(z j : ℝ)| ≤ Z) : RatBd (substL z k l) (2 * B * Z) := by
  have hB := hl.one_le
  obtain ⟨q, hq, p, hlp, h1, h2⟩ := hl
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (hz k)
  refine ⟨q * z k, mul_ne_zero hq hk, fun j => p (k.succAbove j) * z k - p k * z (k.succAbove j),
    fun j => ?_, ?_, fun j => ?_⟩
  · rw [substL_apply, hlp, hlp]
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    have : (z k : ℚ) ≠ 0 := by exact_mod_cast hk
    push_cast; field_simp
  · push_cast; rw [abs_mul]
    nlinarith [abs_nonneg (q : ℝ), abs_nonneg (z k : ℝ), hz k]
  · push_cast
    have e1 : |(p (k.succAbove j) : ℝ) * z k| ≤ B * Z := by
      rw [abs_mul]; exact mul_le_mul (h2 _) (hz k) (abs_nonneg _) (by linarith)
    have e2 : |(p k : ℝ) * z (k.succAbove j)| ≤ B * Z := by
      rw [abs_mul]; exact mul_le_mul (h2 _) (hz _) (abs_nonneg _) (by linarith)
    calc _ ≤ |(p (k.succAbove j) : ℝ) * z k| + |(p k : ℝ) * z (k.succAbove j)| := abs_sub _ _
      _ ≤ 2 * B * Z := by linarith

theorem preSpan_substL {m : ℕ} {lam : ℕ → Fin (d + 1) → ℚ}
    (h : preSpan (K := ℚ) lam m = ⊤) :
    preSpan (K := ℚ) (fun i => substL z k (lam i)) m = ⊤ := by
  unfold preSpan at h ⊢
  rw [show (fun i => substL z k (lam i)) '' Set.Iio m = substL z k '' (lam '' Set.Iio m) by
    rw [Set.image_image], Submodule.span_image, h, Submodule.map_top,
    LinearMap.range_eq_top.mpr (substL_surjective z k)]

end Subst

section LexFirst

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (X : ℕ → V) (m : ℕ)

theorem span_image_idxB (j : ℕ) (hj : j ≤ m) :
    Submodule.span ℚ (X '' ↑((idxB (K := ℚ) X m).filter (· < j))) = preSpan (K := ℚ) X j := by
  induction j with
  | zero =>
    have : (idxB (K := ℚ) X m).filter (· < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; omega
    rw [this, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
    unfold preSpan
    rw [show Set.Iio (0 : ℕ) = ∅ by ext; simp, Set.image_empty, Submodule.span_empty]
  | succ j ih =>
    rw [preSpan_succ]
    by_cases hB : X j ∈ preSpan (K := ℚ) X j
    · have : (idxB (K := ℚ) X m).filter (· < j + 1) = (idxB (K := ℚ) X m).filter (· < j) := by
        ext i; simp only [idxB, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | rfl
          · exact h4
          · exact absurd hB h2
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      rw [this, ih (by omega), sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hB)]
    · have : (idxB (K := ℚ) X m).filter (· < j + 1) =
          insert j ((idxB (K := ℚ) X m).filter (· < j)) := by
        ext i; simp only [idxB, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | rfl
          · right; exact ⟨⟨h1, h2⟩, h4⟩
          · left; rfl
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨by omega, hB⟩, by omega⟩
          · exact ⟨⟨h1, h2⟩, by omega⟩
      rw [this, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ih (by omega)]

/-- **`B` indexes a basis of `span X`** (the lex-first basis). -/
theorem linearIndependent_idxB :
    LinearIndependent ℚ (fun i : ↥(idxB (K := ℚ) X m) => X i) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Set.finrank]
  have h1 : Set.range (fun i : ↥(idxB (K := ℚ) X m) => X i) = X '' ↑(idxB (K := ℚ) X m) := by
    ext v; simp
  have h2 : (idxB (K := ℚ) X m).filter (· < m) = idxB (K := ℚ) X m := by
    ext i; simp only [idxB, Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; exact ⟨h, h.1⟩
  rw [h1, ← h2, span_image_idxB X m m le_rfl, h2, card_idxB]

end LexFirst


/-! ## Part 3. Constants and the descent (break-B7 §2) -/

/-- `q_N = 4^N (N+1)²`. -/
noncomputable def qN (N : ℕ) : ℝ := 4 ^ N * ((N : ℝ) + 1) ^ 2

/-- Integer bound of the forms at depth `s`: `B_0 = 1`,
`B_{s+1} = 2 B_s exp(q_N (1 + log(2 B_s²)))`. -/
noncomputable def Bseq (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => 2 * Bseq N s * Real.exp (qN N * (1 + Real.log (2 * Bseq N s ^ 2)))

/-- `η_s = log(2 B_s²)`: bounds `h(1 : l)` for every form used at depth `s`. -/
noncomputable def etaB (N s : ℕ) : ℝ := Real.log (2 * Bseq N s ^ 2)

theorem qN_nonneg (N : ℕ) : 0 ≤ qN N := by unfold qN; positivity

theorem one_le_Bseq (N s : ℕ) : 1 ≤ Bseq N s := by
  induction s with
  | zero => simp [Bseq]
  | succ s ih =>
    simp only [Bseq]
    have h1 : 0 ≤ Real.log (2 * Bseq N s ^ 2) := Real.log_nonneg (by nlinarith)
    have h2 : 1 ≤ Real.exp (qN N * (1 + Real.log (2 * Bseq N s ^ 2))) :=
      Real.one_le_exp (mul_nonneg (qN_nonneg N) (by linarith))
    nlinarith

theorem etaB_nonneg (N s : ℕ) : 0 ≤ etaB N s :=
  Real.log_nonneg (by have := one_le_Bseq N s; nlinarith)

theorem Bseq_le_succ (N s : ℕ) : Bseq N s ≤ Bseq N (s + 1) := by
  show Bseq N s ≤ 2 * Bseq N s * Real.exp (qN N * (1 + Real.log (2 * Bseq N s ^ 2)))
  have h0 := one_le_Bseq N s
  have h2 : 1 ≤ Real.exp (qN N * (1 + Real.log (2 * Bseq N s ^ 2))) :=
    Real.one_le_exp (mul_nonneg (qN_nonneg N) (by have := etaB_nonneg N s; unfold etaB at this; linarith))
  nlinarith

theorem Bseq_mono (N : ℕ) : Monotone (Bseq N) := monotone_nat_of_le_succ (Bseq_le_succ N)

theorem etaB_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') : etaB N s ≤ etaB N s' := by
  unfold etaB
  have h1 := one_le_Bseq N s
  have h2 := Bseq_mono N h
  apply Real.log_le_log (by positivity)
  nlinarith

/-- `K_{N,t} = C(N, 3N, t)·(1 + η_{N−1} + log 6)`. -/
noncomputable def Kc (N t : ℕ) : ℝ := Cst N (3 * N) t * (1 + etaB N (N - 1) + Real.log 6)

/-- `c_0(N, t) = exp(−K_{N,t}·(N+1))` (`= H₀^{−(N+1)}`). -/
noncomputable def c0 (N t : ℕ) : ℝ := Real.exp (-(Kc N t * ((N : ℝ) + 1)))

theorem Cst_pos (n R t : ℕ) : 0 < Cst n R t := by unfold Cst; positivity

theorem Cst_mono {n R n' R' : ℕ} (t : ℕ) (hn : n ≤ n') (hR : R ≤ R') : Cst n R t ≤ Cst n' R' t := by
  unfold Cst
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc (16 * (n + R + 1)) ^ (3 * n + 37) ≤ (16 * (n' + R' + 1)) ^ (3 * n + 37) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (16 * (n' + R' + 1)) ^ (3 * n' + 37) := Nat.pow_le_pow_right (by omega) (by omega)

theorem Kc_nonneg (N t : ℕ) : 0 ≤ Kc N t := by
  unfold Kc
  have := etaB_nonneg N (N - 1)
  have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
  exact mul_nonneg (Cst_pos N (3 * N) t).le (by linarith)

theorem c0_pos (N t : ℕ) : 0 < c0 N t := Real.exp_pos _

theorem c0_le_one (N t : ℕ) : c0 N t ≤ 1 := by
  unfold c0
  rw [Real.exp_le_one_iff]
  have := Kc_nonneg N t
  have : (0 : ℝ) ≤ N + 1 := by positivity
  nlinarith

/-- Integer values `G_i = X_{i+1} − X_i` (`i + 1 < m`), `G_{m−1} = X_{m−1}`. -/
def GvZ (m : ℕ) (Xv : ℕ → ℤ) (i : ℕ) : ℤ := if i + 1 < m then Xv (i + 1) - Xv i else Xv i

/-- The Step-4 product at a node with forms `lam`:
`∏_{a∈A} |G_a| · ∏_{a∈A} |X_a|₂ · ∏_{b∈B} |X_b|₃`, `A = idxA lam m`, `B = idxB lam m`. -/
noncomputable def prodAB {d : ℕ} (lam : ℕ → Fin d → ℚ) (m : ℕ) (Xv : ℕ → ℤ) : ℝ :=
  (∏ a ∈ idxA (K := ℚ) lam m, |((GvZ m Xv a : ℤ) : ℝ)|) *
    ((∏ a ∈ idxA (K := ℚ) lam m, ((padicNorm 2 (Xv a : ℚ) : ℚ) : ℝ)) *
      ∏ b ∈ idxB (K := ℚ) lam m, ((padicNorm 3 (Xv b : ℚ) : ℚ) : ℝ))

/-- A node of the descent (break-B7 §2): forms `lam_0..lam_{m−1}` on `ℚ^d` spanning `(ℚ^d)*`,
an integer point `x` with `lam_i ⬝ x = X_i` and `|x_j| ≤ Hb`, every `lam_i = p/q` with
`|q|, |p_j| ≤ B`. -/
def Node (m : ℕ) (Xv : ℕ → ℤ) (Hb : ℝ) (d : ℕ) (B : ℝ) (lam : ℕ → Fin d → ℚ) (x : Fin d → ℤ) :
    Prop :=
  (∀ i < m, lam i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = Xv i) ∧ (∀ j, |(x j : ℝ)| ≤ Hb) ∧
    preSpan (K := ℚ) lam m = ⊤ ∧ ∀ i < m, RatBd (lam i) B

theorem prod_orderEmbOfFin {s : Finset ℕ} {d : ℕ} (h : s.card = d) (F : ℕ → ℝ) :
    ∏ k : Fin d, F (s.orderEmbOfFin h k) = ∏ a ∈ s, F a := by
  rw [← Finset.prod_image (s := univ) (g := s.orderEmbOfFin h)
    (fun x _ y _ hxy => (s.orderEmbOfFin h).injective hxy), Finset.image_orderEmbOfFin_univ]

theorem Gform_dot {d : ℕ} {m : ℕ} {Xv : ℕ → ℤ} {lam : ℕ → Fin d → ℚ} {x : Fin d → ℤ}
    (hdot : ∀ i < m, lam i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = Xv i) {a : ℕ} (ha : a < m) :
    Gform lam m a ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = (GvZ m Xv a : ℚ) := by
  unfold Gform GvZ
  split_ifs with h
  · rw [sub_dotProduct, hdot _ h, hdot _ ha]; push_cast; rfl
  · exact hdot _ ha

theorem nrm_le {d : ℕ} [NeZero d] {x : Fin d → ℤ} {Hb : ℝ} (h : ∀ j, |(x j : ℝ)| ≤ Hb) :
    nrm x ≤ Hb := by
  unfold nrm
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => |x j|)
  rw [← hj]; push_cast; exact h j

/-- **One step of the descent.** At a node of dimension `d + 1` and depth `s ≤ N − 1`, Lemma S
(systems `(G_a)_{a∈A}` at ∞, `(λ_a)_{a∈A}` at 2, `(λ_b)_{b∈B}` at 3) gives either the Step-4
product bound with `c_0(N,t)·Hb^{−ε}`, or a node of dimension `d` and depth `s + 1`. -/
theorem node_step (hS : SchmidtSubspaceEffective) (t N m : ℕ) (hmN : m ≤ N) (Xv : ℕ → ℤ)
    (hX : ∀ i < m, Xv i ≠ 0) (Hb : ℝ) (s : ℕ) (hs : s ≤ N - 1) {d : ℕ} (hd : d + 1 ≤ m)
    {lam : ℕ → Fin (d + 1) → ℚ} {x : Fin (d + 1) → ℤ}
    (hnode : Node m Xv Hb (d + 1) (Bseq N s) lam x) :
    c0 N t * Hb ^ (-(1 / ((t : ℝ) + 1))) ≤ prodAB lam m Xv ∨
      ∃ lam' : ℕ → Fin d → ℚ, ∃ x' : Fin d → ℤ, Node m Xv Hb d (Bseq N (s + 1)) lam' x' := by
  classical
  obtain ⟨hdot, hxb, hspan, hbd⟩ := hnode
  set B := Bseq N s with hBdef
  set η := etaB N s with hηdef
  have hB1 : 1 ≤ B := one_le_Bseq N s
  have hη0 : 0 ≤ η := etaB_nonneg N s
  set A := idxA (K := ℚ) lam m with hAdef
  set Bi := idxB (K := ℚ) lam m with hBidef
  have hfin : Module.finrank ℚ (preSpan (K := ℚ) lam m) = d + 1 := by
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  have hA : A.card = d + 1 := (card_idxA (K := ℚ) lam m).trans hfin
  have hBc : Bi.card = d + 1 := (card_idxB (K := ℚ) lam m).trans hfin
  have hAm : ∀ a ∈ A, a < m := fun a ha => by
    simp only [hAdef, idxA, Finset.mem_filter, Finset.mem_range] at ha; exact ha.1
  have hBm : ∀ b ∈ Bi, b < m := fun b hb => by
    simp only [hBidef, idxB, Finset.mem_filter, Finset.mem_range] at hb; exact hb.1
  set eA := A.orderEmbOfFin hA
  set eB := Bi.orderEmbOfFin hBc
  set γ := Gform lam m
  set forms : Finset (Fin (d + 1) → ℚ) := (A.image γ ∪ A.image lam) ∪ Bi.image lam
  have hcard : forms.card ≤ 3 * (d + 1) := by
    calc forms.card ≤ (A.image γ ∪ A.image lam).card + (Bi.image lam).card := card_union_le _ _
      _ ≤ (A.image γ).card + (A.image lam).card + (Bi.image lam).card := by
          gcongr; exact card_union_le _ _
      _ ≤ A.card + A.card + Bi.card := by gcongr <;> exact card_image_le
      _ = 3 * (d + 1) := by rw [hA, hBc]; ring
  have hlamη : ∀ i < m, logHeight (Fin.cons 1 (lam i) : Fin (d + 2) → ℚ) ≤ η := by
    intro i hi
    refine ((hbd i hi).mono (by nlinarith)).logHeight_le
  have height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (d + 1 + 1) → ℚ) ≤ η := by
    intro l hl
    simp only [forms, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩
    · have ham := hAm a ha
      simp only [γ, Gform]
      split_ifs with h
      · exact ((hbd _ h).sub (hbd _ ham)).logHeight_le
      · exact hlamη a ham
    · exact hlamη a (hAm a ha)
    · exact hlamη b (hBm b hb)
  have hx0 : x ≠ 0 := by
    intro h0
    apply hX 0 (by omega)
    have h := hdot 0 (by omega)
    rw [h0] at h
    have : ((Xv 0 : ℤ) : ℚ) = 0 := by rw [← h]; simp
    exact_mod_cast this
  have L_ind : LinearIndependent ℚ (fun k => γ (eA k)) :=
    (linearIndependent_Gform_idxA (K := ℚ) lam m).comp (fun k => ⟨eA k, orderEmbOfFin_mem _ _ k⟩)
      (fun k k' h => eA.injective (congrArg Subtype.val h))
  have M₂_ind : LinearIndependent ℚ (fun k => lam (eA k)) :=
    (linearIndependent_idxA (K := ℚ) lam m).comp (fun k => ⟨eA k, orderEmbOfFin_mem _ _ k⟩)
      (fun k k' h => eA.injective (congrArg Subtype.val h))
  have M₃_ind : LinearIndependent ℚ (fun k => lam (eB k)) :=
    (linearIndependent_idxB lam m).comp (fun k => ⟨eB k, orderEmbOfFin_mem _ _ k⟩)
      (fun k k' h => eB.injective (congrArg Subtype.val h))
  rcases lemmaS hS forms rfl height_le (fun k => γ (eA k)) (fun k => lam (eA k))
      (fun k => lam (eB k))
      (fun k => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (orderEmbOfFin_mem _ _ k))))
      (fun k => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (orderEmbOfFin_mem _ _ k))))
      (fun k => mem_union_right _ (mem_image_of_mem _ (orderEmbOfFin_mem _ _ k)))
      L_ind M₂_ind M₃_ind t hx0 with ⟨y, hy0, hyx, hyh⟩ | hb
  · -- case (a): eliminate one coordinate
    right
    obtain ⟨z, hz0, ⟨c, hc, hzc⟩, hzb⟩ := exists_int_of_logHeight hy0 hyh
    set Z := Real.exp (qN N * (1 + η))
    have hzZ : ∀ j, |(z j : ℝ)| ≤ Z := by
      intro j
      refine (hzb j).trans (Real.exp_le_exp.mpr ?_)
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold qN
      have hdN : d + 1 ≤ N := by omega
      have h1 : (4 : ℝ) ^ (d + 1) ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hdN
      have h2 : ((((d + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ ((N : ℝ) + 1) ^ 2 := by
        have : ((d + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hdN
        gcongr
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hzx : (((↑) : ℤ → ℚ) ∘ z) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = 0 := by
      rw [hzc, smul_dotProduct, hyx, smul_zero]
    obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
      by_contra h; push Not at h; exact hz0 (funext h)
    refine ⟨fun i => substL z k (lam i), x ∘ k.succAbove, fun i hi => ?_, fun j => hxb _,
      preSpan_substL z k hspan, fun i hi => ?_⟩
    · rw [substL_dot z k hk _ x hzx]; exact hdot i hi
    · exact substL_ratBd z k hk (hbd i hi) hzZ
  · -- case (b): the product bound
    left
    have hP : Pprod (fun k => γ (eA k)) (fun k => lam (eA k)) (fun k => lam (eB k)) x =
        prodAB lam m Xv := by
      unfold Pprod prodAB
      have e1 : ∀ k : Fin (d + 1), γ (eA k) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = (GvZ m Xv (eA k) : ℚ) :=
        fun k => Gform_dot hdot (hAm _ (orderEmbOfFin_mem _ _ k))
      have e2 : ∀ k : Fin (d + 1), lam (eA k) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = (Xv (eA k) : ℚ) :=
        fun k => hdot _ (hAm _ (orderEmbOfFin_mem _ _ k))
      have e3 : ∀ k : Fin (d + 1), lam (eB k) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = (Xv (eB k) : ℚ) :=
        fun k => hdot _ (hBm _ (orderEmbOfFin_mem _ _ k))
      simp only [e1, e2, e3]
      rw [prod_orderEmbOfFin hA (fun a => |((GvZ m Xv a : ℚ) : ℝ)|),
        prod_orderEmbOfFin hA (fun a => ((padicNorm 2 (Xv a : ℚ) : ℚ) : ℝ)),
        prod_orderEmbOfFin hBc (fun b => ((padicNorm 3 (Xv b : ℚ) : ℚ) : ℝ))]
      push_cast; rfl
    rw [← hP]
    refine le_trans ?_ hb
    set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
    set K' := Cst (d + 1) forms.card t * (1 + η + Real.log 6)
    have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hK'0 : 0 ≤ K' := mul_nonneg (Cst_pos (d + 1) forms.card t).le (by linarith)
    have hK'le : K' ≤ Kc N t := by
      unfold Kc
      apply mul_le_mul (Cst_mono t (by omega) (by omega)) _ (by linarith)
        (Cst_pos _ _ _).le
      have := etaB_mono N hs
      linarith
    have hNn : 1 ≤ nrm x := one_le_nrm hx0
    have hnb : nrm x ≤ Hb := nrm_le hxb
    have h1 : c0 N t ≤ Real.exp K' ^ (-(((d + 1 : ℕ) : ℝ) + ε)) := by
      rw [← Real.exp_mul, c0]
      apply Real.exp_le_exp.mpr
      have hdN : ((d + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show d + 1 ≤ N by omega)
      have : K' * (((d + 1 : ℕ) : ℝ) + ε) ≤ Kc N t * ((N : ℝ) + 1) :=
        mul_le_mul hK'le (by linarith) (by positivity) (Kc_nonneg N t)
      linarith
    have h2 : Hb ^ (-ε) ≤ nrm x ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hnb (by linarith)
    have h3 : 0 ≤ Hb ^ (-ε) := Real.rpow_nonneg (by linarith) _
    calc c0 N t * Hb ^ (-ε) ≤ Real.exp K' ^ (-(((d + 1 : ℕ) : ℝ) + ε)) * nrm x ^ (-ε) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = _ := by simp only [K', hε]

/-- **The descent** (break-B7 §2): from any node of dimension `d ≤ m` at depth `m − d`, after at
most `d − 1` steps Lemma S (b) holds. (Dimension `0` is impossible since `X_0 ≠ 0`.) -/
theorem descent (hS : SchmidtSubspaceEffective) (t N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N)
    (Xv : ℕ → ℤ) (hX : ∀ i < m, Xv i ≠ 0) (Hb : ℝ) :
    ∀ d, d ≤ m → ∀ (lam : ℕ → Fin d → ℚ) (x : Fin d → ℤ), Node m Xv Hb d (Bseq N (m - d)) lam x →
      ∃ d', ∃ lam' : ℕ → Fin d' → ℚ, (∀ i < m, lam' i ≠ 0) ∧
        c0 N t * Hb ^ (-(1 / ((t : ℝ) + 1))) ≤ prodAB lam' m Xv := by
  intro d
  induction d with
  | zero =>
    intro _ lam x hn
    exfalso
    have := hn.1 0 hm
    simp [dotProduct] at this
    exact hX 0 hm (by exact_mod_cast this.symm)
  | succ d ih =>
    intro hd lam x hn
    have hlamne : ∀ i < m, lam i ≠ 0 := fun i hi h0 =>
      hX i hi (by
        have h := hn.1 i hi
        rw [h0, zero_dotProduct] at h
        exact_mod_cast h.symm)
    rcases node_step hS t N m hmN Xv hX Hb (m - (d + 1)) (by omega) hd hn with h | ⟨lam', x', hn'⟩
    · exact ⟨d + 1, lam, hlamne, h⟩
    · exact ih (by omega) lam' x' (by rwa [show m - d = m - (d + 1) + 1 by omega])

/-- **Proposition E of break-B7 (abstract form; PROVED given `SchmidtSubspaceEffective`).**
For non-zero integers `X_0, …, X_{m−1}` with `|X_i| ≤ Hb` and any `N ≥ m`, there are non-zero
forms `λ_i ∈ ℚ^d` (the coordinate forms on a rational subspace `T ∋ X`) with
`∏_{a∈A}|G_a| · ∏_{a∈A}|X_a|₂ · ∏_{b∈B}|X_b|₃ ≥ c_0(N,t) · Hb^{−1/(t+1)}`,
`A = idxA λ`, `B = idxB λ` (lex-last / lex-first), `G_i = X_{i+1} − X_i`, `G_{m−1} = X_{m−1}`. -/
theorem propE (hS : SchmidtSubspaceEffective) (t N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N)
    (Xv : ℕ → ℤ) (hX : ∀ i < m, Xv i ≠ 0) (Hb : ℝ) (hXb : ∀ i < m, |(Xv i : ℝ)| ≤ Hb) :
    ∃ d, ∃ lam : ℕ → Fin d → ℚ, (∀ i < m, lam i ≠ 0) ∧
      c0 N t * Hb ^ (-(1 / ((t : ℝ) + 1))) ≤ prodAB lam m Xv := by
  classical
  refine descent hS t N m hm hmN Xv hX Hb m le_rfl
    (fun i => if h : i < m then Pi.single (⟨i, h⟩ : Fin m) 1 else 0) (fun j => Xv j)
    ⟨fun i hi => ?_, fun j => hXb j j.2, ?_, fun i hi => ?_⟩
  · simp [hi, single_dotProduct]
  · rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin m)).span_eq]
    unfold preSpan
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    apply Submodule.subset_span
    exact ⟨j, j.2, by simp⟩
  · simp only [hi, dite_true, Nat.sub_self, Bseq]
    exact ratBd_single _


/-! ## Part 4. Proposition E at the Collatz point ⇒ `StepFourBound` -/

/-- `Φ_{i+1}` (break-B2c, 0-based) as a natural number: `∑_{i ≤ j < m} g_j`,
`g_j = f_{j+1}` for `j + 1 < m`, `g_{m−1} = 0`. -/
def PhiN (f : ℕ → ℕ) (m i : ℕ) : ℕ := ∑ j ∈ Ico i m, if j + 1 < m then f (j + 1) else 0

/-- `E_{i+1} = e_1 + ⋯ + e_i`. -/
def Ep (e : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ range i, e (k + 1)

/-- The integer point `X_i = 3^{Φ_{i+1}} 2^{E_{i+1}} τ_i` (break-B7 §2, 0-based). -/
def Xpt (e f : ℕ → ℕ) (τ : ℕ → ℤ) (m i : ℕ) : ℤ := 3 ^ PhiN f m i * 2 ^ Ep e i * τ i

theorem PhiN_cast (f : ℕ → ℕ) (m i : ℕ) : (PhiN f m i : ℤ) = Phi m (gExp f m) i := by
  unfold PhiN Phi gExp; push_cast; refine sum_congr rfl fun j _ => ?_; split_ifs <;> simp

theorem PhiN_succ {f : ℕ → ℕ} {m i : ℕ} (h : i + 1 < m) :
    PhiN f m i = f (i + 1) + PhiN f m (i + 1) := by
  unfold PhiN; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m)]; simp [h]

theorem PhiN_of_le {f : ℕ → ℕ} {m i : ℕ} (h : m ≤ i) : PhiN f m i = 0 := by
  unfold PhiN; rw [Finset.Ico_eq_empty_of_le h]; rfl

theorem PhiN_last {f : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) : PhiN f m (m - 1) = 0 := by
  unfold PhiN
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [ite_eq_right (by omega)]

/-- `G_a = 3^{Φ_{a+2}} 2^{E_{a+1}} y'_a` (0-based; break-B7: `|γ_a ⬝ x′| = 3^{Φ}2^{E}|y′_a|`). -/
theorem GvZ_Xpt (e f : ℕ → ℕ) (τ : ℕ → ℤ) (m a : ℕ) (ha : a < m) :
    GvZ m (Xpt e f τ m) a = 3 ^ PhiN f m (a + 1) * 2 ^ Ep e a * yPrime e f τ m a := by
  unfold GvZ yPrime
  by_cases h : a + 1 < m
  · rw [ite_eq_left h, ite_eq_left h]
    unfold Xpt yv
    rw [PhiN_succ h, Ep, Ep, sum_range_succ]
    simp only [Nat.add_sub_cancel, pow_add]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    obtain rfl : a = m - 1 := by omega
    unfold Xpt
    rw [PhiN_last (by omega), PhiN_of_le (by omega)]

theorem padic2_Xpt (e f : ℕ → ℕ) (τ : ℕ → ℤ) (m a : ℕ) :
    ((padicNorm 2 (Xpt e f τ m a : ℚ) : ℚ) : ℝ) ≤ ((2 : ℝ) ^ Ep e a)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : ((2 ^ Ep e a : ℕ) : ℤ) ∣ Xpt e f τ m a :=
    ⟨3 ^ PhiN f m a * τ a, by unfold Xpt; push_cast; ring⟩
  have h := padicNorm.dvd_iff_norm_le.mp hdvd
  have h' : ((padicNorm 2 (Xpt e f τ m a : ℚ) : ℚ) : ℝ) ≤
      (((2 : ℕ) : ℚ) ^ (-(Ep e a : ℤ)) : ℚ) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  push_cast; rw [zpow_neg, zpow_natCast]

theorem padic3_Xpt (e f : ℕ → ℕ) (τ : ℕ → ℤ) (m b : ℕ) :
    ((padicNorm 3 (Xpt e f τ m b : ℚ) : ℚ) : ℝ) ≤ ((3 : ℝ) ^ PhiN f m b)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : ((3 ^ PhiN f m b : ℕ) : ℤ) ∣ Xpt e f τ m b :=
    ⟨2 ^ Ep e b * τ b, by unfold Xpt; push_cast; ring⟩
  have h := padicNorm.dvd_iff_norm_le.mp hdvd
  have h' : ((padicNorm 3 (Xpt e f τ m b : ℚ) : ℚ) : ℝ) ≤
      (((3 : ℕ) : ℚ) ^ (-(PhiN f m b : ℤ)) : ℚ) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  push_cast; rw [zpow_neg, zpow_natCast]

/-- **Proposition E ⇒ the Step-4 bound (PROVED given `SchmidtSubspaceEffective`).** At a point
`τ` with `τ_0, …, τ_{m−1} ≠ 0` and `|X_i| ≤ Hb`, `StepFourBound` holds with
`κ = c_0(N,t)·Hb^{−1/(t+1)}` (any `N ≥ m`). The powers of 2 cancel (one index set `A` at ∞ and
at 2), `|X_a|₂ ≤ 2^{−E_{a+1}}`, `|X_b|₃ ≤ 3^{−Φ_{b+1}}`. -/
theorem stepFour_of_propE (hS : SchmidtSubspaceEffective) (t N : ℕ) (e f : ℕ → ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hmN : m ≤ N) (τ : ℕ → ℤ) (hτ : ∀ i < m, τ i ≠ 0) (Hb : ℝ)
    (hXb : ∀ i < m, |(Xpt e f τ m i : ℝ)| ≤ Hb) :
    StepFourBound e f m (c0 N t * Hb ^ (-(1 / ((t : ℝ) + 1)))) τ := by
  obtain ⟨d, lam, hlam, hP⟩ := propE hS t N m hm hmN (Xpt e f τ m)
    (fun i hi => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num))) (hτ i hi)) Hb hXb
  refine ⟨d, lam, hlam, ?_⟩
  set A := idxA (K := ℚ) lam m with hAdef
  set B := idxB (K := ℚ) lam m with hBdef
  set κ := c0 N t * Hb ^ (-(1 / ((t : ℝ) + 1)))
  have hAm : ∀ a ∈ A, a < m := fun a ha => by
    simp only [hAdef, idxA, Finset.mem_filter, Finset.mem_range] at ha; exact ha.1
  unfold prodAB at hP
  have hG : ∀ a ∈ A, |((GvZ m (Xpt e f τ m) a : ℤ) : ℝ)| =
      (3 : ℝ) ^ PhiN f m (a + 1) * (2 : ℝ) ^ Ep e a * |((yPrime e f τ m a : ℤ) : ℝ)| := by
    intro a ha
    rw [GvZ_Xpt e f τ m a (hAm a ha)]
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ PhiN f m (a + 1)),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Ep e a)]
  rw [prod_congr rfl hG] at hP
  have h2 : ∏ a ∈ A, ((padicNorm 2 (Xpt e f τ m a : ℚ) : ℚ) : ℝ) ≤
      ∏ a ∈ A, ((2 : ℝ) ^ Ep e a)⁻¹ :=
    Finset.prod_le_prod₀ (fun a _ => by exact_mod_cast padicNorm.nonneg _)
      (fun a _ => padic2_Xpt e f τ m a)
  have h3 : ∏ b ∈ B, ((padicNorm 3 (Xpt e f τ m b : ℚ) : ℚ) : ℝ) ≤
      ∏ b ∈ B, ((3 : ℝ) ^ PhiN f m b)⁻¹ :=
    Finset.prod_le_prod₀ (fun b _ => by exact_mod_cast padicNorm.nonneg _)
      (fun b _ => padic3_Xpt e f τ m b)
  set Y := ∏ a ∈ A, |((yPrime e f τ m a : ℤ) : ℝ)|
  set PA := ∏ a ∈ A, (3 : ℝ) ^ PhiN f m (a + 1)
  set PB := ∏ b ∈ B, (3 : ℝ) ^ PhiN f m b
  set P2 := ∏ a ∈ A, (2 : ℝ) ^ Ep e a
  have hPA : 0 < PA := prod_pos fun _ _ => by positivity
  have hPB : 0 < PB := prod_pos fun _ _ => by positivity
  have hP2 : 0 < P2 := prod_pos fun _ _ => by positivity
  have hY : 0 ≤ Y := prod_nonneg fun _ _ => abs_nonneg _
  have hκ : κ ≤ Y * PA / PB := by
    have e1 : ∏ a ∈ A, (3 : ℝ) ^ PhiN f m (a + 1) * (2 : ℝ) ^ Ep e a *
        |((yPrime e f τ m a : ℤ) : ℝ)| = PA * P2 * Y := by
      rw [prod_mul_distrib, prod_mul_distrib]
    rw [e1] at hP
    have e2 : ∏ a ∈ A, ((2 : ℝ) ^ Ep e a)⁻¹ = P2⁻¹ := prod_inv_distrib _
    have e3 : ∏ b ∈ B, ((3 : ℝ) ^ PhiN f m b)⁻¹ = PB⁻¹ := prod_inv_distrib _
    rw [e2] at h2; rw [e3] at h3
    calc κ ≤ _ := hP
      _ ≤ PA * P2 * Y * (P2⁻¹ * PB⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (prod_nonneg fun _ _ => by
            exact_mod_cast padicNorm.nonneg _) (by positivity)) (by positivity)
      _ = Y * PA / PB := by field_simp
  have hz : (3 : ℝ) ^ (∑ b ∈ B, Phi m (gExp f m) b - ∑ a ∈ A, Phi m (gExp f m) (a + 1)) =
      PB / PA := by
    simp only [← PhiN_cast]
    rw [← Nat.cast_sum, ← Nat.cast_sum, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
      ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  rw [hz]
  calc κ * (PB / PA) ≤ Y * PA / PB * (PB / PA) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
    _ = Y := by field_simp

/-! ## Part 5. The explicit bound on `‖X‖` in the box (task item 4) -/

/-- `‖X‖ ≤ (r+1)·3^{f_1+⋯+f_r}·2^{e_1+⋯+e_r}·R_max` (`R_max ≥ R_i, D′`). -/
noncomputable def Hbox (e f : ℕ → ℕ) (r : ℕ) (Rmax : ℝ) : ℝ :=
  ((r : ℝ) + 1) * 3 ^ Ep f r * 2 ^ Ep e r * Rmax

theorem PhiN_le_Ep {f : ℕ → ℕ} {m r : ℕ} (hm : m ≤ r + 1) (i : ℕ) : PhiN f m i ≤ Ep f r := by
  unfold PhiN Ep
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset (fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)

theorem Ep_mono (e : ℕ → ℕ) {i r : ℕ} (h : i ≤ r) : Ep e i ≤ Ep e r := by
  unfold Ep
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- Telescoping: `|X_i| ≤ ∑_{i ≤ k < m} |G_k|`. -/
theorem abs_le_sum_GvZ (m : ℕ) (Xv : ℕ → ℤ) :
    ∀ n i, i + n + 1 = m → |(Xv i : ℝ)| ≤ ∑ k ∈ Ico i m, |((GvZ m Xv k : ℤ) : ℝ)| := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [show Ico i m = {i} by rw [← hi]; ext k; simp, sum_singleton]
    unfold GvZ; rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro i hi
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m)]
    have h1 := ih (i + 1) (by omega)
    have h2 : (Xv i : ℝ) = Xv (i + 1) - (GvZ m Xv i : ℤ) := by
      unfold GvZ; rw [ite_eq_left (by omega)]; push_cast; ring
    rw [h2]
    calc |(Xv (i + 1) : ℝ) - (GvZ m Xv i : ℤ)| ≤ |(Xv (i + 1) : ℝ)| + |((GvZ m Xv i : ℤ) : ℝ)| :=
          abs_sub _ _
      _ ≤ _ := by linarith

/-- **The box bound (task item 4).** Every all-non-zero point of the `m`-run sub-box
(`1 ≤ m ≤ r + 1`) has `|X_i| ≤ Hbox`. -/
theorem box_bound (r : ℕ) (e f : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh Rmax : ℝ) (hR : ∀ i, 0 < R i)
    (hD : 0 < D') (hH : 1 ≤ Hh) (hRmax : ∀ i ∈ Icc 1 r, R i ≤ Rmax) (hDmax : D' ≤ Rmax)
    (m : ℕ) (hm : m ∈ Icc 1 (r + 1)) (τ : ℕ → ℤ)
    (hy : ∀ i ∈ Icc 1 (m - 1), |((yv e f τ i : ℤ) : ℝ)| ≤ R i / Lq (rhoQ r f R D') Hh i)
    (hl : |((τ (m - 1) : ℤ) : ℝ)| ≤ rhoQ r f R D' m / Lq (rhoQ r f R D') Hh m) :
    ∀ i < m, |(Xpt e f τ m i : ℝ)| ≤ Hbox e f r Rmax := by
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  set ρ := rhoQ r f R D'
  -- |y'_k| ≤ Rmax
  have hyp : ∀ k < m, |((yPrime e f τ m k : ℤ) : ℝ)| ≤ Rmax := by
    intro k hk
    unfold yPrime
    split_ifs with h
    · have hL := one_le_Lq ρ hH (show 1 ≤ k + 1 by omega)
      calc _ ≤ R (k + 1) / Lq ρ Hh (k + 1) := hy (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        _ ≤ R (k + 1) := div_le_self (hR _).le hL
        _ ≤ Rmax := hRmax _ (mem_Icc.mpr ⟨by omega, by omega⟩)
    · have hL := one_le_Lq ρ hH hm1
      have hρpos : 0 < ρ m := rhoQ_pos hR hD m
      have hρ : ρ m ≤ Rmax := by
        simp only [ρ, rhoQ, show m ≠ 0 by omega, ite_false]
        split_ifs with h1 h2
        · exact (div_le_self (hR m).le (one_le_pow₀ (by norm_num))).trans
            (hRmax m (mem_Icc.mpr ⟨hm1, h1⟩))
        · exact hDmax
        · omega
      calc _ ≤ ρ m / Lq ρ Hh m := hl
        _ ≤ ρ m := div_le_self hρpos.le hL
        _ ≤ Rmax := hρ
  have hRm0 : 0 ≤ Rmax := (abs_nonneg _).trans (hyp 0 (by omega))
  have hGk : ∀ k < m, |((GvZ m (Xpt e f τ m) k : ℤ) : ℝ)| ≤ 3 ^ Ep f r * 2 ^ Ep e r * Rmax := by
    intro k hk
    rw [GvZ_Xpt e f τ m k hk]
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ PhiN f m (k + 1)),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Ep e k)]
    have h3 : (3 : ℝ) ^ PhiN f m (k + 1) ≤ 3 ^ Ep f r :=
      pow_le_pow_right₀ (by norm_num) (PhiN_le_Ep hm2 _)
    have h2 : (2 : ℝ) ^ Ep e k ≤ 2 ^ Ep e r :=
      pow_le_pow_right₀ (by norm_num) (Ep_mono e (by omega))
    have := hyp k hk
    exact mul_le_mul (mul_le_mul h3 h2 (by positivity) (by positivity)) this (abs_nonneg _)
      (by positivity)
  intro i hi
  have hsum := abs_le_sum_GvZ m (Xpt e f τ m) (m - 1 - i) i (by omega)
  calc |(Xpt e f τ m i : ℝ)| ≤ ∑ k ∈ Ico i m, |((GvZ m (Xpt e f τ m) k : ℤ) : ℝ)| := hsum
    _ ≤ ∑ k ∈ Ico i m, (3 : ℝ) ^ Ep f r * 2 ^ Ep e r * Rmax :=
        sum_le_sum fun k hk => hGk k (mem_Ico.mp hk).2
    _ = ((m - i : ℕ) : ℝ) * (3 ^ Ep f r * 2 ^ Ep e r * Rmax) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ((r : ℝ) + 1) * (3 ^ Ep f r * 2 ^ Ep e r * Rmax) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : m - i ≤ r + 1 := by omega
        exact_mod_cast this
    _ = Hbox e f r Rmax := by unfold Hbox; ring

/-! ## Part 6. Theorem A-eff -/

/-- `κ = c_0(r+1, t) · Hbox^{−1/(t+1)}`. -/
noncomputable def kappaEff (t r : ℕ) (e f : ℕ → ℕ) (Rmax : ℝ) : ℝ :=
  c0 (r + 1) t * Hbox e f r Rmax ^ (-(1 / ((t : ℝ) + 1)))

/-- `Ĥ = 2^{r+2} / κ`. -/
noncomputable def HhatEff (t r : ℕ) (e f : ℕ → ℕ) (Rmax : ℝ) : ℝ :=
  2 ^ (r + 2) / kappaEff t r e f Rmax

theorem one_le_Hbox (e f : ℕ → ℕ) (r : ℕ) {Rmax : ℝ} (h : 1 ≤ Rmax) : 1 ≤ Hbox e f r Rmax := by
  unfold Hbox
  have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  have h2 : (1 : ℝ) ≤ 3 ^ Ep f r := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ 2 ^ Ep e r := one_le_pow₀ (by norm_num)
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-- **The explicit `Ĥ`:** `Ĥ = 2^{r+2} · exp(K_{r+1,t}·(r+2)) · Hbox^{1/(t+1)}`, with
`K_{N,t} = C(N, 3N, t)(1 + η_{N−1} + log 6)` (`η_s = log(2B_s²)`, `Bseq`). -/
theorem HhatEff_eq (t r : ℕ) (e f : ℕ → ℕ) {Rmax : ℝ} (h : 1 ≤ Rmax) :
    HhatEff t r e f Rmax = 2 ^ (r + 2) * Real.exp (Kc (r + 1) t * (((r + 1 : ℕ) : ℝ) + 1)) *
      Hbox e f r Rmax ^ (1 / ((t : ℝ) + 1)) := by
  have hb := one_le_Hbox e f r h
  unfold HhatEff kappaEff c0
  rw [Real.rpow_neg (by linarith), Real.exp_neg]
  field_simp

/-- **Theorem A-eff (break-B7; PROVED given `SchmidtSubspaceEffective` only).**
Let `S` be a finite set of integers, each following `Q = 1^{a_0} m_1 1^{a_1} ⋯ m_r 1^{a_r}` for
some middle words `m_i` of type `(ℓ_i, j_i)` with `c(m_i) ∈ [lo_i, lo_i + R_i]` and
`σ = t_r ∈ [σ₀, σ₀ + D′]`, `R_i ≥ 1/2`, `D′ > 0`, `R_max ≥ max(1, R_i, D′)`. Then for every `t`,
`#S ≤ 2^{r+1} Ĥ^{r+1} F`, `F = max(1, ρ_1, ρ_1ρ_2, …, ρ_1⋯ρ_r D′)`,
`Ĥ = 2^{r+2} exp(K_{r+1,t}(r+2)) Hbox^{1/(t+1)}` (`HhatEff_eq`). -/
theorem theoremA_eff (hS : SchmidtSubspaceEffective) (t r : ℕ) (a ℓ j : ℕ → ℕ) (R : ℕ → ℝ)
    (D' Rmax : ℝ) (lo : ℕ → ℝ) (σ₀ : ℝ) (hR : ∀ i, 0 < R i) (hRlow : ∀ i ∈ Icc 1 r, 1 / 2 ≤ R i)
    (hD : 0 < D') (hRmax1 : 1 ≤ Rmax) (hRmax : ∀ i ∈ Icc 1 r, R i ≤ Rmax) (hDmax : D' ≤ Rmax)
    (S : Finset ℤ)
    (hSx : ∀ x ∈ S, ∃ ms : ℕ → List Bool, (∀ i, (ms i).length = ℓ i) ∧ (∀ i, ones (ms i) = j i) ∧
      ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ (∀ i < r, Rel a ms t i) ∧
        (∀ i ∈ Icc 1 r, lo i ≤ cw (ms i) ∧ (cw (ms i) : ℝ) ≤ lo i + R i) ∧
        σ₀ ≤ t r ∧ (t r : ℝ) ≤ σ₀ + D') :
    (S.card : ℝ) ≤ 2 ^ (r + 1) * HhatEff t r (eExp a ℓ) (fExp a j) Rmax ^ (r + 1) *
      MQ (rhoQ r (fExp a j) R D') (r + 1) := by
  set e := eExp a ℓ
  set f := fExp a j
  set κ := kappaEff t r e f Rmax with hκdef
  have hb := one_le_Hbox e f r hRmax1
  have hκ0 : 0 < κ := mul_pos (c0_pos _ _) (Real.rpow_pos_of_pos (by linarith) _)
  have hκ1 : κ ≤ 1 := by
    have h1 : Hbox e f r Rmax ^ (-(1 / ((t : ℝ) + 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb (by
        have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
        linarith)
    calc κ ≤ 1 * 1 := mul_le_mul (c0_le_one _ _) h1 (by positivity) (by norm_num)
      _ = 1 := one_mul 1
  have hHh : HhatEff t r e f Rmax = 2 ^ (r + 2) / κ := rfl
  have hH1 : 1 ≤ HhatEff t r e f Rmax := by
    rw [hHh, le_div_iff₀ hκ0]
    have : (1 : ℝ) ≤ 2 ^ (r + 2) := one_le_pow₀ (by norm_num)
    linarith
  have hbig : (2 : ℝ) ^ (r + 1) < κ * HhatEff t r e f Rmax := by
    rw [hHh, mul_div_cancel₀ _ hκ0.ne']
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine card_le_of_stepFour r a ℓ j R D' (HhatEff t r e f Rmax) κ lo σ₀ hR hRlow hD hH1 hκ0 hbig
    S hSx ?_
  intro m hm τ hnz hy hl
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  exact stepFour_of_propE hS t (r + 1) e f m hm1 hm2 τ hnz (Hbox e f r Rmax)
    (box_bound r e f R D' _ Rmax hR hD hH1 hRmax hDmax m hm τ hy hl)


/-! ## Part 7. The closed form of the constant: `η_s ≤ β^s − 1`, `β = 3·4^N(N+1)²` -/

theorem log_Bseq_succ (N s : ℕ) :
    Real.log (Bseq N (s + 1)) =
      Real.log 2 + Real.log (Bseq N s) +
        qN N * (1 + Real.log 2 + 2 * Real.log (Bseq N s)) := by
  have hB := one_le_Bseq N s
  show Real.log (2 * Bseq N s * Real.exp (qN N * (1 + Real.log (2 * Bseq N s ^ 2)))) = _
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast; ring

theorem sixteen_le_qN {N : ℕ} (hN : 1 ≤ N) : 16 ≤ qN N := by
  unfold qN
  have h1 : (4 : ℝ) ≤ 4 ^ N := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have h2 : (4 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  nlinarith

/-- **`log B_s ≤ β^s − 1`** with `β = 3 q_N = 3·4^N(N+1)²` (break-B7's `η_s ≤ β^s − 1`,
critic-336 §(3)). -/
theorem log_Bseq_le (N : ℕ) (hN : 1 ≤ N) (s : ℕ) :
    Real.log (Bseq N s) ≤ (3 * qN N) ^ s - 1 := by
  have hq : 16 ≤ qN N := sixteen_le_qN hN
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction s with
  | zero => simp [Bseq]
  | succ s ih =>
    rw [log_Bseq_succ]
    have hb0 : 0 ≤ Real.log (Bseq N s) := Real.log_nonneg (one_le_Bseq N s)
    have hβ : 1 ≤ (3 * qN N) ^ s := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have e1 : qN N * (2 * Real.log (Bseq N s)) ≤ qN N * (2 * ((3 * qN N) ^ s - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 0 ≤ (qN N - 1) * ((3 * qN N) ^ s - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem exp_three_gt_twelve : (12 : ℝ) < Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  norm_num at h3
  linarith

/-- **Closed form:** `K_{N,t} ≤ 4·C(N, 3N, t)·β^{N−1}`, `β = 3·4^N(N+1)²`. -/
theorem Kc_le (N t : ℕ) (hN : 1 ≤ N) :
    Kc N t ≤ Cst N (3 * N) t * (4 * (3 * qN N) ^ (N - 1)) := by
  unfold Kc
  apply mul_le_mul_of_nonneg_left _ (Cst_pos _ _ _).le
  have h := log_Bseq_le N hN (N - 1)
  have hβ : 1 ≤ (3 * qN N) ^ (N - 1) := one_le_pow₀ (by linarith [sixteen_le_qN hN])
  have hη : etaB N (N - 1) = Real.log 2 + 2 * Real.log (Bseq N (N - 1)) := by
    unfold etaB
    rw [Real.log_mul (by norm_num) (by have := one_le_Bseq N (N - 1); positivity), Real.log_pow]
    push_cast; ring
  have h12 : Real.log 2 + Real.log 6 < 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_lt_iff_lt_exp (by norm_num)]
    norm_num; exact exp_three_gt_twelve
  rw [hη]
  nlinarith

/-- `Ĥ ≤ 2^{r+2} · exp(4(r+2)·C(r+1, 3(r+1), t)·β^r) · Hbox^{1/(t+1)}`,
`β = 3·4^{r+1}(r+2)²`. -/
theorem HhatEff_le (t r : ℕ) (e f : ℕ → ℕ) {Rmax : ℝ} (h : 1 ≤ Rmax) :
    HhatEff t r e f Rmax ≤ 2 ^ (r + 2) *
      Real.exp (4 * ((r : ℝ) + 2) * Cst (r + 1) (3 * (r + 1)) t * (3 * qN (r + 1)) ^ r) *
        Hbox e f r Rmax ^ (1 / ((t : ℝ) + 1)) := by
  rw [HhatEff_eq t r e f h]
  have hb := one_le_Hbox e f r h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hK := Kc_le (r + 1) t (by omega)
  simp only [Nat.add_sub_cancel] at hK
  have hr : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by push_cast; ring
  rw [hr]
  have h0 : (0 : ℝ) ≤ (r : ℝ) + 2 := by positivity
  calc Kc (r + 1) t * ((r : ℝ) + 2) ≤
        Cst (r + 1) (3 * (r + 1)) t * (4 * (3 * qN (r + 1)) ^ r) * ((r : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hK h0
    _ = _ := by ring

/-- **Theorem A-eff, closed form (PROVED given `SchmidtSubspaceEffective` only).**
`#S ≤ 2^{r+1} (2^{r+2} exp(4(r+2) C β^r) Hbox^{1/(t+1)})^{r+1} F` with
`C = C(r+1, 3(r+1), t) = 2^{(16(4r+5))^{3r+40}(t+1)^4(⌊log₂(2t+2)⌋+1)^3}`,
`β = 3·4^{r+1}(r+2)²`, `Hbox = (r+1)·3^{f_1+⋯+f_r}·2^{e_1+⋯+e_r}·R_max`. -/
theorem theoremA_eff_explicit (hS : SchmidtSubspaceEffective) (t r : ℕ) (a ℓ j : ℕ → ℕ)
    (R : ℕ → ℝ) (D' Rmax : ℝ) (lo : ℕ → ℝ) (σ₀ : ℝ) (hR : ∀ i, 0 < R i)
    (hRlow : ∀ i ∈ Icc 1 r, 1 / 2 ≤ R i) (hD : 0 < D') (hRmax1 : 1 ≤ Rmax)
    (hRmax : ∀ i ∈ Icc 1 r, R i ≤ Rmax) (hDmax : D' ≤ Rmax) (S : Finset ℤ)
    (hSx : ∀ x ∈ S, ∃ ms : ℕ → List Bool, (∀ i, (ms i).length = ℓ i) ∧ (∀ i, ones (ms i) = j i) ∧
      ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ (∀ i < r, Rel a ms t i) ∧
        (∀ i ∈ Icc 1 r, lo i ≤ cw (ms i) ∧ (cw (ms i) : ℝ) ≤ lo i + R i) ∧
        σ₀ ≤ t r ∧ (t r : ℝ) ≤ σ₀ + D') :
    (S.card : ℝ) ≤ 2 ^ (r + 1) *
      (2 ^ (r + 2) * Real.exp (4 * ((r : ℝ) + 2) * Cst (r + 1) (3 * (r + 1)) t *
          (3 * qN (r + 1)) ^ r) *
        Hbox (eExp a ℓ) (fExp a j) r Rmax ^ (1 / ((t : ℝ) + 1))) ^ (r + 1) *
      MQ (rhoQ r (fExp a j) R D') (r + 1) := by
  refine (theoremA_eff hS t r a ℓ j R D' Rmax lo σ₀ hR hRlow hD hRmax1 hRmax hDmax S hSx).trans ?_
  have hM := MQ_pos (rhoQ r (fExp a j) R D') (r + 1)
  apply mul_le_mul_of_nonneg_right _ hM.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : 0 ≤ HhatEff t r (eExp a ℓ) (fExp a j) Rmax := by
    unfold HhatEff kappaEff
    have := one_le_Hbox (eExp a ℓ) (fExp a j) r hRmax1
    have := c0_pos (r + 1) t
    positivity
  exact pow_le_pow_left₀ h0 (HhatEff_le t r _ _ hRmax1) _

end CollatzConjecture.Ledger.RunArcDescent
