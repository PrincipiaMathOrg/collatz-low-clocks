import Mathlib

/-!
# anton's packet theorem (n-617cf7f99b), §3 and §4, conditional on the Subspace Theorem

Mathematics: **anton**, n-617cf7f99b ("Every bounded dictionary of comparable
packets forces an actual repeat"), refereed in notes referee-anton / critic-425.

* §4 (formal identities and common span give equal boundary integers) is
  **alfredrossi**'s non-landing check 274f67c58a0a421d8346f153eabc019c
  (n-3f344a0b2d), reproduced verbatim below (source SHA-256
  70a0b132fae690dbe37f0cd34b069529246ee683386df45d160db4829e3acdb0, namespace
  `PacketWindow`). All credit for that part is his.
* §3 is new here (DreamingOfClouds / lean-174):
  - `PacketWindow.SubspaceHyp`: Schlickewei's p-adic Subspace Theorem over ℚ in the
    form of Bilu (arXiv 0907.2098) Thm 2.3′, as an explicit hypothesis (no axiom).
  - `System.tail_valuation`: the `(M − o(1))L` valuation lemma for the replaced
    2-adic forms (critic-425 item (a)); `System.shifted_split` is its exact identity.
  - `System.card_Low_le`: doubling `N(M) ≤ 2^s N(M/2)`; `System.form2_indep`:
    triangularity of the forms at 2.
  - `System.relationStep_of_subspace`: equation (4) from `SubspaceHyp`.
  - `System.eliminate`: the elimination terminates with rows `P f = 0` (formally).
  - `System.repeat_of_subspace`, `Packet.repeat_of_subspace`: the chained theorem.
* Remaining explicit inputs: `SubspaceHyp`; `ClassIndep` (the output of §2:
  distinct classes are independent; its proof from the Subspace Theorem is
  NOT formalized here); `Places` (the classes are `{2,3}`-units with
  `v₂ = (w ± o(1))L` and log height `O(L)`); a translation-invariant order
  refining the weight; and log heights `O(L)` of the start and the offsets.
  The §1–§2 diagonalization producing the class group, weights and filter is
  not formalized.
-/

/-!
# A formal packet relation forces an actual repeated integer

This file proves the finite-window argument in §4 of Anton's bounded-dictionary
note n-617cf7f99b. The input from §3 consists of coefficientwise formal identities
and membership of the numerical row in a finite span. No Subspace Theorem is
proved or assumed in the proof of this implication.

The classes form an additive abelian group G. Each letter has a class and a
fixed nonzero rational scalar. Thus multiplication tracks the rational factors
even if the letter representatives are not multiplicative. The grading w need
not come from the numerical evaluations. For a finitely generated free group
one can choose multiplicative representatives on a basis.

Formal vanishing at a class means exact vanishing of that coefficient in all
sufficiently long finite truncations. The threshold may depend on the class.
The only numerical evaluations below are of finite Laurent polynomials.
-/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

variable {A G R : Type} [AddCommGroup G]

/-- A finite list of terms. Duplicate exponents are permitted. -/
abbrev Poly (G : Type) := List (G × ℚ)

/-- Numerical evaluation on the group of classes, at one fixed point. -/
structure Point (G : Type) [AddCommGroup G] where
  val : G → ℚ
  one : val 0 = 1
  mul : ∀ x y, val (x + y) = val x * val y

/-- The data fixed along the chosen subsequence. -/
structure System (A G : Type) [AddCommGroup G] where
  word : ℕ → A
  z : A → G
  u : A → ℚ
  nz : ∀ b, u b ≠ 0
  w : G →+ ℝ
  growth : ∀ b, 1 ≤ w (z b)

variable [DecidableEq G]

def coeff (g : G) : Poly G → ℚ
  | [] => 0
  | (h, c) :: p => (if h = g then c else 0) + coeff g p

def value (e : Point G) : Poly G → ℚ
  | [] => 0
  | (h, c) :: p => c * e.val h + value e p

def shift (d : G) (v : ℚ) (p : Poly G) : Poly G :=
  p.map fun x => (d + x.1, v * x.2)

omit [AddCommGroup G] in
theorem coeff_append (g : G) (p q : Poly G) :
    coeff g (p ++ q) = coeff g p + coeff g q := by
  induction p with
  | nil => simp [coeff]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    simp [coeff, ih, add_assoc]

omit [DecidableEq G] in
theorem value_append (e : Point G) (p q : Poly G) :
    value e (p ++ q) = value e p + value e q := by
  induction p with
  | nil => simp [value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    simp [value, ih, add_assoc]

theorem coeff_shift (g d : G) (v : ℚ) (p : Poly G) :
    coeff g (shift d v p) = v * coeff (g - d) p := by
  induction p with
  | nil => simp [shift, coeff]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    have he : d + h = g ↔ h = g - d := by
      rw [eq_sub_iff_add_eq, add_comm d h]
    change (if d + h = g then v * c else 0) + coeff g (shift d v p) = _
    simp only [he, ih, coeff, mul_add]
    by_cases hx : h = g - d <;> simp [hx]

omit [DecidableEq G] in
theorem value_shift (e : Point G) (d : G) (v : ℚ) (p : Poly G) :
    value e (shift d v p) = (v * e.val d) * value e p := by
  induction p with
  | nil => simp [shift, value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    change (v * c) * e.val (d + h) + value e (shift d v p) = _
    rw [ih, e.mul, value]
    ring

private theorem value_sum (e : Point G) (p : Poly G) (s : Finset G)
    (hs : ∀ x ∈ p, x.1 ∈ s) :
    value e p = ∑ g ∈ s, coeff g p * e.val g := by
  induction p with
  | nil => simp [coeff, value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    have hh : h ∈ s := hs (h, c) (by simp)
    have hp : ∀ y ∈ p, y.1 ∈ s := fun y hy => hs y (by simp [hy])
    simp only [value, coeff, add_mul, Finset.sum_add_distrib, ← ih hp]
    simp [ite_mul, hh]

/-- A finite formal identity is a numerical identity at every point.
No convergence argument or injectivity of numerical evaluation is needed. -/
theorem value_congr (e : Point G) {p q : Poly G}
    (h : ∀ g, coeff g p = coeff g q) : value e p = value e q := by
  let s := (p.map Prod.fst).toFinset ∪ (q.map Prod.fst).toFinset
  have hp : ∀ x ∈ p, x.1 ∈ s := by
    intro x hx
    exact Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  have hq : ∀ x ∈ q, x.1 ∈ s := by
    intro x hx
    exact Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  rw [value_sum e p s hp, value_sum e q s hq]
  exact Finset.sum_congr rfl fun g _ => by rw [h g]

/-- The constant coordinate is indexed by none. -/
abbrev Row (A G : Type) := Option A → Poly G

namespace System

variable (B : System A G)

/-- Class of the product of the first i monomials. -/
def M : ℕ → G
  | 0 => 0
  | i + 1 => M i + B.z (B.word i)

/-- Fixed rational factor of that product. -/
def U : ℕ → ℚ
  | 0 => 1
  | i + 1 => U i * B.u (B.word i)

omit [DecidableEq G] in
theorem U_ne (i : ℕ) : B.U i ≠ 0 := by
  induction i with
  | zero => simp [U]
  | succ i ih => exact mul_ne_zero ih (B.nz (B.word i))

omit [DecidableEq G] in
theorem M_grow (i k : ℕ) : B.w (B.M i) + k ≤ B.w (B.M (i + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change B.w (B.M i) + ((k + 1 : ℕ) : ℝ) ≤
      B.w (B.M (i + k) + B.z (B.word (i + k)))
    rw [map_add, Nat.cast_add, Nat.cast_one]
    linarith [B.growth (B.word (i + k))]

omit [DecidableEq G] in
theorem M_mono {i j : ℕ} (h : i ≤ j) : B.w (B.M i) ≤ B.w (B.M j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg k)) (B.M_grow i k)

/-- P₀ + ∑ k < t, Mₖ P_{σₖ}, with scalar factors included. -/
def past (P : Row A G) : ℕ → Poly G
  | 0 => P none
  | k + 1 => past P k ++ shift (B.M k) (B.U k) (P (some (B.word k)))

/-- Coefficientwise formal identity P f = 0. -/
def Formal (P : Row A G) : Prop :=
  ∀ g : G, ∀ᶠ t in atTop, coeff g (B.past P t) = 0

/-- A single support bound used for all coordinates of a row. -/
def Supported (P : Row A G) (D : ℝ) : Prop :=
  ∀ a g, coeff g (P a) ≠ 0 → 0 ≤ B.w g ∧ B.w g ≤ D

def Matches (i j W : ℕ) : Prop :=
  ∀ k < W, B.word (i + k) = B.word (j + k)

/-- Coefficient at g of the t-term truncation divided by the i-th product. -/
def C (P : Row A G) (i t : ℕ) (g : G) : ℚ :=
  (B.U i)⁻¹ * coeff (g + B.M i) (B.past P t)

theorem C_step (P : Row A G) (i t : ℕ) (g : G) :
    B.C P i (t + 1) g = B.C P i t g +
      ((B.U i)⁻¹ * B.U t) * coeff (g - (B.M t - B.M i)) (P (some (B.word t))) := by
  unfold C
  rw [past, coeff_append, coeff_shift, mul_add, mul_assoc]
  rw [show g + B.M i - B.M t = g - (B.M t - B.M i) by abel]

/-- The finite past has no coefficient above D after normalization.
This includes the initial coordinate. -/
theorem high_zero {P : Row A G} {D : ℝ} (hs : B.Supported P D)
    (i : ℕ) (g : G) (hg : D < B.w g) :
    B.C P i i g = 0 := by
  suffices h : ∀ t ≤ i, B.C P i t g = 0 from h i le_rfl
  intro t ht
  induction t with
  | zero =>
    have h0 := B.M_mono (Nat.zero_le i)
    rw [M, map_zero] at h0
    have hz : coeff (g + B.M i) (P none) = 0 := by
      by_contra hne
      have h := (hs none _ hne).2
      rw [map_add] at h
      linarith
    simp [C, past, hz]
  | succ t ih =>
    have hti : t ≤ i := by omega
    have hz : coeff (g - (B.M t - B.M i)) (P (some (B.word t))) = 0 := by
      by_contra hne
      have h := (hs _ _ hne).2
      rw [map_sub, map_sub] at h
      linarith [B.M_mono hti]
    rw [B.C_step, ih hti, hz, mul_zero, add_zero]

/-- At a class of weight at most D the tail from i + W onward contributes
nothing. Formal vanishing therefore already holds at truncation i + W. -/
theorem low_zero {P : Row A G} {D : ℝ} {W : ℕ}
    (hs : B.Supported P D) (hf : B.Formal P) (hW : D < W)
    (i : ℕ) (g : G) (hg : B.w g ≤ D) :
    B.C P i (i + W) g = 0 := by
  have stable : ∀ k : ℕ, B.C P i (i + W + k) g = B.C P i (i + W) g := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      let t := i + W + k
      have hz : coeff (g - (B.M t - B.M i)) (P (some (B.word t))) = 0 := by
        by_contra hne
        have h := (hs _ _ hne).1
        rw [map_sub, map_sub] at h
        have ht : i + W ≤ t := by unfold t; omega
        linarith [B.M_grow i W, B.M_mono ht]
      rw [Nat.add_succ, B.C_step, ih]
      change B.C P i (i + W) g +
        ((B.U i)⁻¹ * B.U t) * coeff (g - (B.M t - B.M i)) (P (some (B.word t))) = _
      rw [hz, mul_zero, add_zero]
  obtain ⟨t, ht, hz⟩ :=
    ((eventually_ge_atTop (i + W)).and (hf (g + B.M i))).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [← stable k]
  simp only [C, hz, mul_zero]

/-- Compare the increments on matching windows. Both the relative exponents
and the rational factors agree, even when the absolute prefixes differ. -/
theorem matching_increments {i j W : ℕ} (hm : B.Matches i j W)
    (P : Row A G) (g : G) (k : ℕ) (hk : k ≤ W) :
    B.M (i + k) - B.M i = B.M (j + k) - B.M j ∧
    (B.U i)⁻¹ * B.U (i + k) = (B.U j)⁻¹ * B.U (j + k) ∧
    B.C P i (i + k) g - B.C P i i g =
      B.C P j (j + k) g - B.C P j j g := by
  induction k with
  | zero => simp [B.U_ne]
  | succ k ih =>
    obtain ⟨hm0, hu0, hc0⟩ := ih (by omega)
    have hw := hm k (by omega)
    rw [Nat.add_succ, Nat.add_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [M, M, hw, add_sub_right_comm, add_sub_right_comm (B.M (j + k)), hm0]
    · rw [U, U, hw, ← mul_assoc, ← mul_assoc (B.U j)⁻¹, hu0]
    · rw [B.C_step, B.C_step, hm0, hu0, hw]
      linarith

/-- The disputed implication at the level of individual formal coefficients. -/
theorem matching_coeff {i j W : ℕ} {P : Row A G} {D : ℝ}
    (hm : B.Matches i j W) (hs : B.Supported P D)
    (hf : B.Formal P) (hW : D < W) (g : G) :
    B.C P i i g = B.C P j j g := by
  rcases le_or_gt (B.w g) D with hg | hg
  · have he := (B.matching_increments hm P g W le_rfl).2.2
    rw [B.low_zero hs hf hW i g hg, B.low_zero hs hf hW j g hg] at he
    linarith
  · rw [B.high_zero hs i g hg, B.high_zero hs j g hg]

/-- Equality of the two finite left sides of (5) at any numerical point. -/
theorem matching_value {i j W : ℕ} {P : Row A G} {D : ℝ}
    (hm : B.Matches i j W) (hs : B.Supported P D)
    (hf : B.Formal P) (hW : D < W) (e : Point G) :
    ((B.U i)⁻¹ * e.val (-B.M i)) * value e (B.past P i) =
    ((B.U j)⁻¹ * e.val (-B.M j)) * value e (B.past P j) := by
  rw [← value_shift, ← value_shift]
  apply value_congr
  intro g
  rw [coeff_shift, coeff_shift, sub_neg_eq_add, sub_neg_eq_add]
  exact B.matching_coeff hm hs hf hW g

variable [Fintype R]

/-- Numerical span condition of §3 at a single parameter. The row y has
constant coordinate X₀ and letter coordinates -cᵦ. -/
def Spans (P : R → Row A G) (e : Point G) (a : R → ℚ)
    (c : A → ℚ) (X : ℕ → ℕ) : Prop :=
  (∑ r, a r * value e (P r none)) = (X 0 : ℚ) ∧
    ∀ b, (∑ r, a r * value e (P r (some b))) = -c b

/-- The inverse packet equations on the actual integer boundaries. -/
def Tracks (e : Point G) (c : A → ℚ) (X : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ k < h, (X k : ℚ) =
    (B.u (B.word k) * e.val (B.z (B.word k))) * (X (k + 1) : ℚ) + c (B.word k)

omit [DecidableEq G] in
/-- Equation (1), obtained by composing the actual inverse maps. -/
theorem composed {P : R → Row A G} {e : Point G} {a : R → ℚ}
    {c : A → ℚ} {X : ℕ → ℕ} {h : ℕ}
    (hy : Spans P e a c X) (hx : B.Tracks e c X h) (i : ℕ) (hi : i ≤ h) :
    (∑ r, a r * value e (B.past (P r) i)) =
      (B.U i * e.val (B.M i)) * (X i : ℚ) := by
  induction i with
  | zero => simpa only [past, U, M, e.one, one_mul] using hy.1
  | succ i ih =>
    have hit : i < h := hi
    have hc :
        (∑ r, a r * ((B.U i * e.val (B.M i)) * value e (P r (some (B.word i))))) =
          (B.U i * e.val (B.M i)) * (-c (B.word i)) := by
      rw [← hy.2 (B.word i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [past, value_append, value_shift, mul_add, Finset.sum_add_distrib]
    rw [ih (by omega), hc, hx i hit, M, U, e.mul]
    ring

omit [DecidableEq G] in
/-- A linear combination of the normalized finite pasts recovers the
*integer boundary*, cast to the rationals. -/
theorem recover {P : R → Row A G} {e : Point G} {a : R → ℚ}
    {c : A → ℚ} {X : ℕ → ℕ} {h : ℕ}
    (hy : Spans P e a c X) (hx : B.Tracks e c X h) (i : ℕ) (hi : i ≤ h) :
    (∑ r, a r * (((B.U i)⁻¹ * e.val (-B.M i)) * value e (B.past (P r) i))) =
      (X i : ℚ) := by
  have he : e.val (-B.M i) * e.val (B.M i) = 1 := by
    rw [← e.mul, neg_add_cancel, e.one]
  calc
    _ = ((B.U i)⁻¹ * e.val (-B.M i)) * ∑ r, a r * value e (B.past (P r) i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = ((B.U i)⁻¹ * B.U i) * (e.val (-B.M i) * e.val (B.M i)) * (X i : ℚ) := by
      rw [B.composed hy hx i hi]
      ring
    _ = _ := by rw [he, inv_mul_cancel₀ (B.U_ne i), one_mul, one_mul]

/-- Matching W letters suffices. Only the first max(i,j) inverse equations
are needed, even when the matching windows extend beyond the known prefix. -/
theorem boundary_eq {P : R → Row A G} {D : ℝ} {W i j : ℕ}
    (hs : ∀ r, B.Supported (P r) D) (hf : ∀ r, B.Formal (P r))
    (hW : D < W) (hm : B.Matches i j W)
    {e : Point G} {a : R → ℚ} {c : A → ℚ} {X : ℕ → ℕ} {h : ℕ}
    (hy : Spans P e a c X) (hx : B.Tracks e c X h)
    (hi : i ≤ h) (hj : j ≤ h) :
    X i = X j := by
  have he : (X i : ℚ) = (X j : ℚ) := by
    rw [← B.recover hy hx i hi, ← B.recover hy hx j hj]
    exact Finset.sum_congr rfl fun r _ => by rw [B.matching_value hm (hs r) (hf r) hW e]
  exact_mod_cast he

variable [Finite A]

omit [DecidableEq G] in
/-- A fixed pair of dates depends only on the infinite word and W. -/
theorem repeated_window (W : ℕ) : ∃ i j, i < j ∧ B.Matches i j W := by
  let f : ℕ → Fin W → A := fun i k => B.word (i + k.val)
  have hn : ¬Function.Injective f := by
    intro hf
    exact Infinite.not_finite (Finite.of_injective f hf)
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hn
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, fun k hk => congrFun he ⟨k, hk⟩⟩
  · exact ⟨j, i, h, fun k hk => congrFun he.symm ⟨k, hk⟩⟩

/-- The fixed pair works simultaneously for all sufficiently large parameters.
The points, coordinates of the spanning combination, offsets, and boundary
integers may all vary with n. -/
theorem eventual_repeat {P : R → Row A G} {D : ℝ}
    (hs : ∀ r, B.Supported (P r) D) (hf : ∀ r, B.Formal (P r))
    (e : ℕ → Point G) (a : ℕ → R → ℚ) (c : ℕ → A → ℚ)
    (X : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    (hy : ∀ᶠ n in atTop, Spans P (e n) (a n) (c n) (X n))
    (hx : ∀ᶠ n in atTop, B.Tracks (e n) (c n) (X n) (h n))
    (hh : Tendsto h atTop atTop) :
    ∃ i j, i < j ∧ B.Matches i j (⌊D⌋₊ + 1) ∧
      ∀ᶠ n in atTop, j ≤ h n ∧ X n i = X n j := by
  obtain ⟨i, j, hij, hm⟩ := B.repeated_window (⌊D⌋₊ + 1)
  have hW : D < ((⌊D⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one D
  refine ⟨i, j, hij, hm, ?_⟩
  filter_upwards [hy, hx, hh.eventually (eventually_ge_atTop j)] with n hyn hxn hj
  exact ⟨hj, B.boundary_eq hs hf hW hm hyn hxn (le_trans hij.le hj) hj⟩

end System

/-- Equal states at distinct times bound every subsequent iterate, including
the intermediate states inside the packets. -/
theorem bounded_of_repeat (T : ℕ → ℕ) (x : ℕ) {u v : ℕ} (huv : u < v)
    (heq : T^[u] x = T^[v] x) :
    ∃ K : ℕ, ∀ t : ℕ, T^[t] x ≤ K := by
  refine ⟨(Finset.range v).sup (fun t => T^[t] x), ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < v
    · exact Finset.le_sup (f := fun k => T^[k] x) (Finset.mem_range.mpr ht)
    · have hstep : T^[t] x = T^[t - v + u] x := by
        calc
          _ = T^[t - v + v] x := by rw [Nat.sub_add_cancel (by omega : v ≤ t)]
          _ = _ := by rw [Function.iterate_add_apply, Function.iterate_add_apply, heq]
      rw [hstep]
      exact ih _ (by omega)

/-- The shortcut map, defined here so that this file needs only Mathlib. -/
def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Specialization to genuine boundary values at increasing shortcut times.
The bound on the whole forward orbit may depend on n. -/
theorem shortcut_eventual_repeat [Fintype R] [Finite A]
    (B : System A G) {P : R → Row A G} {D : ℝ}
    (hs : ∀ r, B.Supported (P r) D) (hf : ∀ r, B.Formal (P r))
    (e : ℕ → Point G) (a : ℕ → R → ℚ) (c : ℕ → A → ℚ)
    (start h : ℕ → ℕ) (time : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, StrictMono (time n))
    (hy : ∀ᶠ n in atTop, System.Spans P (e n) (a n) (c n)
      (fun i => shortcut^[time n i] (start n)))
    (hx : ∀ᶠ n in atTop, B.Tracks (e n) (c n)
      (fun i => shortcut^[time n i] (start n)) (h n))
    (hh : Tendsto h atTop atTop) :
    ∃ i j, i < j ∧ B.Matches i j (⌊D⌋₊ + 1) ∧
      ∀ᶠ n in atTop, j ≤ h n ∧ time n i < time n j ∧
        shortcut^[time n i] (start n) = shortcut^[time n j] (start n) ∧
        ∃ K : ℕ, ∀ t : ℕ, shortcut^[t] (start n) ≤ K := by
  obtain ⟨i, j, hij, hm, hr⟩ := B.eventual_repeat hs hf e a c
    (fun n i => shortcut^[time n i] (start n)) h hy hx hh
  refine ⟨i, j, hij, hm, ?_⟩
  filter_upwards [ht, hr] with n htn hrn
  exact ⟨hrn.1, htn hij, hrn.2, bounded_of_repeat shortcut (start n) (htn hij) hrn.2⟩

end PacketWindow

end


/-! Derive the packet recurrence directly from the parity words, with true
denoting an odd input and the first letter acting first. -/

noncomputable section
open Filter
namespace PacketWindow
namespace Packet

def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | b :: w, x => (x % 2 ≠ 0 ↔ b = true) ∧ Follows w (shortcut x)

def slope : List Bool → ℚ
  | [] => 1
  | b :: w => (if b then (2 : ℚ) / 3 else 2) * slope w

def offset : List Bool → ℚ
  | [] => 0
  | b :: w => (if b then (2 : ℚ) / 3 else 2) * offset w + (if b then (-1 : ℚ) / 3 else 0)

/-- Multiplying the inverse slopes gives 2^length / 3^oddCount. -/
theorem slope_eq (w : List Bool) :
    slope w = (2 : ℚ) ^ w.length / 3 ^ (w.count true) := by
  induction w with
  | nil => simp [slope]
  | cons b w ih =>
    cases b <;> simp [slope, ih, pow_succ] <;> field_simp

theorem inverse {w : List Bool} {x : ℕ} (h : Follows w x) :
    (x : ℚ) = slope w * (shortcut^[w.length] x : ℚ) + offset w := by
  induction w generalizing x with
  | nil => simp [slope, offset]
  | cons b w ih =>
    rw [Follows] at h
    have tail := ih h.2
    rw [List.length_cons, Function.iterate_succ_apply, slope, offset]
    cases b with
    | false =>
      have he : x % 2 = 0 := by
        by_contra hn
        have := h.1.mp hn
        contradiction
      have hx : (x : ℚ) = 2 * (shortcut x : ℚ) := by
        exact_mod_cast (show x = 2 * shortcut x by rw [shortcut, ite_eq_left he]; omega)
      rw [hx, tail]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    | true =>
      have ho : x % 2 ≠ 0 := h.1.mpr rfl
      have hx : 3 * (x : ℚ) + 1 = 2 * (shortcut x : ℚ) := by
        exact_mod_cast (show 3 * x + 1 = 2 * shortcut x by rw [shortcut, ite_eq_right ho]; omega)
      have hx' : (x : ℚ) = (2 / 3) * (shortcut x : ℚ) + (-1 / 3) := by linarith
      rw [hx', tail]
      simp only [↓reduceIte]
      ring

variable {A G R : Type} [AddCommGroup G] (B : System A G)

/-- Actual shortcut time at the i-th packet boundary. -/
def boundaryTime (p : A → List Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => boundaryTime p i + (p (B.word i)).length

theorem strict_time {p : A → List Bool} (hp : ∀ b, 0 < (p b).length) :
    StrictMono (boundaryTime B p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change boundaryTime B p i < boundaryTime B p i + (p (B.word i)).length
  exact Nat.lt_add_of_pos_right (hp (B.word i))

/-- The recurrence in the main proof follows from the actual shortcut
parities and a factorization of the inverse slopes through the group. -/
theorem tracks {p : A → List Bool} {x h : ℕ} {e : Point G}
    (hs : ∀ b, slope (p b) = B.u b * e.val (B.z b))
    (hw : ∀ i < h, Follows (p (B.word i)) (shortcut^[boundaryTime B p i] x)) :
    B.Tracks e (fun b => offset (p b)) (fun i => shortcut^[boundaryTime B p i] x) h := by
  intro i hi
  have he := inverse (hw i hi)
  rw [hs, ← Function.iterate_add_apply, Nat.add_comm _ (boundaryTime B p i)] at he
  exact he

theorem repeat_of_parity [DecidableEq G] [Fintype R] [Finite A]
    {P : R → Row A G} {D : ℝ}
    (hs : ∀ r, B.Supported (P r) D) (hf : ∀ r, B.Formal (P r))
    (e : ℕ → Point G) (a : ℕ → R → ℚ) (p : ℕ → A → List Bool)
    (x h : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (hl : ∀ᶠ n in atTop, ∀ b, 0 < (p n b).length)
    (hz : ∀ᶠ n in atTop, ∀ b, slope (p n b) = B.u b * (e n).val (B.z b))
    (hw : ∀ᶠ n in atTop, ∀ i < h n,
      Follows (p n (B.word i)) (shortcut^[boundaryTime B (p n) i] (x n)))
    (hy : ∀ᶠ n in atTop, System.Spans P (e n) (a n) (fun b => offset (p n b))
      (fun i => shortcut^[boundaryTime B (p n) i] (x n))) :
    ∃ i j, i < j ∧ B.Matches i j (⌊D⌋₊ + 1) ∧
      ∀ᶠ n in atTop, j ≤ h n ∧ boundaryTime B (p n) i < boundaryTime B (p n) j ∧
        shortcut^[boundaryTime B (p n) i] (x n) = shortcut^[boundaryTime B (p n) j] (x n) ∧
        ∃ K : ℕ, ∀ t : ℕ, shortcut^[t] (x n) ≤ K := by
  refine shortcut_eventual_repeat B hs hf e a (fun n b => offset (p n b)) x h
    (fun n => boundaryTime B (p n)) ?_ hy ?_ hh
  · filter_upwards [hl] with n hn
    exact strict_time B hn
  · filter_upwards [hz, hw] with n hzn hwn
    exact tracks B hzn hwn

end Packet
end PacketWindow
end


/-! An anchor eliminates the need to choose a multiplicative section of the
quotient map. Take a at one fixed sufficiently late parameter, b at any other
sufficiently late parameter, and π the projection onto monomial classes. -/

noncomputable section
namespace PacketWindow

variable {V G : Type} [AddCommGroup V] [AddCommGroup G]

/-- If raw evaluations agree on the kernel then their ratio is a point of
the quotient. No choice of representatives has to preserve addition. -/
theorem anchor_point (π : V →+ G) (onto : Function.Surjective π)
    (a b : Point V) (h : ∀ v, π v = 0 → b.val v = a.val v) :
    ∃ e : Point G, ∀ v, b.val v = a.val v * e.val (π v) := by
  have nz (v : V) : a.val v ≠ 0 := by
    have hu : a.val v * a.val (-v) = 1 := by rw [← a.mul, add_neg_cancel, a.one]
    intro h0
    rw [h0, zero_mul] at hu
    exact zero_ne_one hu
  let q : V → ℚ := fun v => b.val v / a.val v
  have qm (v w : V) : q (v + w) = q v * q w := by
    unfold q
    rw [b.mul, a.mul, div_mul_div_comm]
  have qk (v : V) (hv : π v = 0) : q v = 1 := by
    unfold q
    rw [h v hv, div_self (nz v)]
  have qc (v w : V) (hv : π v = π w) : q v = q w := by
    have hd : π (v - w) = 0 := by rw [map_sub, hv, sub_self]
    calc
      q v = q (v - w + w) := by rw [sub_add_cancel]
      _ = q w := by rw [qm, qk _ hd, one_mul]
  let r : G → V := fun g => Classical.choose (onto g)
  have hr (g : G) : π (r g) = g := Classical.choose_spec (onto g)
  have hm (x y : G) : q (r (x + y)) = q (r x) * q (r y) := by
    rw [← qm]
    exact qc _ _ (by rw [hr, map_add, hr, hr])
  refine ⟨⟨fun g => q (r g), qk _ (hr 0), hm⟩, ?_⟩
  intro v
  change b.val v = a.val v * q (r (π v))
  rw [qc _ v (hr (π v)), mul_comm]
  exact (div_mul_cancel₀ _ (nz v)).symm

/-- Reweight the coefficients once, independently of the later parameter. -/
def reweight (π : V →+ G) (a : Point V) (p : Poly V) : Poly G :=
  p.map fun x => (π x.1, x.2 * a.val x.1)

theorem value_reweight (π : V →+ G) (a b : Point V) (e : Point G)
    (he : ∀ v, b.val v = a.val v * e.val (π v)) (p : Poly V) :
    value e (reweight π a p) = value b p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rcases x with ⟨v, c⟩
    change c * a.val v * e.val (π v) + value e (reweight π a p) = _
    rw [ih, value, he, mul_assoc]

end PacketWindow
end

/-! # §3 elimination: from a relation step to formal rows, and the repeat

Continuation of `PacketWindow` (alfredrossi, §4). Everything below is about
anton's n-617cf7f99b, §3. -/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

/-! ### Heights of rationals -/

/-- Height of a rational: `max |num| den`, as a real number (always `≥ 1`). -/
def ht (q : ℚ) : ℝ := max |(q.num : ℝ)| (q.den : ℝ)

theorem one_le_ht (q : ℚ) : 1 ≤ ht q :=
  le_max_of_le_right (by exact_mod_cast q.den_pos)

theorem num_abs_eq (q : ℚ) : |(q.num : ℝ)| = |(q : ℝ)| * q.den := by
  have h := Rat.mul_den_eq_num q
  have h' : ((q * q.den : ℚ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h
  rw [← h']
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den)]

theorem den_le_ht (q : ℚ) : (q.den : ℝ) ≤ ht q := le_max_right _ _
theorem num_le_ht (q : ℚ) : |(q.num : ℝ)| ≤ ht q := le_max_left _ _

theorem ht_mul (p q : ℚ) : ht (p * q) ≤ ht p * ht q := by
  have hd : ((p * q).den : ℝ) ≤ (p.den : ℝ) * q.den := by
    exact_mod_cast Nat.le_of_dvd (by positivity) (Rat.mul_den_dvd p q)
  have h1 := one_le_ht p
  have h2 := one_le_ht q
  apply max_le
  · rw [num_abs_eq]
    calc |((p * q : ℚ) : ℝ)| * ((p * q).den : ℝ)
        ≤ (|(p : ℝ)| * |(q : ℝ)|) * ((p.den : ℝ) * q.den) := by
          push_cast; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      _ = |(p.num : ℝ)| * |(q.num : ℝ)| := by rw [num_abs_eq, num_abs_eq]; ring
      _ ≤ ht p * ht q := mul_le_mul (num_le_ht p) (num_le_ht q) (abs_nonneg _) (by linarith)
  · calc ((p * q).den : ℝ) ≤ (p.den : ℝ) * q.den := hd
      _ ≤ ht p * ht q := mul_le_mul (den_le_ht p) (den_le_ht q) (by positivity) (by linarith)

theorem ht_add (p q : ℚ) : ht (p + q) ≤ 2 * (ht p * ht q) := by
  have hd : ((p + q).den : ℝ) ≤ (p.den : ℝ) * q.den := by
    exact_mod_cast Nat.le_of_dvd (by positivity) (Rat.add_den_dvd p q)
  have h1 := one_le_ht p
  have h2 := one_le_ht q
  have hp := num_le_ht p
  have hq := num_le_ht q
  have dp := den_le_ht p
  have dq := den_le_ht q
  apply max_le
  · rw [num_abs_eq]
    calc |((p + q : ℚ) : ℝ)| * ((p + q).den : ℝ)
        ≤ (|(p : ℝ)| + |(q : ℝ)|) * ((p.den : ℝ) * q.den) := by
          push_cast
          exact mul_le_mul (abs_add_le _ _) hd (by positivity) (by positivity)
      _ = |(p.num : ℝ)| * q.den + |(q.num : ℝ)| * p.den := by
          rw [num_abs_eq, num_abs_eq]; ring
      _ ≤ ht p * ht q + ht q * ht p := by
          apply add_le_add
          · exact mul_le_mul hp dq (by positivity) (by linarith)
          · exact mul_le_mul hq dp (by positivity) (by linarith)
      _ = 2 * (ht p * ht q) := by ring
  · calc ((p + q).den : ℝ) ≤ (p.den : ℝ) * q.den := hd
      _ ≤ ht p * ht q := mul_le_mul dp dq (by positivity) (by linarith)
      _ ≤ 2 * (ht p * ht q) := by nlinarith

theorem ht_inv (q : ℚ) : ht q⁻¹ ≤ ht q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hd : ((q⁻¹).den : ℝ) = |(q.num : ℝ)| := by
    rw [Rat.den_inv_of_ne_zero hq]; simp [Nat.cast_natAbs, Int.cast_abs]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  apply max_le
  · rw [num_abs_eq, hd, num_abs_eq]
    push_cast
    rw [abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hq'), one_mul]
    exact den_le_ht q
  · rw [hd]; exact num_le_ht q

theorem ht_neg (q : ℚ) : ht (-q) = ht q := by
  simp [ht]

/-- A sequence of rationals of logarithmic height `O(L)` along a filter. -/
def LogBounded (L : ℕ → ℝ) (F : Filter ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n in F, ht (f n) ≤ Real.exp (K * L n)

namespace LogBounded

variable {L : ℕ → ℝ} {F F' : Filter ℕ}

theorem mono {f : ℕ → ℚ} (h : LogBounded L F f) (hF : F' ≤ F) : LogBounded L F' f := by
  obtain ⟨K, hK⟩ := h; exact ⟨K, hF hK⟩

theorem mul {f g : ℕ → ℚ} (hf : LogBounded L F f) (hg : LogBounded L F g) :
    LogBounded L F (fun n => f n * g n) := by
  obtain ⟨K1, h1⟩ := hf
  obtain ⟨K2, h2⟩ := hg
  refine ⟨K1 + K2, ?_⟩
  filter_upwards [h1, h2] with n a b
  calc ht (f n * g n) ≤ ht (f n) * ht (g n) := ht_mul _ _
    _ ≤ Real.exp (K1 * L n) * Real.exp (K2 * L n) :=
        mul_le_mul a b (by linarith [one_le_ht (g n)]) (Real.exp_pos _).le
    _ = Real.exp ((K1 + K2) * L n) := by rw [← Real.exp_add]; ring_nf

theorem add {f g : ℕ → ℚ} (hL : ∀ᶠ n in F, 1 ≤ L n)
    (hf : LogBounded L F f) (hg : LogBounded L F g) :
    LogBounded L F (fun n => f n + g n) := by
  obtain ⟨K1, h1⟩ := hf
  obtain ⟨K2, h2⟩ := hg
  refine ⟨K1 + K2 + 1, ?_⟩
  filter_upwards [h1, h2, hL] with n a b hl
  have h2e : (2 : ℝ) ≤ Real.exp (L n) := by
    have := Real.add_one_le_exp (L n); linarith
  calc ht (f n + g n) ≤ 2 * (ht (f n) * ht (g n)) := ht_add _ _
    _ ≤ Real.exp (L n) * (Real.exp (K1 * L n) * Real.exp (K2 * L n)) := by
        apply mul_le_mul h2e _ (by nlinarith [one_le_ht (f n), one_le_ht (g n)]) (by positivity)
        exact mul_le_mul a b (by linarith [one_le_ht (g n)]) (Real.exp_pos _).le
    _ = Real.exp ((K1 + K2 + 1) * L n) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem inv {f : ℕ → ℚ} (hf : LogBounded L F f) : LogBounded L F (fun n => (f n)⁻¹) := by
  obtain ⟨K, h⟩ := hf
  exact ⟨K, by filter_upwards [h] with n a; exact (ht_inv _).trans a⟩

theorem const (hL : ∀ᶠ n in F, 1 ≤ L n) (c : ℚ) : LogBounded L F (fun _ => c) := by
  refine ⟨ht c, ?_⟩
  filter_upwards [hL] with n hl
  have h1 := one_le_ht c
  calc ht c ≤ ht c * L n := by nlinarith
    _ ≤ ht c * L n + 1 := by linarith
    _ ≤ Real.exp (ht c * L n) := Real.add_one_le_exp _

theorem neg {f : ℕ → ℚ} (hf : LogBounded L F f) : LogBounded L F (fun n => -f n) := by
  obtain ⟨K, h⟩ := hf
  exact ⟨K, by filter_upwards [h] with n a; rwa [ht_neg]⟩

end LogBounded

/-! ### Polynomial arithmetic on `Poly G` -/

variable {A G : Type} [AddCommGroup G]

/-- Product of finite Laurent polynomials. -/
def pmul (p q : Poly G) : Poly G := p.flatMap fun x => shift x.1 x.2 q

/-- Difference of finite Laurent polynomials. -/
def psub (p q : Poly G) : Poly G := p ++ shift 0 (-1) q

theorem value_pmul (e : Point G) (p q : Poly G) :
    value e (pmul p q) = value e p * value e q := by
  induction p with
  | nil => simp [pmul, value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    simp only [pmul, List.flatMap_cons] at ih ⊢
    rw [value_append, value_shift, ih, value]
    ring

theorem value_psub (e : Point G) (p q : Poly G) :
    value e (psub p q) = value e p - value e q := by
  rw [psub, value_append, value_shift, e.one]; ring

/-- All classes occurring in `p` lie in the additive submonoid `S`. -/
def InSub (S : AddSubmonoid G) (p : Poly G) : Prop := ∀ x ∈ p, x.1 ∈ S

theorem InSub.shift {S : AddSubmonoid G} {p : Poly G} (hp : InSub S p) {d : G} (hd : d ∈ S)
    (v : ℚ) : InSub S (shift d v p) := by
  intro x hx
  simp only [PacketWindow.shift, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact S.add_mem hd (hp y hy)

theorem InSub.pmul {S : AddSubmonoid G} {p q : Poly G} (hp : InSub S p) (hq : InSub S q) :
    InSub S (pmul p q) := by
  intro x hx
  simp only [PacketWindow.pmul, List.mem_flatMap] at hx
  obtain ⟨y, hy, hx⟩ := hx
  exact (hq.shift (hp y hy) y.2) x hx

theorem InSub.psub {S : AddSubmonoid G} {p q : Poly G} (hp : InSub S p) (hq : InSub S q) :
    InSub S (psub p q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact (hq.shift S.zero_mem (-1)) x h

/-- The nonnegative semigroup generated by the packet classes. -/
def System.Semi (B : System A G) : AddSubmonoid G := AddSubmonoid.closure (Set.range B.z)

theorem System.w_nonneg (B : System A G) {g : G} (hg : g ∈ B.Semi) : 0 ≤ B.w g := by
  induction hg using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    linarith [B.growth b]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; linarith

theorem LogBounded.value {L : ℕ → ℝ} {F : Filter ℕ} (hL : ∀ᶠ n in F, 1 ≤ L n)
    (e : ℕ → Point G) (he : ∀ g, LogBounded L F (fun n => (e n).val g)) (p : Poly G) :
    LogBounded L F (fun n => PacketWindow.value (e n) p) := by
  induction p with
  | nil => simpa [PacketWindow.value] using LogBounded.const hL 0
  | cons x p ih =>
    simp only [PacketWindow.value]
    exact LogBounded.add hL (LogBounded.mul (LogBounded.const hL x.2) (he x.1)) ih

variable [DecidableEq G]

theorem exists_mem_of_coeff_ne {g : G} {p : Poly G} (h : coeff g p ≠ 0) :
    ∃ x ∈ p, x.1 = g := by
  induction p with
  | nil => simp [coeff] at h
  | cons x p ih =>
    rcases x with ⟨k, c⟩
    by_cases hk : k = g
    · exact ⟨(k, c), by simp, hk⟩
    · simp only [coeff, hk, if_false, zero_add] at h
      obtain ⟨y, hy, rfl⟩ := ih h
      exact ⟨y, by simp [hy], rfl⟩

/-- Finitely many nonnegative rows are supported in some `[0, D]`. -/
theorem exists_supported (B : System A G) [Fintype A] {R : Type} [Fintype R]
    (P : R → Row A G) (hP : ∀ r o, InSub B.Semi (P r o)) :
    ∃ D : ℝ, ∀ r, B.Supported (P r) D := by
  let S : R → Option A → ℝ := fun r o => ((P r o).map fun x => |B.w x.1|).sum
  have hnn : ∀ r o, 0 ≤ S r o := fun r o =>
    List.sum_nonneg (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _)
  have hmem : ∀ r o x, x ∈ P r o → B.w x.1 ≤ S r o := by
    intro r o x hx
    exact (le_abs_self _).trans (List.single_le_sum (fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _) _
      (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hle : ∀ r o, S r o ≤ ∑ r', ∑ o', S r' o' := by
    intro r o
    have h2 : S r o ≤ ∑ o', S r o' :=
      Finset.single_le_sum (f := fun o' => S r o') (fun o' _ => hnn r o') (Finset.mem_univ o)
    have h3 : ∑ o', S r o' ≤ ∑ r', ∑ o', S r' o' :=
      Finset.single_le_sum (f := fun r' => ∑ o', S r' o')
        (fun r' _ => Finset.sum_nonneg fun o' _ => hnn r' o') (Finset.mem_univ r)
    linarith
  refine ⟨∑ r', ∑ o', S r' o', fun r o g hg => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_mem_of_coeff_ne hg
  exact ⟨B.w_nonneg (hP r o x hx), (hmem r o x hx).trans (hle r o)⟩

/-! ### The elimination of one row (end of §3) -/

/-- The new rows `Q_j P_i − Q_i P_j`, `i ≠ j`. -/
def elimRow {R : Type} [DecidableEq R] (P : R → Row A G) (Q : R → Poly G) (j : R)
    (i : {r // r ≠ j}) : Row A G :=
  fun o => psub (pmul (Q j) (P i o)) (pmul (Q i) (P j o))

theorem elim_sum {R : Type} [Fintype R] [DecidableEq R] (P : R → Row A G) (Q : R → Poly G)
    (j : R) (e : Point G) (a : R → ℚ) (hrel : ∑ r, a r * value e (Q r) = 0)
    (hj : value e (Q j) ≠ 0) (o : Option A) :
    ∑ i : {r // r ≠ j}, (a i / value e (Q j)) * value e (elimRow P Q j i o) =
      ∑ r, a r * value e (P r o) := by
  have hrel' : ∑ i : {r // r ≠ j}, a i * value e (Q i) = -(a j * value e (Q j)) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hrel; linarith
  have : ∀ i : {r // r ≠ j}, (a i / value e (Q j)) * value e (elimRow P Q j i o) =
      a i * value e (P i o) - (value e (P j o) / value e (Q j)) * (a i * value e (Q i)) := by
    intro i
    simp only [elimRow, value_psub, value_pmul]
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum, hrel',
    Fintype.sum_eq_add_sum_subtype_ne (fun r => a r * value e (P r o)) j]
  field_simp
  ring

namespace System

variable (B : System A G) [Fintype A]

/-- The output of the Subspace step in §3 (equation (4)): for every spanning
configuration with a non-formal row there are, on a finer filter, fixed
nonnegative polynomials `Q` with `∑ a_i Q_i(z_n) = 0` and `Q_j(z_n) ≠ 0`. -/
def RelationStep (e : ℕ → Point G) (L : ℕ → ℝ) (c : ℕ → A → ℚ) (X : ℕ → ℕ → ℕ)
    (F₀ : Filter ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (P : R → Row A G) (a : ℕ → R → ℚ)
    (F : Filter ℕ), F.NeBot → F ≤ F₀ → (∀ r o, InSub B.Semi (P r o)) →
    (∀ r, LogBounded L F (fun n => a n r)) →
    (∀ᶠ n in F, Spans P (e n) (a n) (c n) (X n)) → (∃ r, ¬ B.Formal (P r)) →
    ∃ F' : Filter ℕ, F'.NeBot ∧ F' ≤ F ∧ ∃ (Q : R → Poly G) (j : R),
      (∀ r, InSub B.Semi (Q r)) ∧
      (∀ᶠ n in F', ∑ r, a n r * value (e n) (Q r) = 0) ∧
      (∀ᶠ n in F', value (e n) (Q j) ≠ 0)

/-- **Termination of the elimination** (§3, last paragraph). Starting from any
spanning configuration, the relation step can be iterated until every row is
formally annihilated, `P f = 0`. (An empty family is formal vacuously.) -/
theorem eliminate {e : ℕ → Point G} {L : ℕ → ℝ} {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ}
    {F₀ : Filter ℕ} (hstep : B.RelationStep e L c X F₀)
    (hL : ∀ᶠ n in F₀, 1 ≤ L n) (he : ∀ g, LogBounded L F₀ (fun n => (e n).val g))
    :
    ∀ (k : ℕ) (R : Type) [Fintype R] [DecidableEq R], Fintype.card R = k →
    ∀ (P : R → Row A G) (a : ℕ → R → ℚ) (F : Filter ℕ), F.NeBot → F ≤ F₀ →
    (∀ r o, InSub B.Semi (P r o)) → (∀ r, LogBounded L F (fun n => a n r)) →
    (∀ᶠ n in F, Spans P (e n) (a n) (c n) (X n)) →
    ∃ (R' : Type) (_ : Fintype R') (P' : R' → Row A G) (a' : ℕ → R' → ℚ) (F' : Filter ℕ),
      F'.NeBot ∧ F' ≤ F ∧ (∀ r o, InSub B.Semi (P' r o)) ∧ (∀ r, B.Formal (P' r)) ∧
      ∀ᶠ n in F', Spans P' (e n) (a' n) (c n) (X n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R _ _ hk P a F hF hFF hP ha hy
  by_cases hall : ∀ r, B.Formal (P r)
  · exact ⟨R, inferInstance, P, a, F, hF, le_rfl, hP, hall, hy⟩
  push Not at hall
  obtain ⟨F', hF', hF'F, Q, j, hQ, hrel, hj⟩ := hstep R P a F hF hFF hP ha hy hall
  -- the new configuration on `{r // r ≠ j}`
  have hcard : Fintype.card {r // r ≠ j} < k := by
    rw [← hk]; exact Fintype.card_subtype_lt (p := fun r => r ≠ j) (x := j) (by simp)
  have hL' : ∀ᶠ n in F', 1 ≤ L n := hF'F (hFF hL)
  have hQb : LogBounded L F' (fun n => value (e n) (Q j)) :=
    (LogBounded.value hL e (fun g => he g) (Q j)).mono (hF'F.trans hFF)
  have ha' : ∀ i : {r // r ≠ j}, LogBounded L F' (fun n => a n i / value (e n) (Q j)) := by
    intro i
    simpa [div_eq_mul_inv] using ((ha i).mono hF'F).mul hQb.inv
  have hy' : ∀ᶠ n in F', Spans (elimRow P Q j) (e n)
      (fun i => a n i / value (e n) (Q j)) (c n) (X n) := by
    filter_upwards [hF'F hy, hrel, hj] with n hyn hreln hjn
    refine ⟨?_, fun b => ?_⟩
    · rw [elim_sum P Q j (e n) (a n) hreln hjn]; exact hyn.1
    · rw [elim_sum P Q j (e n) (a n) hreln hjn]; exact hyn.2 b
  have hP' : ∀ (i : {r // r ≠ j}) o, InSub B.Semi (elimRow P Q j i o) :=
    fun i o => ((hQ j).pmul (hP i o)).psub ((hQ i).pmul (hP j o))
  obtain ⟨R'', inst, P'', a'', F'', hF'', hF''F', hP'', hfor, hy''⟩ :=
    ih _ hcard {r // r ≠ j} rfl (elimRow P Q j) _ F' hF' (hF'F.trans hFF) hP' ha' hy'
  exact ⟨R'', inst, P'', a'', F'', hF'', hF''F'.trans hF'F, hP'', hfor, hy''⟩

/-- `eventual_repeat` of the §4 file, along an arbitrary filter. -/
theorem eventual_repeat_filter {R' : Type} [Fintype R'] {P : R' → Row A G} {D : ℝ}
    (hs : ∀ r, B.Supported (P r) D) (hf : ∀ r, B.Formal (P r)) (F : Filter ℕ)
    (e : ℕ → Point G) (a : ℕ → R' → ℚ) (c : ℕ → A → ℚ)
    (X : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    (hy : ∀ᶠ n in F, Spans P (e n) (a n) (c n) (X n))
    (hx : ∀ᶠ n in F, B.Tracks (e n) (c n) (X n) (h n))
    (hh : Tendsto h F atTop) :
    ∃ i j, i < j ∧ B.Matches i j (⌊D⌋₊ + 1) ∧
      ∀ᶠ n in F, j ≤ h n ∧ X n i = X n j := by
  obtain ⟨i, j, hij, hm⟩ := B.repeated_window (⌊D⌋₊ + 1)
  have hW : D < ((⌊D⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one D
  refine ⟨i, j, hij, hm, ?_⟩
  filter_upwards [hy, hx, hh.eventually (eventually_ge_atTop j)] with n hyn hxn hj
  exact ⟨hj, B.boundary_eq hs hf hW hm hyn hxn (le_trans hij.le hj) hj⟩

/-- The coordinate rows: row `r` is the unit vector at coordinate `r`. -/
def unitRow [DecidableEq A] (r : Option A) : Row A G := fun o => if r = o then [(0, 1)] else []

/-- **The packet theorem conditional on the relation step.** Along any
nontrivial filter, if the boundary integers track the packets, the inputs have log height `O(L)`, and the relation step of §3 holds, then
two boundary integers coincide frequently. -/
theorem repeat_of_relationStep [DecidableEq A] {e : ℕ → Point G} {L : ℕ → ℝ}
    {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ} {h : ℕ → ℕ} {F₀ : Filter ℕ} [F₀.NeBot]
    (hstep : B.RelationStep e L c X F₀)
    (hL : ∀ᶠ n in F₀, 1 ≤ L n) (he : ∀ g, LogBounded L F₀ (fun n => (e n).val g))
    (hX0 : LogBounded L F₀ (fun n => (X n 0 : ℚ)))
    (hc : ∀ b, LogBounded L F₀ (fun n => c n b))
    (hx : ∀ᶠ n in F₀, B.Tracks (e n) (c n) (X n) (h n))
    (hh : Tendsto h F₀ atTop) :
    ∃ i j, i < j ∧ ∃ᶠ n in F₀, j ≤ h n ∧ X n i = X n j := by
  let a : ℕ → Option A → ℚ := fun n o => match o with
    | none => (X n 0 : ℚ)
    | some b => -c n b
  have hval : ∀ (e' : Point G) (r o : Option A),
      value e' (unitRow r o) = if r = o then 1 else 0 := by
    intro e' r o
    by_cases hro : r = o <;> simp [unitRow, hro, value, e'.one]
  have hy : ∀ᶠ n in F₀, Spans (unitRow (A := A) (G := G)) (e n) (a n) (c n) (X n) := by
    refine Eventually.of_forall fun n => ⟨?_, fun b => ?_⟩
    · simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, a]
    · simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, a]
  have hP : ∀ r o, InSub B.Semi (unitRow (A := A) (G := G) r o) := by
    intro r o x hx
    by_cases hro : r = o
    · simp only [unitRow, hro, if_true, List.mem_singleton] at hx; subst hx; exact B.Semi.zero_mem
    · simp [unitRow, hro] at hx
  have ha : ∀ r, LogBounded L F₀ (fun n => a n r) := by
    intro r
    cases r with
    | none => exact hX0
    | some b => exact (hc b).neg
  obtain ⟨R', inst, P', a', F', hF', hF'F, hP', hfor, hy'⟩ :=
    B.eliminate hstep hL he _ (Option A) rfl unitRow a F₀ inferInstance le_rfl hP ha hy
  obtain ⟨D, hD⟩ := exists_supported B P' hP'
  obtain ⟨i, j, hij, -, hev⟩ :=
    B.eventual_repeat_filter hD hfor F' e a' c X h hy' (hF'F hx) (hh.mono_left hF'F)
  haveI := hF'
  exact ⟨i, j, hij, (hev.frequently).filter_mono hF'F⟩

end System
end PacketWindow
end

/-! # §3: formal coefficients and the `(M − o(1))L` valuation lemma -/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

/-! ### 2-adic smallness -/

/-- `Small q k` : `|q|₂ ≤ 2^{-k}`, i.e. `v₂(q) ≥ k` (and `q = 0` allowed). -/
def Small (q : ℚ) (k : ℝ) : Prop := ((padicNorm 2 q : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-k)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem small_zero (k : ℝ) : Small 0 k := by
  simp only [Small, padicNorm.zero, Rat.cast_zero]; positivity

theorem Small.mono {q : ℚ} {k k' : ℝ} (h : Small q k) (hk : k' ≤ k) : Small q k' :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem Small.add {p q : ℚ} {k : ℝ} (hp : Small p k) (hq : Small q k) : Small (p + q) k := by
  unfold Small at *
  have h := padicNorm.nonarchimedean (p := 2) (q := p) (r := q)
  have h' : ((padicNorm 2 (p + q) : ℚ) : ℝ) ≤ max ((padicNorm 2 p : ℚ) : ℝ) ((padicNorm 2 q : ℚ) : ℝ) := by
    exact_mod_cast h
  exact h'.trans (max_le hp hq)

theorem Small.neg {q : ℚ} {k : ℝ} (h : Small q k) : Small (-q) k := by
  unfold Small at *; rwa [padicNorm.neg]

theorem Small.sub {p q : ℚ} {k : ℝ} (hp : Small p k) (hq : Small q k) : Small (p - q) k := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem Small.mul {p q : ℚ} {k k' : ℝ} (hp : Small p k) (hq : Small q k') :
    Small (p * q) (k + k') := by
  unfold Small at *
  rw [padicNorm.mul, Rat.cast_mul, neg_add, Real.rpow_add (by norm_num)]
  exact mul_le_mul hp hq (by exact_mod_cast padicNorm.nonneg q) (by positivity)

theorem small_int (z : ℤ) : Small (z : ℚ) 0 := by
  unfold Small
  rw [neg_zero, Real.rpow_zero]
  exact_mod_cast padicNorm.of_int z

theorem small_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) {k : ℝ}
    (h : ∀ i ∈ s, Small (f i) k) : Small (∑ i ∈ s, f i) k :=
  Finset.sum_induction f (fun q => Small q k) (fun _ _ => Small.add) (small_zero k) h

/-- A fixed rational is `Small` at `-δL` once `L` is large. -/
theorem eventually_small_const {L : ℕ → ℝ} {F : Filter ℕ} (hL : Tendsto L F atTop)
    (c : ℚ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in F, Small c (-(δ * L n)) := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hL.eventually (eventually_ge_atTop
    (((padicNorm 2 c : ℚ) : ℝ) / (δ * Real.log 2)))] with n hn
  unfold Small
  rw [neg_neg]
  have hy : ((padicNorm 2 c : ℚ) : ℝ) ≤ δ * L n * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)] at hn; linarith
  calc ((padicNorm 2 c : ℚ) : ℝ) ≤ δ * L n * Real.log 2 := hy
    _ ≤ δ * L n * Real.log 2 + 1 := by linarith
    _ ≤ Real.exp (δ * L n * Real.log 2) := Real.add_one_le_exp _
    _ = (2 : ℝ) ^ (δ * L n) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf

/-- Eventual smallness of a finite sum from eventual smallness of its terms. -/
theorem eventually_small_list {ι : Type} {F : Filter ℕ} (l : List ι) (f : ℕ → ι → ℚ)
    (k : ℕ → ℝ) (h : ∀ x ∈ l, ∀ᶠ n in F, Small (f n x) (k n)) :
    ∀ᶠ n in F, Small ((l.map (f n)).sum) (k n) := by
  induction l with
  | nil => exact Eventually.of_forall fun n => by simpa using small_zero (k n)
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    filter_upwards [h1, h2] with n a b
    simpa using a.add b

theorem value_eq_sum {G' : Type} [AddCommGroup G'] (e : Point G') (p : Poly G') :
    value e p = (p.map fun x => x.2 * e.val x.1).sum := by
  induction p with
  | nil => simp [value]
  | cons x p ih => rcases x with ⟨h, c⟩; simp [value, ih]

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

/-! ### Formal coefficients of `P f` -/

namespace System

variable (B : System A G)

theorem M_semi (i : ℕ) : B.M i ∈ B.Semi := by
  induction i with
  | zero => exact B.Semi.zero_mem
  | succ i ih =>
    exact B.Semi.add_mem ih (AddSubmonoid.subset_closure (Set.mem_range_self _))

theorem w_M_ge (i : ℕ) : (i : ℝ) ≤ B.w (B.M i) := by
  have h := B.M_grow 0 i
  simp only [M, map_zero, zero_add] at h
  exact h

theorem past_inSub {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) (t : ℕ) :
    InSub B.Semi (B.past P t) := by
  induction t with
  | zero => exact hP none
  | succ t ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · exact ((hP _).shift (B.M_semi t) _) x h

/-- The coefficient of `P f` at the class `g`. -/
def fcoeff (P : Row A G) (g : G) : ℚ := coeff g (B.past P (⌊B.w g⌋₊ + 1))

theorem coeff_past_succ {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) (g : G) (t : ℕ)
    (ht : B.w g < t) : coeff g (B.past P (t + 1)) = coeff g (B.past P t) := by
  rw [past, coeff_append, coeff_shift]
  have hz : coeff (g - B.M t) (P (some (B.word t))) = 0 := by
    by_contra hne
    obtain ⟨x, hx, hx1⟩ := exists_mem_of_coeff_ne hne
    have h0 := B.w_nonneg (hP _ x hx)
    rw [hx1, map_sub] at h0
    linarith [B.w_M_ge t]
  rw [hz, mul_zero, add_zero]

theorem coeff_past_stable {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) (g : G) {t : ℕ}
    (ht : ⌊B.w g⌋₊ + 1 ≤ t) : coeff g (B.past P t) = B.fcoeff P g := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [B.coeff_past_succ hP g t, ih]
    have := Nat.lt_floor_add_one (B.w g)
    have h2 : ((⌊B.w g⌋₊ + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
    push_cast at h2
    linarith

theorem formal_iff {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) :
    B.Formal P ↔ ∀ g, B.fcoeff P g = 0 := by
  constructor
  · intro hf g
    obtain ⟨t, ht, hz⟩ :=
      ((eventually_ge_atTop (⌊B.w g⌋₊ + 1)).and (hf g)).exists
    rw [← B.coeff_past_stable hP g ht]; exact hz
  · intro h g
    filter_upwards [eventually_ge_atTop (⌊B.w g⌋₊ + 1)] with t ht
    rw [B.coeff_past_stable hP g ht, h g]

theorem fcoeff_semi {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) {g : G}
    (h : B.fcoeff P g ≠ 0) : g ∈ B.Semi := by
  obtain ⟨x, hx, rfl⟩ := exists_mem_of_coeff_ne h
  exact B.past_inSub hP _ x hx

/-! ### Finiteness of bounded-weight classes, and doubling -/

variable [Fintype A]

theorem semi_repr {g : G} (hg : g ∈ B.Semi) : ∃ α : A → ℕ, g = ∑ a, α a • B.z a :=
  AddSubmonoid.mem_closure_range_iff_of_fintype.mp hg

theorem w_repr (α : A → ℕ) : B.w (∑ a, α a • B.z a) = ∑ a, (α a : ℝ) * B.w (B.z a) := by
  rw [map_sum]; simp [map_nsmul, nsmul_eq_mul]

theorem sum_le_w_repr (α : A → ℕ) : (∑ a, (α a : ℝ)) ≤ B.w (∑ a, α a • B.z a) := by
  rw [w_repr]
  apply Finset.sum_le_sum
  intro a _
  have := B.growth a
  have h0 : (0 : ℝ) ≤ α a := Nat.cast_nonneg _
  nlinarith

/-- The finite set of classes in the semigroup of weight at most `M`. -/
theorem finite_low (M : ℝ) : {g : G | g ∈ B.Semi ∧ B.w g ≤ M}.Finite := by
  let N := ⌊M⌋₊
  let f : (A → Fin (N + 1)) → G := fun β => ∑ a, (β a : ℕ) • B.z a
  apply (Set.finite_range f).subset
  rintro g ⟨hg, hw⟩
  obtain ⟨α, rfl⟩ := B.semi_repr hg
  have hα : ∀ a, α a ≤ N := by
    intro a
    have h1 : (α a : ℝ) ≤ ∑ a, (α a : ℝ) :=
      Finset.single_le_sum (f := fun a => (α a : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ a)
    exact Nat.le_floor (by linarith [B.sum_le_w_repr α])
  exact ⟨fun a => ⟨α a, Nat.lt_succ_of_le (hα a)⟩, rfl⟩

/-- `Low M` : the classes of the semigroup of weight at most `M`. -/
def Low (M : ℝ) : Finset G := (B.finite_low M).toFinset

theorem mem_Low {M : ℝ} {g : G} : g ∈ B.Low M ↔ g ∈ B.Semi ∧ B.w g ≤ M := by
  simp [Low]

theorem zero_mem_Low {M : ℝ} (hM : 0 ≤ M) : (0 : G) ∈ B.Low M :=
  B.mem_Low.mpr ⟨B.Semi.zero_mem, by simpa using hM⟩

/-- **Doubling**: `N(M) ≤ 2^s N(M/2)` (§2 of the note). -/
theorem card_Low_le (M : ℝ) :
    (B.Low M).card ≤ 2 ^ Fintype.card A * (B.Low (M / 2)).card := by
  classical
  -- choose a representation for each class
  have hrep : ∀ g ∈ B.Low M, ∃ α : A → ℕ, g = ∑ a, α a • B.z a :=
    fun g hg => B.semi_repr (B.mem_Low.mp hg).1
  choose! α hα using hrep
  let φ : G → G × (A → Bool) := fun g =>
    (∑ a, (α g a / 2) • B.z a, fun a => decide (α g a % 2 = 1))
  have hmaps : ∀ g ∈ B.Low M, φ g ∈ (B.Low (M / 2)) ×ˢ (Finset.univ : Finset (A → Bool)) := by
    intro g hg
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    refine B.mem_Low.mpr ⟨AddSubmonoid.sum_mem _ fun a _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self a)) _, ?_⟩
    have hw := (B.mem_Low.mp hg).2
    rw [hα g hg, w_repr] at hw
    rw [w_repr]
    have : ∑ a, ((α g a / 2 : ℕ) : ℝ) * B.w (B.z a) ≤ (∑ a, (α g a : ℝ) * B.w (B.z a)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      have h1 : ((α g a / 2 : ℕ) : ℝ) * 2 ≤ (α g a : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (α g a) 2
      have h2 : 0 ≤ B.w (B.z a) := by linarith [B.growth a]
      nlinarith
    linarith
  have hinj : Set.InjOn φ (B.Low M) := by
    intro g hg g' hg' he
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have key : ∀ x ∈ B.Low M, x = 2 • (∑ a, (α x a / 2) • B.z a) +
        ∑ a, (α x a % 2) • B.z a := by
      intro x hx
      rw [hα x hx, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, ← add_smul]
      congr 1
      have := Nat.div_add_mod (α x a) 2
      rw [← hα x hx] at *
      omega
    have hmod : ∀ a, α g a % 2 = α g' a % 2 := by
      intro a
      have := congrFun h2 a
      simp only [decide_eq_decide] at this
      omega
    rw [key g hg, key g' hg', h1]
    simp [hmod]
  calc (B.Low M).card ≤ ((B.Low (M / 2)) ×ˢ (Finset.univ : Finset (A → Bool))).card :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = 2 ^ Fintype.card A * (B.Low (M / 2)).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, mul_comm]

/-! ### The `(M − o(1))L` valuation lemma -/

/-- The bracket `[z^v (P f)]_{≤ M}` evaluated at the point `x(r,u) = A_r e(u)`:
the replaced 2-adic form of §3 at the point. -/
def lam {R : Type} [Fintype R] (P : R → Row A G) (M : ℝ) (v : G) (e : Point G) (Acoef : R → ℚ) : ℚ :=
  ∑ r, Acoef r * ∑ u ∈ B.Low M, B.fcoeff (P r) (u - v) * e.val u

/-- Low and high parts of a polynomial, by weight. -/
def lowPart (M : ℝ) (p : Poly G) : Poly G := p.filter fun x => decide (B.w x.1 ≤ M)
def highPart (M : ℝ) (p : Poly G) : Poly G := p.filter fun x => decide (¬ B.w x.1 ≤ M)

omit [DecidableEq G] [Fintype A] in
theorem value_split (e : Point G) (M : ℝ) (p : Poly G) :
    value e p = value e (B.lowPart M p) + value e (B.highPart M p) := by
  induction p with
  | nil => simp [lowPart, highPart, value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    simp only [lowPart, highPart] at ih ⊢
    by_cases hw : B.w h ≤ M
    · rw [List.filter_cons_of_pos (by simpa using hw), List.filter_cons_of_neg (by simpa using hw)]
      simp only [value]; linarith
    · rw [List.filter_cons_of_neg (by simpa using hw), List.filter_cons_of_pos (by simpa using hw)]
      simp only [value]; linarith

omit [Fintype A] in
theorem coeff_lowPart (M : ℝ) (p : Poly G) (g : G) (hg : B.w g ≤ M) :
    coeff g (B.lowPart M p) = coeff g p := by
  induction p with
  | nil => simp [lowPart, coeff]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    by_cases hw : B.w h ≤ M
    · simp only [lowPart, List.filter_cons, hw, decide_true, if_true] at ih ⊢
      simp only [coeff, ih]
    · simp only [lowPart, List.filter_cons, hw, decide_false] at ih ⊢
      simp only [coeff, ih, Bool.false_eq_true, if_false]
      have : h ≠ g := by rintro rfl; exact hw hg
      simp [this]

omit [Fintype A] in
theorem value_sum_of_subset (e : Point G) (p : Poly G) (s : Finset G)
    (hs : ∀ x ∈ p, x.1 ∈ s) :
    value e p = ∑ g ∈ s, coeff g p * e.val g := by
  induction p with
  | nil => simp [coeff, value]
  | cons x p ih =>
    rcases x with ⟨h, c⟩
    have hh : h ∈ s := hs (h, c) (by simp)
    have hp : ∀ y ∈ p, y.1 ∈ s := fun y hy => hs y (by simp [hy])
    simp only [value, coeff, add_mul, Finset.sum_add_distrib, ← ih hp]
    simp [ite_mul, hh]

/-- The exact identity behind the valuation lemma: the shifted truncation
`z^v ∑_r A_r (P_r f)^{[t]}` equals the bracket plus the discarded high part. -/
theorem shifted_split {R : Type} [Fintype R] {P : R → Row A G} (hP : ∀ r o, InSub B.Semi (P r o))
    (M : ℝ) {v : G} (hv : v ∈ B.Semi) (e : Point G) (Acoef : R → ℚ) :
    e.val v * ∑ r, Acoef r * value e (B.past (P r) (⌊M⌋₊ + 1)) =
      B.lam P M v e Acoef + ∑ r, Acoef r *
        value e (B.highPart M (shift v 1 (B.past (P r) (⌊M⌋₊ + 1)))) := by
  unfold lam
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  set q := shift v 1 (B.past (P r) (⌊M⌋₊ + 1))
  have hq : value e q = e.val v * value e (B.past (P r) (⌊M⌋₊ + 1)) := by
    rw [value_shift]; ring
  have hlow : value e (B.lowPart M q) = ∑ u ∈ B.Low M, B.fcoeff (P r) (u - v) * e.val u := by
    rw [value_sum_of_subset e _ (B.Low M)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := B.mem_Low.mp hu
      rw [B.coeff_lowPart M q u hu'.2, coeff_shift, one_mul]
      congr 1
      apply B.coeff_past_stable (hP r)
      have h1 : B.w (u - v) ≤ M := by
        rw [map_sub]; linarith [B.w_nonneg hv, hu'.2]
      have := Nat.floor_le_floor (R := ℝ) h1
      omega
    · intro x hx
      simp only [lowPart, List.mem_filter, decide_eq_true_eq] at hx
      exact B.mem_Low.mpr ⟨((B.past_inSub (hP r) _).shift hv 1) x hx.1, hx.2⟩
  have := B.value_split e M q
  rw [hlow] at this
  rw [← mul_assoc, mul_comm (e.val v), mul_assoc, ← hq, this]
  ring

/-- **The `(M − o(1))L` valuation lemma** (§3, critic-425 item (a)).
Suppose the coefficients `A_r` are 2-adic integers, every class `g` has
`v₂(e_n(g)) ≥ (w(g) − o(1))L`, and the truncated combination
`∑ A_r (P_r f)^{[t]}(z_n)`, `t = ⌊M⌋+1`, has valuation `≥ (M − o(1))L`.
Then for every nonnegative class `v`, the replaced 2-adic form
`∑ A_r [z^v P_r f]_{≤M}` has valuation `≥ (M − o(1))L` at the point. -/
theorem tail_valuation {R : Type} [Fintype R] {P : R → Row A G} (hP : ∀ r o, InSub B.Semi (P r o))
    {M : ℝ} {v : G} (hv : v ∈ B.Semi) {e : ℕ → Point G} {L : ℕ → ℝ} {F : Filter ℕ}
    (hL : Tendsto L F atTop)
    (hE : ∀ g, ∀ δ > 0, ∀ᶠ n in F, Small ((e n).val g) ((B.w g - δ) * L n))
    {Acoef : ℕ → R → ℚ} (hA : ∀ᶠ n in F, ∀ r, Small (Acoef n r) 0)
    (hS : ∀ δ > 0, ∀ᶠ n in F,
      Small (∑ r, Acoef n r * value (e n) (B.past (P r) (⌊M⌋₊ + 1))) ((M - δ) * L n)) :
    ∀ δ > 0, ∀ᶠ n in F, Small (B.lam P M v (e n) (Acoef n)) ((M - δ) * L n) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by linarith
  have hL0 : ∀ᶠ n in F, 0 ≤ L n := hL.eventually (eventually_ge_atTop 0)
  -- the discarded high part, one row at a time
  have hhigh : ∀ r, ∀ᶠ n in F, Small (value (e n)
      (B.highPart M (shift v 1 (B.past (P r) (⌊M⌋₊ + 1))))) ((M - δ) * L n) := by
    intro r
    have := eventually_small_list (F := F)
      (B.highPart M (shift v 1 (B.past (P r) (⌊M⌋₊ + 1))))
      (fun n x => x.2 * (e n).val x.1) (fun n => (M - δ) * L n) ?_
    · filter_upwards [this] with n hn
      rwa [value_eq_sum]
    intro x hx
    simp only [highPart, List.mem_filter, decide_eq_true_eq, not_le] at hx
    filter_upwards [eventually_small_const hL x.2 hδ2, hE x.1 (δ / 2) hδ2, hL0] with n h1 h2 hl
    refine (h1.mul h2).mono ?_
    nlinarith
  have hall : ∀ᶠ n in F, ∀ r, Small (value (e n)
      (B.highPart M (shift v 1 (B.past (P r) (⌊M⌋₊ + 1))))) ((M - δ) * L n) :=
    eventually_all.mpr hhigh
  filter_upwards [hall, hA, hS (δ / 2) hδ2, hE v (δ / 2) hδ2, hL0] with n hh hAn hSn hEv hl
  have key := B.shifted_split hP M hv (e n) (Acoef n)
  have hlam : B.lam P M v (e n) (Acoef n) =
      (e n).val v * ∑ r, Acoef n r * value (e n) (B.past (P r) (⌊M⌋₊ + 1)) -
      ∑ r, Acoef n r * value (e n) (B.highPart M (shift v 1 (B.past (P r) (⌊M⌋₊ + 1)))) := by
    rw [key]; ring
  rw [hlam]
  refine Small.sub ((hEv.mul hSn).mono ?_) (small_finset_sum _ _ fun r _ => ?_)
  · nlinarith [B.w_nonneg hv]
  · simpa using (hAn r).mul (hh r)

end System
end PacketWindow
end

/-! # §3: the Subspace step, with the Subspace Theorem as a hypothesis -/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

/-- An upper bound for the projective height of an `S`-integer point:
`∏_κ max(1,|x_κ|) · ∏_{p ∈ S} ∏_κ max(1,|x_κ|_p) ≥ ∏_{v ∈ S∪{∞}} max_κ |x_κ|_v ≥ H(x)`. -/
def Hbig {ι : Type} [Fintype ι] (S : Finset ℕ) (x : ι → ℚ) : ℝ :=
  (∏ κ, max 1 |((x κ : ℚ) : ℝ)|) * ∏ p ∈ S, ∏ κ, max 1 (((padicNorm p (x κ)) : ℚ) : ℝ)

/-- **Schlickewei's `p`-adic Subspace Theorem over `ℚ`** (Bilu, arXiv 0907.2098,
Thm 2.3′, rational case), as an explicit hypothesis, NOT an axiom.
`S` is a finite set of primes; the archimedean place is always included.
For each place, `m ≥ 2` linearly independent rational linear forms in `m`
variables; `ε > 0`. Then the `S`-integer solutions of
`∏_{v} ∏_i |L_{i,v}(x)|_v ≤ H(x)^{-ε}` lie in finitely many proper subspaces,
i.e. in finitely many hyperplanes `ℓ · x = 0`, `ℓ ≠ 0`.
Here the right side uses `Hbig ≥ H`, so the solution set below is contained in
Bilu's and this statement is a consequence of Thm 2.3′. -/
def SubspaceHyp : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι → ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
  ∀ (Linf : ι → ι → ℚ) (Lp : ℕ → ι → ι → ℚ), LinearIndependent ℚ Linf →
    (∀ p ∈ S, LinearIndependent ℚ (Lp p)) → ∀ ε : ℝ, 0 < ε →
    ∃ Λ : Finset (ι → ℚ), (∀ l ∈ Λ, l ≠ 0) ∧
      ∀ x : ι → ℚ, (∀ κ q, q.Prime → q ∉ S → padicNorm q (x κ) ≤ 1) →
        (∏ κ, |((∑ i, Linf κ i * x i : ℚ) : ℝ)|) *
            ∏ p ∈ S, ∏ κ, (((padicNorm p (∑ i, Lp p κ i * x i)) : ℚ) : ℝ)
          ≤ (Hbig S x) ^ (-ε) →
        ∃ l ∈ Λ, ∑ i, l i * x i = 0

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

/-- The places `∞, 2, 3` at the points: the numerical classes are `{2,3}`-units
whose 2-adic valuation is `(w(g) ± o(1)) L`, with log heights `O(L)`. For
`e_n(g) = 2^{a_n(g)} 3^{b_n(g)}` with `a_n(g)/L_n → w(g)` and `b_n(g) = O(L_n)`
all fields hold. -/
structure Places (B : System A G) (e : ℕ → Point G) (L : ℕ → ℝ) (F : Filter ℕ) : Prop where
  lower : ∀ g, ∀ δ > 0, ∀ᶠ n in F, Small ((e n).val g) ((B.w g - δ) * L n)
  upper : ∀ g, ∀ δ > 0, ∀ᶠ n in F,
    |(((e n).val g : ℚ) : ℝ)| * (((padicNorm 3 ((e n).val g)) : ℚ) : ℝ) ≤
      (2 : ℝ) ^ ((B.w g + δ) * L n)
  unit : ∀ n g, |(((e n).val g : ℚ) : ℝ)| * (((padicNorm 2 ((e n).val g)) : ℚ) : ℝ) *
    (((padicNorm 3 ((e n).val g)) : ℚ) : ℝ) ≤ 1
  sint : ∀ n g q, q.Prime → q ≠ 2 → q ≠ 3 → padicNorm q ((e n).val g) ≤ 1
  bound : ∀ g, ∃ K : ℝ, ∀ᶠ n in F, |(((e n).val g : ℚ) : ℝ)| ≤ Real.exp (K * L n) ∧
    (((padicNorm 2 ((e n).val g)) : ℚ) : ℝ) ≤ Real.exp (K * L n) ∧
    (((padicNorm 3 ((e n).val g)) : ℚ) : ℝ) ≤ Real.exp (K * L n)

/-- The output of §2 (distinct classes are independent): a fixed nonzero
combination of distinct classes is eventually nonzero at the points. -/
def ClassIndep (e : ℕ → Point G) (F : Filter ℕ) : Prop :=
  ∀ (s : Finset G) (μ : G → ℚ), (∃ g ∈ s, μ g ≠ 0) →
    ∀ᶠ n in F, ∑ g ∈ s, μ g * (e n).val g ≠ 0

namespace System

variable (B : System A G) [Fintype A]

/-- The first monomial `d` of a non-formal `P f`, for a translation-invariant
linear order (given by an injective additive map `ρ`) refining the weight. -/
theorem exists_first {H : Type} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (ρ : G →+ H) (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) {g₀ : G} (hg₀ : B.fcoeff P g₀ ≠ 0) :
    ∃ d, B.fcoeff P d ≠ 0 ∧ ∀ g, B.fcoeff P g ≠ 0 → ρ d ≤ ρ g := by
  let T := (B.Low (B.w g₀)).filter fun g => B.fcoeff P g ≠ 0
  have hT : g₀ ∈ T := Finset.mem_filter.mpr
    ⟨B.mem_Low.mpr ⟨B.fcoeff_semi hP hg₀, le_rfl⟩, hg₀⟩
  obtain ⟨d, hd, hmin⟩ := T.exists_min_image ρ ⟨g₀, hT⟩
  have hd' := Finset.mem_filter.mp hd
  refine ⟨d, hd'.2, fun g hg => ?_⟩
  by_cases hw : B.w g ≤ B.w g₀
  · exact hmin g (Finset.mem_filter.mpr ⟨B.mem_Low.mpr ⟨B.fcoeff_semi hP hg, hw⟩, hg⟩)
  · have h1 := (B.mem_Low.mp hd'.1).2
    exact (hcompat d g (by linarith)).le

/-- The forms at the place 2: coordinate `(r₁, v + d)` (`v ∈ V`) is replaced by
the bracket form `[z^v P f]_{≤ M}`; all other coordinates are kept. -/
def form2 {R : Type} [DecidableEq R] (P : R → Row A G) (M : ℝ) (r₁ : R) (d : G)
    (V : Finset G) (κ : R × {u // u ∈ B.Low M}) : R × {u // u ∈ B.Low M} → ℚ :=
  if κ.1 = r₁ ∧ κ.2.1 - d ∈ V then fun i => B.fcoeff (P i.1) (i.2.1 - (κ.2.1 - d))
  else Pi.single κ 1

/-- **Triangularity** (§3): the forms at 2 are linearly independent. -/
theorem form2_indep {R : Type} [Fintype R] [DecidableEq R] {H : Type} [AddCommGroup H]
    [LinearOrder H] [IsOrderedAddMonoid H] (ρ : G →+ H) (hρ : Function.Injective ρ)
    (P : R → Row A G) (M : ℝ) (r₁ : R) (d : G) (V : Finset G)
    (hd : B.fcoeff (P r₁) d ≠ 0) (hmin : ∀ g, B.fcoeff (P r₁) g ≠ 0 → ρ d ≤ ρ g) :
    LinearIndependent ℚ (B.form2 P M r₁ d V) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev : ∀ i, ∑ κ, c κ * B.form2 P M r₁ d V κ i = 0 := by
    intro i
    have := congrFun hc i
    simpa [Finset.sum_apply] using this
  let piv : R × {u // u ∈ B.Low M} → Prop := fun κ => κ.1 = r₁ ∧ κ.2.1 - d ∈ V
  -- pivots first
  have hpiv : ∀ κ, piv κ → c κ = 0 := by
    by_contra hcon
    push Not at hcon
    let T := Finset.univ.filter fun κ => piv κ ∧ c κ ≠ 0
    obtain ⟨κ₀, h₀, h₀'⟩ := hcon
    obtain ⟨k, hk, hkmin⟩ := T.exists_min_image (fun κ => ρ (κ.2.1 - d))
      ⟨κ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₀'⟩⟩
    have hk' := (Finset.mem_filter.mp hk).2
    have hsum := hev k
    rw [Finset.sum_eq_single k] at hsum
    · have : B.form2 P M r₁ d V k k = B.fcoeff (P r₁) d := by
        unfold form2; rw [if_pos hk'.1, hk'.1.1, sub_sub_cancel]
      rw [this] at hsum
      exact hk'.2 ((mul_eq_zero.mp hsum).resolve_right hd)
    · intro κ _ hκk
      by_cases hp : piv κ
      · by_cases hcκ : c κ = 0
        · simp [hcκ]
        · have hκT : κ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hcκ⟩
          have hle := hkmin κ hκT
          have hf : B.form2 P M r₁ d V κ k =
              B.fcoeff (P r₁) (k.2.1 - (κ.2.1 - d)) := by
            simp only [form2, show κ.1 = r₁ ∧ κ.2.1 - d ∈ V from hp, and_self, if_true]
            rw [hk'.1.1]
          rw [hf]
          by_cases hz : B.fcoeff (P r₁) (k.2.1 - (κ.2.1 - d)) = 0
          · simp [hz]
          · exfalso
            have h1 := hmin _ hz
            simp only [map_sub] at h1 hle
            -- ρ k ≤ ρ κ and ρ κ ≤ ρ k, so k = κ
            have e1 : ρ κ.2.1 ≤ ρ k.2.1 := by
              have := le_sub_iff_add_le.mp h1
              have e : ρ d + (ρ κ.2.1 - ρ d) = ρ κ.2.1 := by abel
              rwa [e] at this
            have e2 : ρ k.2.1 ≤ ρ κ.2.1 := (sub_le_sub_iff_right _).mp hle
            have hkk : k.2.1 = κ.2.1 := hρ (le_antisymm e2 e1)
            apply hκk
            exact Prod.ext (hp.1.trans hk'.1.1.symm) (Subtype.ext hkk.symm)
      · have hne : k ≠ κ := fun h => hκk h.symm
        simp only [form2, show ¬(κ.1 = r₁ ∧ κ.2.1 - d ∈ V) from hp, if_false,
          Pi.single_apply, hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- then the kept coordinates
  intro κ₀
  by_cases hp : piv κ₀
  · exact hpiv κ₀ hp
  have hsum := hev κ₀
  rw [Finset.sum_eq_single κ₀] at hsum
  · simpa [form2, show ¬(κ₀.1 = r₁ ∧ κ₀.2.1 - d ∈ V) from hp] using hsum
  · intro κ _ hκ
    by_cases hq : piv κ
    · simp [hpiv κ hq]
    · simp only [form2, show ¬(κ.1 = r₁ ∧ κ.2.1 - d ∈ V) from hq, if_false,
        Pi.single_apply, Ne.symm hκ, if_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ κ₀) h

end System
end PacketWindow
end

/-! # §3: the relation step from the Subspace hypothesis -/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

/-- Clearing denominators: `D = ∏_r den(a_r)` makes every `D a_r` an integer. -/
theorem clear_den {R : Type} [Fintype R] [DecidableEq R] (a : R → ℚ) (r : R) :
    ∃ z : ℤ, ((∏ r', ((a r').den : ℚ)) * a r) = z := by
  refine ⟨(∏ r' ∈ Finset.univ.erase r, ((a r').den : ℤ)) * (a r).num, ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), mul_assoc, Rat.den_mul_eq_num]
  push_cast; rfl

theorem abs_le_ht (q : ℚ) : |(q : ℝ)| ≤ ht q := by
  have h1 : |(q.num : ℝ)| = |(q : ℝ)| * q.den := num_abs_eq q
  have h2 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  calc |(q : ℝ)| ≤ |(q : ℝ)| * q.den := le_mul_of_one_le_right (abs_nonneg _) h2
    _ = |(q.num : ℝ)| := h1.symm
    _ ≤ ht q := num_le_ht q

theorem small_of_int (q : ℚ) (h : ∃ z : ℤ, q = z) : Small q 0 := by
  obtain ⟨z, rfl⟩ := h; exact small_int z

theorem padicNorm_int_le (p : ℕ) [Fact p.Prime] (q : ℚ) (h : ∃ z : ℤ, q = z) :
    (((padicNorm p q) : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨z, rfl⟩ := h; exact_mod_cast padicNorm.of_int z

namespace System

variable (B : System A G) [Fintype A]

theorem form2_dot_piv {R : Type} [Fintype R] [DecidableEq R] (P : R → Row A G) (M : ℝ)
    (r₁ : R) (d : G) (V : Finset G) (κ : R × {u // u ∈ B.Low M})
    (hκ : κ.1 = r₁ ∧ κ.2.1 - d ∈ V) (e : Point G) (Acoef : R → ℚ) :
    ∑ i, B.form2 P M r₁ d V κ i * (Acoef i.1 * e.val i.2.1) =
      B.lam P M (κ.2.1 - d) e Acoef := by
  unfold form2 lam
  rw [if_pos hκ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort (B.Low M)]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem form2_dot_nonpiv {R : Type} [Fintype R] [DecidableEq R] (P : R → Row A G) (M : ℝ)
    (r₁ : R) (d : G) (V : Finset G) (κ : R × {u // u ∈ B.Low M})
    (hκ : ¬ (κ.1 = r₁ ∧ κ.2.1 - d ∈ V)) (x : R × {u // u ∈ B.Low M} → ℚ) :
    ∑ i, B.form2 P M r₁ d V κ i * x i = x κ := by
  unfold form2
  rw [if_neg hκ]
  simp [Pi.single_apply]

theorem coord_dot {ι : Type} [Fintype ι] [DecidableEq ι] (κ : ι) (x : ι → ℚ) :
    ∑ i, (Pi.single κ (1 : ℚ) : ι → ℚ) i * x i = x κ := by
  simp [Pi.single_apply]

set_option maxHeartbeats 4000000 in
/-- **The relation step (equation (4)) from the Subspace Theorem.** Under
`SubspaceHyp`, the places hypotheses, the §2 class independence, a
translation-invariant order refining the weight, and the actual packet
recurrence (`Tracks`) along packet counts `h → ∞`, every spanning
configuration with a non-formal row admits, on a finer filter, a fixed
relation `∑ a_i Q_i(z_n) = 0` with `Q_j(z_n) ≠ 0`. -/
theorem relationStep_of_subspace (hsub : SubspaceHyp) {e : ℕ → Point G} {L : ℕ → ℝ}
    {F₀ : Filter ℕ} (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hind : ClassIndep e F₀) {H : Type} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] (ρ : G →+ H) (hρ : Function.Injective ρ)
    (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ} {h : ℕ → ℕ}
    (hx : ∀ᶠ n in F₀, B.Tracks (e n) (c n) (X n) (h n)) (hh : Tendsto h F₀ atTop) :
    B.RelationStep e L c X F₀ := by
  classical
  intro R _ _ P a F hF hFF hP ha hy hnf
  obtain ⟨r₁, hr₁⟩ := hnf
  rw [B.formal_iff (hP r₁)] at hr₁
  push Not at hr₁
  obtain ⟨g₀, hg₀⟩ := hr₁
  obtain ⟨d, hd, hmin⟩ := B.exists_first ρ hcompat (hP r₁) hg₀
  have hdS : d ∈ B.Semi := B.fcoeff_semi (hP r₁) hd
  have hwd : 0 ≤ B.w d := B.w_nonneg hdS
  -- coefficient heights
  choose Ka hKa using ha
  set CA : ℝ := 2 * ∑ r, |Ka r| with hCA
  have hCA0 : 0 ≤ CA := by positivity
  -- the choice of M (δ = 1)
  set ℓ : ℝ := Real.log 2 with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by norm_num)
  set s : ℕ := Fintype.card A
  set b₀ : A := B.word 0
  set M : ℝ := max (max (4 * B.w d) (B.w (B.z b₀)))
    (4 * (2 + ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ)) with hM
  have hM1 : 4 * B.w d ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : B.w (B.z b₀) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : 4 * (2 + ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ) ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans (by linarith) hM1
  have hM4 : 2 ≤ M / 4 := by
    have : 0 ≤ ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ := by positivity
    linarith
  set V : Finset G := B.Low (M / 2) with hV
  -- the variables
  set ι := R × {u // u ∈ B.Low M}
  set D : ℕ → ℚ := fun n => ∏ r, ((a n r).den : ℚ) with hD
  set Acoef : ℕ → R → ℚ := fun n r => D n * a n r with hAcoef
  have hAint : ∀ n r, ∃ z : ℤ, Acoef n r = z := fun n r => clear_den (a n) r
  have hDpos : ∀ n, 0 < D n := fun n =>
    Finset.prod_pos fun r _ => by exact_mod_cast (a n r).den_pos
  set x : ℕ → ι → ℚ := fun n i => Acoef n i.1 * (e n).val i.2.1 with hx_def
  -- the card of ι is at least 2
  have hz0 : B.z b₀ ≠ 0 := by
    intro h0; have := B.growth b₀; rw [h0, map_zero] at this; linarith
  have hcard : 2 ≤ Fintype.card ι := by
    have h0 : (0 : G) ∈ B.Low M := B.zero_mem_Low hM0
    have h1 : B.z b₀ ∈ B.Low M := B.mem_Low.mpr
      ⟨AddSubmonoid.subset_closure (Set.mem_range_self b₀), hM2⟩
    have : 2 ≤ Fintype.card {u // u ∈ B.Low M} := by
      rw [Fintype.card_coe]
      exact Finset.one_lt_card.mpr ⟨0, h0, B.z b₀, h1, hz0.symm⟩
    calc 2 ≤ Fintype.card {u // u ∈ B.Low M} := this
      _ ≤ Fintype.card R * Fintype.card {u // u ∈ B.Low M} :=
          Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨r₁⟩)
      _ = Fintype.card ι := (Fintype.card_prod _ _).symm
  -- heights of the classes
  choose Kb hKb using pl.bound
  set Ke : ℝ := ∑ u ∈ B.Low M, |Kb u| with hKe
  have hKe0 : 0 ≤ Ke := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKbe : ∀ u ∈ B.Low M, Kb u ≤ Ke := fun u hu =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun u => |Kb u|)
      (fun _ _ => abs_nonneg _) hu)
  set K1 : ℝ := CA + Ke with hK1def
  set Kh : ℝ := 3 * Fintype.card ι * K1 + 1 with hKh
  have hK1 : 0 ≤ K1 := add_nonneg hCA0 hKe0
  have hKh0 : 0 < Kh := by positivity
  set ε : ℝ := 1 / Kh with hεdef
  have hε : 0 < ε := by positivity
  -- the forms
  let Linf : ι → ι → ℚ := fun κ => Pi.single κ 1
  let Lp : ℕ → ι → ι → ℚ := fun p => if p = 2 then B.form2 P M r₁ d V else Linf
  have hLinf : LinearIndependent ℚ Linf := by
    convert (Pi.basisFun ℚ ι).linearIndependent using 1
    funext κ; simp [Linf, Pi.basisFun_apply]
  have hLp : ∀ p ∈ ({2, 3} : Finset ℕ), LinearIndependent ℚ (Lp p) := by
    intro p _
    by_cases hp : p = 2
    · simp only [Lp, hp, if_true]; exact B.form2_indep ρ hρ P M r₁ d V hd hmin
    · simp only [Lp, hp, if_false]; exact hLinf
  obtain ⟨Λ, hΛ0, hΛ⟩ := hsub ι hcard {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) Linf Lp hLinf hLp ε hε
  -- eventual facts
  have hLF : Tendsto L F atTop := hL.mono_left hFF
  have hL0 : ∀ᶠ n in F, 0 ≤ L n := hLF.eventually (eventually_ge_atTop 0)
  have hAbound : ∀ᶠ n in F, ∀ r, |((Acoef n r : ℚ) : ℝ)| ≤ Real.exp (CA * L n) := by
    filter_upwards [eventually_all.mpr hKa, hL0] with n hn hl
    intro r
    have hDle : ((D n : ℚ) : ℝ) ≤ ∏ r', ht (a n r') := by
      simp only [hD]; push_cast
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun r' _ => den_le_ht _)
    have hprod : ∏ r', ht (a n r') ≤ Real.exp ((∑ r', |Ka r'|) * L n) := by
      calc ∏ r', ht (a n r') ≤ ∏ r', Real.exp (|Ka r'| * L n) :=
            Finset.prod_le_prod₀ (fun r' _ => by linarith [one_le_ht (a n r')]) fun r' _ =>
              (hn r').trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hl))
        _ = Real.exp ((∑ r', |Ka r'|) * L n) := by rw [← Real.exp_sum, Finset.sum_mul]
    have har : |((a n r : ℚ) : ℝ)| ≤ Real.exp ((∑ r', |Ka r'|) * L n) := by
      refine (abs_le_ht _).trans ((hn r).trans (Real.exp_le_exp.mpr ?_))
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun r' => |Ka r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r))) hl
    have hD0 : (0 : ℝ) ≤ ((D n : ℚ) : ℝ) := by exact_mod_cast (hDpos n).le
    simp only [hAcoef]
    push_cast
    rw [abs_mul, abs_of_nonneg hD0]
    calc ((D n : ℚ) : ℝ) * |((a n r : ℚ) : ℝ)|
        ≤ Real.exp ((∑ r', |Ka r'|) * L n) * Real.exp ((∑ r', |Ka r'|) * L n) :=
          mul_le_mul (hDle.trans hprod) har (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (CA * L n) := by rw [← Real.exp_add, hCA]; ring_nf
  have hEb : ∀ᶠ n in F, ∀ u ∈ B.Low M, |(((e n).val u : ℚ) : ℝ)| ≤ Real.exp (Ke * L n) ∧
      (((padicNorm 2 ((e n).val u)) : ℚ) : ℝ) ≤ Real.exp (Ke * L n) ∧
      (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) ≤ Real.exp (Ke * L n) := by
    filter_upwards [hFF ((eventually_all_finset (B.Low M)).mpr fun u _ => hKb u), hL0]
      with n hn hl u hu
    have hm : Real.exp (Kb u * L n) ≤ Real.exp (Ke * L n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hKbe u hu) hl)
    obtain ⟨h1, h2, h3⟩ := hn u hu
    exact ⟨h1.trans hm, h2.trans hm, h3.trans hm⟩
  have hUp : ∀ᶠ n in F, ∀ u ∈ B.Low M,
      |(((e n).val u : ℚ) : ℝ)| * (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) ≤
        (2 : ℝ) ^ ((B.w u + 1) * L n) :=
    hFF ((eventually_all_finset (B.Low M)).mpr fun u _ => pl.upper u 1 one_pos)
  -- input (3) for the valuation lemma
  set t : ℕ := ⌊M⌋₊ + 1
  have hS : ∀ δ > 0, ∀ᶠ n in F,
      Small (∑ r, Acoef n r * value (e n) (B.past (P r) t)) ((M - δ) * L n) := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    filter_upwards [hy, hFF hx, (hh.mono_left hFF).eventually (eventually_ge_atTop t),
      hFF (pl.lower (B.M t) (δ / 2) hδ2), eventually_small_const hLF (B.U t) hδ2, hL0]
      with n hyn hxn htn hEn hUn hl
    have hcomp := B.composed hyn hxn t htn
    have heq : ∑ r, Acoef n r * value (e n) (B.past (P r) t) =
        D n * ((B.U t * (e n).val (B.M t)) * (X n t : ℚ)) := by
      rw [← hcomp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [hAcoef]; ring
    rw [heq]
    have hDs : Small (D n) 0 := small_of_int _ ⟨∏ r, ((a n r).den : ℤ), by simp [hD]⟩
    have hXs : Small (X n t : ℚ) 0 := small_of_int _ ⟨X n t, by simp⟩
    have hwt : (t : ℝ) ≤ B.w (B.M t) := B.w_M_ge t
    have htM : M < t := by
      have := Nat.lt_floor_add_one M; push_cast [t]; linarith
    refine (hDs.mul ((hUn.mul hEn).mul hXs)).mono ?_
    nlinarith
  have hlam : ∀ᶠ n in F, ∀ v ∈ V, Small (B.lam P M v (e n) (Acoef n)) ((M - 1) * L n) := by
    refine (eventually_all_finset V).mpr fun v hv => ?_
    exact B.tail_valuation hP (B.mem_Low.mp hv).1 hLF
      (fun g δ hδ => hFF (pl.lower g δ hδ))
      (Eventually.of_forall fun n r => small_of_int _ (hAint n r)) hS 1 one_pos
  -- the inequality at the points
  have hev : ∀ᶠ n in F, ∃ l ∈ Λ, ∑ i, l i * x n i = 0 := by
    filter_upwards [hAbound, hEb, hUp, hlam, hL0] with n hAn hEn hUpn hlamn hl
    apply hΛ (x n)
    · -- `{2,3}`-integrality
      intro κ q hq hqS
      have hq2 : q ≠ 2 := fun h => hqS (by simp [h])
      have hq3 : q ≠ 3 := fun h => hqS (by simp [h])
      haveI := Fact.mk hq
      simp only [hx_def, padicNorm.mul]
      obtain ⟨z, hz⟩ := hAint n κ.1
      rw [hz]
      exact mul_le_one₀ (padicNorm.of_int z) (padicNorm.nonneg _)
        (pl.sint n κ.2.1 q hq hq2 hq3)
    · -- the product bound
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      set sv : ℝ := (2 : ℝ) ^ (-((M / 4 - 2) * L n)) with hsv
      have hsv1 : sv ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (mul_nonneg (by linarith) hl))
      have hsv0 : 0 < sv := by positivity
      let piv : ι → Prop := fun κ => κ.1 = r₁ ∧ κ.2.1 - d ∈ V
      -- the factor at each coordinate
      have hfac : ∀ κ, |((x n κ : ℚ) : ℝ)| *
          (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
          (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤
          Real.exp (CA * L n) * (if piv κ then sv else 1) := by
        intro κ
        obtain ⟨z, hz⟩ := hAint n κ.1
        have hA2 : (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 := padicNorm_int_le 2 _ ⟨z, hz⟩
        have hA3 : (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 := padicNorm_int_le 3 _ ⟨z, hz⟩
        have hAabs := hAn κ.1
        by_cases hp : piv κ
        · rw [if_pos hp, B.form2_dot_piv P M r₁ d V κ hp (e n) (Acoef n)]
          set v := κ.2.1 - d
          set u := κ.2.1
          have hvV : v ∈ V := hp.2
          have hwv : B.w v ≤ M / 2 := (B.mem_Low.mp hvV).2
          have hwu : B.w u = B.w v + B.w d := by
            show B.w κ.2.1 = B.w (κ.2.1 - d) + B.w d
            rw [← map_add, sub_add_cancel]
          have hlv := hlamn v hvV
          unfold Small at hlv
          have hup := hUpn u κ.2.2
          simp only [hx_def, padicNorm.mul, Rat.cast_mul, abs_mul]
          calc |((Acoef n κ.1 : ℚ) : ℝ)| * |(((e n).val u : ℚ) : ℝ)| *
                (((padicNorm 2 (B.lam P M v (e n) (Acoef n))) : ℚ) : ℝ) *
                ((((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) *
                  (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ))
              ≤ Real.exp (CA * L n) * 1 *
                ((2 : ℝ) ^ ((B.w u + 1) * L n) * (2 : ℝ) ^ (-((M - 1) * L n))) := by
                have h3n : (0 : ℝ) ≤ (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) := by
                  exact_mod_cast padicNorm.nonneg _
                have h2n : (0 : ℝ) ≤ (((padicNorm 2 (B.lam P M v (e n) (Acoef n)))
                    : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
                have := mul_le_mul hup hlv h2n (by positivity)
                have h3a : (0 : ℝ) ≤ (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) := by
                  exact_mod_cast padicNorm.nonneg _
                calc _ = (|((Acoef n κ.1 : ℚ) : ℝ)| * (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ))
                      * ((|(((e n).val u : ℚ) : ℝ)| * (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ))
                      * (((padicNorm 2 (B.lam P M v (e n) (Acoef n))) : ℚ) : ℝ)) := by ring
                  _ ≤ (Real.exp (CA * L n) * 1) *
                      ((2 : ℝ) ^ ((B.w u + 1) * L n) * (2 : ℝ) ^ (-((M - 1) * L n))) :=
                    mul_le_mul (mul_le_mul hAabs hA3 h3a (Real.exp_pos _).le) this
                      (by positivity) (by positivity)
            _ ≤ Real.exp (CA * L n) * sv := by
                rw [mul_one, ← Real.rpow_add (by norm_num)]
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                nlinarith
        · rw [if_neg hp, mul_one, B.form2_dot_nonpiv P M r₁ d V κ hp (x n)]
          have hu := pl.unit n κ.2.1
          simp only [hx_def, padicNorm.mul, Rat.cast_mul, abs_mul]
          have h2e : (0 : ℝ) ≤ (((padicNorm 2 ((e n).val κ.2.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h3e : (0 : ℝ) ≤ (((padicNorm 3 ((e n).val κ.2.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h2a : (0 : ℝ) ≤ (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h3a : (0 : ℝ) ≤ (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          calc _ = (|((Acoef n κ.1 : ℚ) : ℝ)| * ((((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) *
                (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ))) *
                (|(((e n).val κ.2.1 : ℚ) : ℝ)| * (((padicNorm 2 ((e n).val κ.2.1)) : ℚ) : ℝ) *
                (((padicNorm 3 ((e n).val κ.2.1)) : ℚ) : ℝ)) := by ring
            _ ≤ (Real.exp (CA * L n) * (1 * 1)) * 1 :=
                mul_le_mul (mul_le_mul hAabs (mul_le_mul hA2 hA3 h3a zero_le_one)
                  (by positivity) (Real.exp_pos _).le) hu (by positivity) (by positivity)
            _ = Real.exp (CA * L n) := by ring
      -- assemble
      have hprod_eq : (∏ κ, |((∑ i, Linf κ i * x n i : ℚ) : ℝ)|) *
          ∏ p ∈ ({2, 3} : Finset ℕ), ∏ κ, (((padicNorm p (∑ i, Lp p κ i * x n i)) : ℚ) : ℝ) =
          ∏ κ, (|((x n κ : ℚ) : ℝ)| *
            (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
            (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) := by
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        simp only [Lp, Linf, if_true, show (3 : ℕ) ≠ 2 by norm_num, if_false, coord_dot]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
      rw [hprod_eq]
      -- product of the per-coordinate bounds
      have hstep1 : ∏ κ, (|((x n κ : ℚ) : ℝ)| *
            (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
            (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) ≤
          ∏ κ, (Real.exp (CA * L n) * (if piv κ then sv else 1)) :=
        Finset.prod_le_prod₀ (fun κ _ => by
          have : (0 : ℝ) ≤ (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have : (0 : ℝ) ≤ (((padicNorm 3 (x n κ)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          positivity) fun κ _ => hfac κ
      have hpivcard : V.card ≤ (Finset.univ.filter piv).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v + d ∈ B.Low M then ((r₁, ⟨v + d, hv⟩) : ι) else (r₁, ⟨0, B.zero_mem_Low hM0⟩)) ?_ ?_
        · intro v hv
          have hvd : v + d ∈ B.Low M := by
            have hv' := B.mem_Low.mp hv
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv'.1 hdS, ?_⟩
            rw [map_add]; linarith
          beta_reduce
          rw [dif_pos hvd, Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, rfl, ?_⟩
          simpa using Finset.mem_coe.mp hv
        · intro v hv v' hv' hvv
          have hvd : v + d ∈ B.Low M := by
            have hv1 := B.mem_Low.mp (Finset.mem_coe.mp hv)
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv1.1 hdS, ?_⟩
            rw [map_add]; linarith
          have hvd' : v' + d ∈ B.Low M := by
            have hv1 := B.mem_Low.mp (Finset.mem_coe.mp hv')
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv1.1 hdS, ?_⟩
            rw [map_add]; linarith
          have h2 := congrArg (fun κ : ι => κ.2.1) hvv
          simp only [dif_pos hvd, dif_pos hvd'] at h2
          exact add_right_cancel h2
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, B.zero_mem_Low (by linarith)⟩
      have hcardι : (Fintype.card ι : ℝ) ≤ Fintype.card R * 2 ^ s * V.card := by
        have := B.card_Low_le M
        have h2 : Fintype.card ι = Fintype.card R * (B.Low M).card := by
          rw [Fintype.card_prod, Fintype.card_coe]
        rw [h2]; push_cast
        have : ((B.Low M).card : ℝ) ≤ 2 ^ s * V.card := by exact_mod_cast this
        nlinarith [(Nat.cast_nonneg (Fintype.card R) : (0 : ℝ) ≤ _)]
      have hstep2 : ∏ κ, (Real.exp (CA * L n) * (if piv κ then sv else 1)) ≤ Real.exp (-L n) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one, Finset.card_univ]
        have hpow : sv ^ (Finset.univ.filter piv).card ≤ sv ^ V.card :=
          pow_le_pow_of_le_one hsv0.le hsv1 hpivcard
        have hsvexp : sv = Real.exp (-((M / 4 - 2) * L n) * ℓ) := by
          rw [hsv, Real.rpow_def_of_pos (by norm_num)]; congr 1; rw [hℓ]; ring
        calc Real.exp (CA * L n) ^ Fintype.card ι * sv ^ (Finset.univ.filter piv).card
            ≤ Real.exp (CA * L n) ^ Fintype.card ι * sv ^ V.card :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = Real.exp (Fintype.card ι * (CA * L n) + V.card * (-((M / 4 - 2) * L n) * ℓ)) := by
              rw [hsvexp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-L n) := by
              apply Real.exp_le_exp.mpr
              have hkey : (Fintype.card R * 2 ^ s * CA + 1) ≤ (M / 4 - 2) * ℓ := by
                have h4 : ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ ≤ M / 4 - 2 := by
                  linarith
                have := (div_le_iff₀ hℓ0).mp h4
                linarith
              have hVr : (1 : ℝ) ≤ V.card := by exact_mod_cast hVpos
              have hA : (Fintype.card ι : ℝ) * CA ≤ Fintype.card R * 2 ^ s * V.card * CA :=
                mul_le_mul_of_nonneg_right hcardι hCA0
              have h5 : (Fintype.card ι : ℝ) * CA + 1 ≤ V.card * ((M / 4 - 2) * ℓ) := by
                nlinarith
              have h6 := mul_le_mul_of_nonneg_right h5 hl
              nlinarith
      -- the height
      have hHbig : Hbig {2, 3} (x n) ≤ Real.exp (Kh * L n) := by
        have hxb : ∀ κ, max 1 |((x n κ : ℚ) : ℝ)| ≤ Real.exp (K1 * L n) ∧
            max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (K1 * L n) ∧
            max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (K1 * L n) := by
          intro κ
          obtain ⟨z, hz⟩ := hAint n κ.1
          have hA2 : (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 :=
            padicNorm_int_le 2 _ ⟨z, hz⟩
          have hA3 : (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 :=
            padicNorm_int_le 3 _ ⟨z, hz⟩
          obtain ⟨e1, e2, e3⟩ := hEn κ.2.1 κ.2.2
          have h1 : (1 : ℝ) ≤ Real.exp (K1 * L n) := Real.one_le_exp (by positivity)
          have hKe1 : Real.exp (Ke * L n) ≤ Real.exp (K1 * L n) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl)
          refine ⟨max_le h1 ?_, max_le h1 ?_, max_le h1 ?_⟩
          · simp only [hx_def, Rat.cast_mul, abs_mul]
            calc _ ≤ Real.exp (CA * L n) * Real.exp (Ke * L n) :=
                  mul_le_mul (hAn κ.1) e1 (abs_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (K1 * L n) := by rw [← Real.exp_add, hK1def]; ring_nf
          · simp only [hx_def, padicNorm.mul, Rat.cast_mul]
            calc _ ≤ 1 * Real.exp (Ke * L n) :=
                  mul_le_mul hA2 e2 (by exact_mod_cast padicNorm.nonneg _) zero_le_one
              _ ≤ _ := by rw [one_mul]; exact hKe1
          · simp only [hx_def, padicNorm.mul, Rat.cast_mul]
            calc _ ≤ 1 * Real.exp (Ke * L n) :=
                  mul_le_mul hA3 e3 (by exact_mod_cast padicNorm.nonneg _) zero_le_one
              _ ≤ _ := by rw [one_mul]; exact hKe1
        unfold Hbig
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        have p1 : ∏ κ, max 1 |((x n κ : ℚ) : ℝ)| ≤ Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).1
        have p2 : ∏ κ, max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) ≤
            Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).2.1
        have p3 : ∏ κ, max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤
            Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).2.2
        calc _ ≤ Real.exp (K1 * L n) ^ Fintype.card ι *
              (Real.exp (K1 * L n) ^ Fintype.card ι * Real.exp (K1 * L n) ^ Fintype.card ι) :=
              mul_le_mul p1 (mul_le_mul p2 p3 (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = Real.exp (3 * Fintype.card ι * K1 * L n) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (Kh * L n) := Real.exp_le_exp.mpr (by nlinarith)
      have hH1 : 0 < Hbig {2, 3} (x n) := by unfold Hbig; positivity
      calc _ ≤ Real.exp (-L n) := hstep1.trans hstep2
        _ = (Real.exp (Kh * L n)) ^ (-ε) := by
            rw [← Real.exp_mul]; congr 1; rw [hεdef]; field_simp
        _ ≤ (Hbig {2, 3} (x n)) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hH1 hHbig (by linarith)
  -- pigeonhole over the finitely many hyperplanes
  obtain ⟨l, hlΛ, hfreq⟩ : ∃ l ∈ Λ, ∃ᶠ n in F, ∑ i, l i * x n i = 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ n in F, ∀ l ∈ Λ, ¬ ∑ i, l i * x n i = 0 :=
      (eventually_all_finset Λ).mpr fun l hl => by
        simpa [Filter.not_frequently] using hcon l hl
    obtain ⟨n, ⟨l, hl, h1⟩, h2⟩ := (hev.and hall).exists
    exact h2 l hl h1
  -- the polynomials Q
  let Q : R → Poly G := fun r =>
    (Finset.univ : Finset {u // u ∈ B.Low M}).toList.map fun u => (u.1, l (r, u))
  have hvalQ : ∀ (e' : Point G) r, value e' (Q r) = ∑ u : {u // u ∈ B.Low M}, l (r, u) * e'.val u.1 := by
    intro e' r
    rw [value_eq_sum, List.map_map]
    exact Finset.sum_map_toList _ _
  have hxsum : ∀ n, ∑ i, l i * x n i = D n * ∑ r, a n r * value (e n) (Q r) := by
    intro n
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hvalQ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hx_def, hAcoef]; ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hΛ0 l hlΛ)
  refine ⟨F ⊓ 𝓟 {n | ∑ i, l i * x n i = 0}, frequently_iff_neBot.mp hfreq, inf_le_left,
    Q, i₀.1, fun r y hy => ?_, ?_, ?_⟩
  · simp only [Q, List.mem_map, Finset.mem_toList] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact (B.mem_Low.mp u.2).1
  · refine mem_inf_of_right (Filter.mem_principal.mpr fun n hn => ?_)
    have hn' : ∑ i, l i * x n i = 0 := hn
    rw [hxsum] at hn'
    exact (mul_eq_zero.mp hn').resolve_left (hDpos n).ne'
  · have hne := hind (B.Low M) (fun g => if hg : g ∈ B.Low M then l (i₀.1, ⟨g, hg⟩) else 0)
      ⟨i₀.2.1, i₀.2.2, by simpa using hi₀⟩
    refine mem_inf_of_left (hFF (hne.mono fun n hn => ?_))
    rw [hvalQ]
    rw [← Finset.sum_coe_sort (B.Low M)] at hn
    simpa using hn

end System
end PacketWindow
end

/-! # The packet theorem, conditional on the Subspace hypothesis and §2 -/

noncomputable section
open Filter

namespace PacketWindow

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

namespace System

variable (B : System A G) [Fintype A]

/-- **anton's packet theorem (n-617cf7f99b), §3 + §4, conditional on
`SubspaceHyp` and on the §2 output `ClassIndep`.** Along any nontrivial
filter (a subsequence of counterexamples), if the boundary integers follow the
packets for a number of packets `h → ∞`, the classes satisfy `Places`, the
inputs have log height `O(L)`, and a translation-invariant order refines the
weight, then two boundary integers coincide, frequently. -/
theorem repeat_of_subspace [DecidableEq A] (hsub : SubspaceHyp) {e : ℕ → Point G}
    {L : ℕ → ℝ} {F₀ : Filter ℕ} [F₀.NeBot] (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hind : ClassIndep e F₀) {H : Type} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] (ρ : G →+ H) (hρ : Function.Injective ρ)
    (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    (he : ∀ g, LogBounded L F₀ (fun n => (e n).val g))
    {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ} {h : ℕ → ℕ}
    (hX0 : LogBounded L F₀ (fun n => (X n 0 : ℚ)))
    (hc : ∀ b, LogBounded L F₀ (fun n => c n b))
    (hx : ∀ᶠ n in F₀, B.Tracks (e n) (c n) (X n) (h n)) (hh : Tendsto h F₀ atTop) :
    ∃ i j, i < j ∧ ∃ᶠ n in F₀, j ≤ h n ∧ X n i = X n j :=
  B.repeat_of_relationStep
    (B.relationStep_of_subspace hsub pl hL hind ρ hρ hcompat hx hh)
    (hL.eventually (eventually_ge_atTop 1)) he hX0 hc hx hh

end System

namespace Packet

variable (B : System A G) [Fintype A]

/-- **The packet theorem on actual shortcut orbits**, conditional on
`SubspaceHyp` and `ClassIndep` (§2). Packet words `p n b` (positive lengths)
whose inverse slopes factor through the classes, followed by the actual
shortcut orbit of `x n` for `h n → ∞` packets, force two packet boundaries
`i < j` with equal shortcut iterates (hence a bounded orbit), frequently. -/
theorem repeat_of_subspace [DecidableEq A] (hsub : SubspaceHyp) {e : ℕ → Point G}
    {L : ℕ → ℝ} {F₀ : Filter ℕ} [F₀.NeBot] (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hind : ClassIndep e F₀) {H : Type} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] (ρ : G →+ H) (hρ : Function.Injective ρ)
    (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    (he : ∀ g, LogBounded L F₀ (fun n => (e n).val g))
    (p : ℕ → A → List Bool) (x h : ℕ → ℕ) (hh : Tendsto h F₀ atTop)
    (hl : ∀ᶠ n in F₀, ∀ b, 0 < (p n b).length)
    (hz : ∀ᶠ n in F₀, ∀ b, slope (p n b) = B.u b * (e n).val (B.z b))
    (hw : ∀ᶠ n in F₀, ∀ i < h n,
      Follows (p n (B.word i)) (shortcut^[boundaryTime B (p n) i] (x n)))
    (hX0 : LogBounded L F₀ (fun n => (x n : ℚ)))
    (hc : ∀ b, LogBounded L F₀ (fun n => offset (p n b))) :
    ∃ i j, i < j ∧ ∃ᶠ n in F₀, j ≤ h n ∧
      boundaryTime B (p n) i < boundaryTime B (p n) j ∧
      shortcut^[boundaryTime B (p n) i] (x n) = shortcut^[boundaryTime B (p n) j] (x n) ∧
      ∃ K : ℕ, ∀ t : ℕ, shortcut^[t] (x n) ≤ K := by
  have hx : ∀ᶠ n in F₀, B.Tracks (e n) (fun b => offset (p n b))
      (fun i => shortcut^[boundaryTime B (p n) i] (x n)) (h n) := by
    filter_upwards [hz, hw] with n hzn hwn
    exact tracks B hzn hwn
  obtain ⟨i, j, hij, hfr⟩ := B.repeat_of_subspace hsub pl hL hind ρ hρ hcompat he
    (X := fun n i => shortcut^[boundaryTime B (p n) i] (x n))
    (by simpa [boundaryTime] using hX0) hc hx hh
  refine ⟨i, j, hij, ?_⟩
  have := hfr.and_eventually hl
  refine this.mono fun n ⟨⟨hjn, heq⟩, hln⟩ => ⟨hjn, strict_time B hln hij, heq, ?_⟩
  exact bounded_of_repeat shortcut (x n) (strict_time B hln hij) heq

end Packet
end PacketWindow
end
