import Collatz.Community.Ledger.PacketSubspaceChain

/-!
# §2 of anton's packet theorem: distinct classes are independent

Mathematics: **anton**, n-617cf7f99b ("Every bounded dictionary of comparable
packets forces an actual repeat"), §2: "Distinct classes have no nonzero fixed
rational linear relation on any infinite subsequence ... take a shortest
relation ... the resulting m units sum to zero ... at each place in S use the
m−1 forms omitting a largest coordinate there ... the product of their absolute
values over S is the reciprocal projective height by the unit property".
Formalised by DreamingOfClouds (lean-175), on top of
`Collatz/Community/Ledger/PacketSubspaceChain.lean` (lean-174, which contains
alfredrossi's §4).

Main results (namespace `PacketWindow`):
* `sprod_unit`: the exact product formula `|x| · ∏_{p ∈ S} |x|_p = 1` for an
  `S`-unit `x ∈ ℚ` (elementary; `Places.unit` only gave `≤ 1`).
* `unit_equation`: from `SubspaceHyp`, the solutions of `1 + x₁ + … + x_k = 0`
  (`k ≥ 2`) in `S`-units lie in finitely many fixed hyperplanes. At every place
  the forms omit a largest coordinate of `(1, x)`; the product of the forms is
  then exactly `1 / ∏_v ‖(1,x)‖_v` and `Hbig ≤ (∏_v ‖(1,x)‖_v)^k`, so `ε = 1/k`.
* `classIndep_of_ratio`: `SubspaceHyp` + classes are `S₀`-units + the **ratio
  property** `RatioProp` (every nonzero class eventually avoids every fixed
  rational) imply `ClassIndep`. Proof: strong induction on the support (a
  shortest relation); sizes 1 and 2 directly (size 2 *is* the ratio property);
  size `m ≥ 3` by `unit_equation` with `k = m − 1` and pigeonhole on the filter.
* `classIndep_iff_ratio`: under `SubspaceHyp`, `ClassIndep ↔ RatioProp`, so the
  ratio property is exactly what §1 must provide.
* `ratio_of_weight_ne_zero`: under `Places` and `L → ∞`, every class of
  nonzero weight has the ratio property automatically. So §1 owes the ratio
  property only for nonzero classes of weight `0` (`RatioOnKernel`).
* `Packet.repeat_of_subspace_ratio`: the chained packet theorem of lean-174
  with `ClassIndep` replaced by `RatioOnKernel`.

The Subspace Theorem enters only through the hypothesis `SubspaceHyp`; no axiom.
-/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

/-! ## The exact product formula over `S ∪ {∞}` -/

/-- `|x|_∞ · ∏_{p ∈ S} |x|_p`. -/
def sprod (S : Finset ℕ) (x : ℚ) : ℚ := |x| * ∏ p ∈ S, padicNorm p x

theorem sprod_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x y : ℚ) :
    sprod S (x * y) = sprod S x * sprod S y := by
  unfold sprod
  rw [abs_mul, Finset.prod_congr rfl (fun p hp => by
    haveI := Fact.mk (hS p hp); exact padicNorm.mul x y), Finset.prod_mul_distrib]
  ring

theorem sprod_neg {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x : ℚ) :
    sprod S (-x) = sprod S x := by
  unfold sprod
  rw [abs_neg, Finset.prod_congr rfl (fun p hp => by
    haveI := Fact.mk (hS p hp); exact padicNorm.neg x)]

theorem sprod_one (S : Finset ℕ) : sprod S 1 = 1 := by
  simp [sprod, padicNorm.one]

theorem sprod_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime)
    (hpS : p ∈ S) : sprod S (p : ℚ) = 1 := by
  unfold sprod
  rw [← Finset.mul_prod_erase S _ hpS]
  have h1 : ∀ q ∈ S.erase p, padicNorm q (p : ℚ) = 1 := by
    intro q hq
    have hq' := hS q (Finset.mem_of_mem_erase hq)
    haveI := Fact.mk hq'
    rw [padicNorm.nat_eq_one_iff]
    intro hdvd
    exact Finset.ne_of_mem_erase hq ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hdvd)
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one]
  haveI := Fact.mk hp
  rw [padicNorm.padicNorm_p_of_prime]
  have : (0 : ℚ) < p := by exact_mod_cast hp.pos
  rw [abs_of_pos this]
  field_simp

theorem sprod_nat {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ n : ℕ, n ≠ 0 → (∀ q, q.Prime → q ∣ n → q ∈ S) → sprod S (n : ℚ) = 1 := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; simpa using sprod_one S
  | prime p hp => intro _ h; exact sprod_prime hS hp (h p hp dvd_rfl)
  | mul a b iha ihb =>
    intro hab h
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    rw [Nat.cast_mul, sprod_mul hS,
      iha ha (fun q hq hd => h q hq (dvd_mul_of_dvd_left hd b)),
      ihb hb (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd a)), mul_one]

theorem sprod_int {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : ℤ) (hz : z ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ z.natAbs → q ∈ S) : sprod S (z : ℚ) = 1 := by
  have hn := sprod_nat hS z.natAbs (Int.natAbs_ne_zero.mpr hz) h
  have e : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at hn
  rcases abs_choice (z : ℚ) with h' | h'
  · rwa [h'] at hn
  · rwa [h', sprod_neg hS] at hn

/-- **Product formula** for `S`-units of `ℚ`. -/
theorem sprod_unit {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℚ} (hx : x ≠ 0)
    (h : ∀ q, q.Prime → q ∉ S → padicNorm q x = 1) : sprod S x = 1 := by
  have key : x * x.den = x.num := Rat.mul_den_eq_num x
  have hnum : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hcop : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  have h1 : sprod S (x.num : ℚ) = 1 := by
    apply sprod_int hS _ hnum
    intro q hq hd
    by_contra hqS
    haveI := Fact.mk hq
    have hden : padicNorm q (x.den : ℚ) = 1 := by
      rw [padicNorm.nat_eq_one_iff]
      intro hd2
      have := Nat.dvd_gcd hd hd2
      rw [hcop] at this
      exact hq.not_dvd_one this
    have hnum1 : padicNorm q (x.num : ℚ) < 1 := by
      rw [padicNorm.int_lt_one_iff]
      exact Int.natCast_dvd.mpr hd
    have e2 : padicNorm q (x * x.den) = padicNorm q (x.num : ℚ) := by rw [key]
    rw [padicNorm.mul, h q hq hqS, hden] at e2
    linarith
  have h2 : sprod S (x.den : ℚ) = 1 := by
    apply sprod_nat hS _ x.den_nz
    intro q hq hd
    by_contra hqS
    haveI := Fact.mk hq
    have hnum1 : padicNorm q (x.num : ℚ) = 1 := by
      rw [padicNorm.int_eq_one_iff]
      intro hd2
      have := Nat.dvd_gcd (Int.natCast_dvd.mp hd2) hd
      rw [hcop] at this
      exact hq.not_dvd_one this
    have hden : padicNorm q (x.den : ℚ) < 1 := by
      rw [padicNorm.nat_lt_one_iff]; exact hd
    have e2 : padicNorm q (x * x.den) = padicNorm q (x.num : ℚ) := by rw [key]
    rw [padicNorm.mul, h q hq hqS, hnum1] at e2
    linarith
  have := sprod_mul hS x x.den
  rw [key, h1, h2, mul_one] at this
  exact this.symm

/-- A nonzero rational whose numerator and denominator avoid `q` is a `q`-unit. -/
theorem padicNorm_eq_one_of {q : ℕ} (hq : q.Prime) (c : ℚ) (hn : ¬ q ∣ c.num.natAbs)
    (hd : ¬ q ∣ c.den) : padicNorm q c = 1 := by
  haveI := Fact.mk hq
  have key : c * c.den = c.num := Rat.mul_den_eq_num c
  have e2 : padicNorm q (c * c.den) = padicNorm q (c.num : ℚ) := by rw [key]
  have h1 : padicNorm q (c.num : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]; exact fun h => hn (Int.natCast_dvd.mp h)
  have h2 : padicNorm q (c.den : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]; exact hd
  rw [padicNorm.mul, h1, h2, mul_one] at e2
  exact e2

/-! ## The forms omitting one coordinate -/

/-- The forms on `x ∈ ℚ^ι` giving the coordinates of `(1, x) ∈ ℚ^{Option ι}`
other than coordinate `o`, using `1 = -∑ x` (the unit equation). -/
def omitForm {ι : Type} [DecidableEq ι] (o : Option ι) : ι → ι → ℚ :=
  fun κ => if o = some κ then fun _ => -1 else Pi.single κ 1

theorem omitForm_sum {ι : Type} [Fintype ι] [DecidableEq ι] (o : Option ι) (x : ι → ℚ)
    (κ : ι) : ∑ i, omitForm o κ i * x i = if o = some κ then -∑ i, x i else x κ := by
  unfold omitForm
  split_ifs with h
  · simp
  · simp [Pi.single_apply]

theorem omitForm_indep {ι : Type} [Fintype ι] [DecidableEq ι] (o : Option ι) :
    LinearIndependent ℚ (omitForm o) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ i, ∑ κ, c κ * omitForm o κ i = 0 := by
    intro i
    have := congrFun hc i
    simpa [Finset.sum_apply] using this
  cases o with
  | none =>
    intro i
    have := hcoord i
    simpa [omitForm, Pi.single_apply] using this
  | some j =>
    have hj : c j = 0 := by
      have := hcoord j
      have e : ∀ κ, c κ * omitForm (some j) κ j = if j = κ then -c κ else 0 := by
        intro κ
        by_cases h : j = κ
        · subst h; simp [omitForm]
        · simp [omitForm, h, Pi.single_apply, Ne.symm h]
      simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      linarith
    intro i
    by_cases hij : i = j
    · subst hij; exact hj
    · have := hcoord i
      have e : ∀ κ, c κ * omitForm (some j) κ i =
          (if j = κ then -c κ else 0) + (if i = κ then c κ else 0) := by
        intro κ
        by_cases h : j = κ
        · subst h; simp [omitForm, hij]
        · by_cases h' : i = κ
          · subst h'; simp [omitForm, h]
          · simp [omitForm, h, h', Pi.single_apply, Ne.symm h']
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at this
      linarith

/-- The point `(1, x)`. -/
def extend {ι : Type} (x : ι → ℚ) : Option ι → ℚ := fun j => Option.elim j 1 x

/-- Omitting coordinate `o`: the product of the remaining coordinates times the
omitted one is the full product. -/
theorem prod_omit {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℚ)
    (hsum : 1 + ∑ i, x i = 0) (f : ℚ → ℚ) (o : Option ι) :
    (∏ κ, f (∑ i, omitForm o κ i * x i)) * f (extend x o) = ∏ j, f (extend x j) := by
  have hneg : -∑ i, x i = 1 := by linarith
  simp only [omitForm_sum, hneg, Fintype.prod_option, extend, Option.elim]
  cases o with
  | none => simp [mul_comm]
  | some j =>
    simp only [Option.some.injEq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun κ => f (x κ)) (Finset.mem_univ j)]
    simp only [if_true]
    rw [Finset.prod_congr rfl (g := fun κ => f (x κ)) (fun κ hκ => by
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hκ))])]
    ring

/-! ## The unit equation from `SubspaceHyp` -/

theorem one_le_prod_of_one_le {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  calc (1 : ℚ) = ∏ a ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ a ∈ s, f a := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem prod_le_const_pow {α : Type} [Fintype α] (f : α → ℚ) (c : ℚ)
    (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ c) : ∏ a, f a ≤ c ^ Fintype.card α := by
  calc ∏ a, f a ≤ ∏ _a : α, c := Finset.prod_le_prod₀ (fun a _ => h0 a) (fun a _ => h a)
    _ = c ^ Fintype.card α := by rw [Finset.prod_const, Finset.card_univ]

/-- **The `S`-unit equation** `1 + x₁ + ⋯ + x_k = 0`, `k ≥ 2`, from `SubspaceHyp`
(anton n-617cf7f99b §2): all solutions lie in finitely many fixed hyperplanes. -/
theorem unit_equation (hsub : SubspaceHyp) (ι : Type) [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ Λ : Finset (ι → ℚ), (∀ l ∈ Λ, l ≠ 0) ∧ ∀ x : ι → ℚ, (∀ i, x i ≠ 0) →
      (∀ i q, q.Prime → q ∉ S → padicNorm q (x i) = 1) → 1 + ∑ i, x i = 0 →
      ∃ l ∈ Λ, ∑ i, l i * x i = 0 := by
  classical
  set k := Fintype.card ι with hkdef
  have hk0 : k ≠ 0 := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  let oP : ({p // p ∈ S} → Option ι) → ℕ → Option ι :=
    fun c p => if hp : p ∈ S then c ⟨p, hp⟩ else none
  have hΛ : ∀ c : Option ι × ({p // p ∈ S} → Option ι), ∃ Λ : Finset (ι → ℚ),
      (∀ l ∈ Λ, l ≠ 0) ∧ ∀ x : ι → ℚ, (∀ κ q, q.Prime → q ∉ S → padicNorm q (x κ) ≤ 1) →
        (∏ κ, |((∑ i, omitForm c.1 κ i * x i : ℚ) : ℝ)|) *
            ∏ p ∈ S, ∏ κ, (((padicNorm p (∑ i, omitForm (oP c.2 p) κ i * x i)) : ℚ) : ℝ)
          ≤ (Hbig S x) ^ (-(k : ℝ)⁻¹) →
        ∃ l ∈ Λ, ∑ i, l i * x i = 0 := fun c =>
    hsub ι hι S hS (omitForm c.1) (fun p => omitForm (oP c.2 p)) (omitForm_indep _)
      (fun p _ => omitForm_indep _) _ (inv_pos.mpr hk)
  choose Λ hΛne hΛ using hΛ
  refine ⟨Finset.univ.biUnion Λ, ?_, ?_⟩
  · intro l hl
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hl
    exact hΛne c l hc
  intro x hx0 hxu hsum
  set y := extend x with hy
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j; cases j with
    | none => simp [hy, extend]
    | some i => simpa [hy, extend] using hx0 i
  have hyu : ∀ j, sprod S (y j) = 1 := by
    intro j
    apply sprod_unit hS (hy0 j)
    intro q hq hqS
    cases j with
    | none => simp [hy, extend, padicNorm.one]
    | some i => simpa [hy, extend] using hxu i q hq hqS
  -- choices of a largest coordinate at each place
  obtain ⟨oI, -, hoI⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|)
    Finset.univ_nonempty
  have hop : ∀ p : {p // p ∈ S}, ∃ o : Option ι, ∀ j, padicNorm p (y j) ≤ padicNorm p (y o) := by
    intro p
    obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun j => padicNorm p (y j))
      Finset.univ_nonempty
    exact ⟨o, fun j => ho j (Finset.mem_univ j)⟩
  choose op hop using hop
  have hoP : ∀ p ∈ S, ∀ j, padicNorm p (y j) ≤ padicNorm p (y (oP op p)) := by
    intro p hp j
    simp only [oP, dif_pos hp]
    exact hop ⟨p, hp⟩ j
  -- the height `P = ∏_v ‖y‖_v`
  set P : ℚ := |y oI| * ∏ p ∈ S, padicNorm p (y (oP op p)) with hP
  have hy1 : y none = 1 := rfl
  have hPI : 1 ≤ |y oI| := by
    have := hoI none (Finset.mem_univ _); rwa [hy1, abs_one] at this
  have hPp : ∀ p ∈ S, 1 ≤ padicNorm p (y (oP op p)) := by
    intro p hp
    have := hoP p hp none; rwa [hy1, padicNorm.one] at this
  have hP1 : 1 ≤ P := by
    have := one_le_prod_of_one_le S _ hPp
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ P := mul_le_mul hPI this zero_le_one (by linarith)
  have hP0 : 0 < P := by linarith
  -- the product of the forms is `1 / P`
  set A : ℚ := (∏ κ, |∑ i, omitForm oI κ i * x i|) *
      ∏ p ∈ S, ∏ κ, padicNorm p (∑ i, omitForm (oP op p) κ i * x i) with hA
  have hAP : A * P = 1 := by
    have hI := prod_omit x hsum (fun q => |q|) oI
    have hp : ∀ p ∈ S, (∏ κ, padicNorm p (∑ i, omitForm (oP op p) κ i * x i)) *
        padicNorm p (y (oP op p)) = ∏ j, padicNorm p (y j) :=
      fun p _ => prod_omit x hsum (fun q => padicNorm p q) (oP op p)
    calc A * P = ((∏ κ, |∑ i, omitForm oI κ i * x i|) * |y oI|) *
          ∏ p ∈ S, ((∏ κ, padicNorm p (∑ i, omitForm (oP op p) κ i * x i)) *
            padicNorm p (y (oP op p))) := by
          rw [hA, hP, Finset.prod_mul_distrib]; ring
      _ = (∏ j, |y j|) * ∏ p ∈ S, ∏ j, padicNorm p (y j) := by
          rw [hI, Finset.prod_congr rfl hp]
      _ = ∏ j, sprod S (y j) := by
          rw [Finset.prod_comm, ← Finset.prod_mul_distrib]; rfl
      _ = 1 := by simp [hyu]
  -- `Hbig ≤ P^k`
  set HQ : ℚ := (∏ κ, max 1 |x κ|) * ∏ p ∈ S, ∏ κ, max 1 (padicNorm p (x κ)) with hHQ
  have hHQ1 : 1 ≤ HQ := by
    have a := one_le_prod_of_one_le Finset.univ (fun κ => max 1 |x κ|)
      (fun _ _ => le_max_left _ _)
    have b := one_le_prod_of_one_le S (fun p => ∏ κ, max 1 (padicNorm p (x κ)))
      (fun p _ => one_le_prod_of_one_le _ _ (fun _ _ => le_max_left _ _))
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ HQ := mul_le_mul a b zero_le_one (by linarith)
  have hHQP : HQ ≤ P ^ k := by
    have a : ∏ κ, max 1 |x κ| ≤ |y oI| ^ k :=
      prod_le_const_pow _ _ (fun _ => le_trans zero_le_one (le_max_left _ _))
        (fun κ => max_le hPI (hoI (some κ) (Finset.mem_univ _)))
    have b : ∏ p ∈ S, ∏ κ, max 1 (padicNorm p (x κ)) ≤
        ∏ p ∈ S, (padicNorm p (y (oP op p))) ^ k :=
      Finset.prod_le_prod₀ (fun p _ => Finset.prod_nonneg
          (fun _ _ => le_trans zero_le_one (le_max_left _ _)))
        (fun p hp => prod_le_const_pow _ _ (fun _ => le_trans zero_le_one (le_max_left _ _))
          (fun κ => max_le (hPp p hp) (hoP p hp (some κ))))
    rw [hHQ, hP, mul_pow, ← Finset.prod_pow]
    exact mul_le_mul a b (Finset.prod_nonneg fun p _ =>
      Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _))
      (pow_nonneg (le_trans zero_le_one hPI) _)
  -- apply the hypothesis for the choice `(oI, op)`
  obtain ⟨l, hl, hlx⟩ := hΛ (oI, op) x (fun κ q hq hqS => (hxu κ q hq hqS).le) (by
    have eL : (∏ κ, |((∑ i, omitForm oI κ i * x i : ℚ) : ℝ)|) *
        ∏ p ∈ S, ∏ κ, (((padicNorm p (∑ i, omitForm (oP op p) κ i * x i)) : ℚ) : ℝ) =
        ((A : ℚ) : ℝ) := by
      rw [hA]; push_cast; rfl
    have eH : Hbig S x = ((HQ : ℚ) : ℝ) := by
      rw [hHQ, Hbig]; push_cast; rfl
    have hA' : A = P⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hAP
    show _ ≤ _
    rw [eL, eH, hA', Rat.cast_inv]
    have hHr : (1 : ℝ) ≤ (HQ : ℝ) := by exact_mod_cast hHQ1
    have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP0
    have hHPr : (HQ : ℝ) ≤ (P : ℝ) ^ k := by exact_mod_cast hHQP
    rw [Real.rpow_neg (by linarith)]
    apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    calc (HQ : ℝ) ^ ((k : ℝ)⁻¹) ≤ ((P : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by linarith) hHPr (inv_nonneg.mpr hk.le)
      _ = (P : ℝ) := Real.pow_rpow_inv_natCast hPr.le hk0)
  exact ⟨l, Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hl⟩, hlx⟩

/-! ## Class independence from the ratio property -/

variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem Point.val_ne_zero (e : Point G) (g : G) : e.val g ≠ 0 := by
  intro h
  have := e.mul g (-g)
  rw [add_neg_cancel, e.one, h, zero_mul] at this
  exact one_ne_zero this

theorem Point.val_neg (e : Point G) (g : G) : e.val (-g) = (e.val g)⁻¹ := by
  have := e.mul g (-g)
  rw [add_neg_cancel, e.one] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

/-- **The ratio property** (anton §2): every nonzero class eventually avoids
every fixed rational value. -/
def RatioProp (e : ℕ → Point G) (F : Filter ℕ) : Prop :=
  ∀ g : G, g ≠ 0 → ∀ c : ℚ, ∀ᶠ n in F, (e n).val g ≠ c

/-- Classes that are `S₀`-integral are `S₀`-units (apply to `-g`). -/
theorem val_unit {e : ℕ → Point G} {S₀ : Finset ℕ}
    (hu : ∀ n g q, q.Prime → q ∉ S₀ → padicNorm q ((e n).val g) ≤ 1)
    (n : ℕ) (g : G) {q : ℕ} (hq : q.Prime) (hqS : q ∉ S₀) :
    padicNorm q ((e n).val g) = 1 := by
  haveI := Fact.mk hq
  have h1 := hu n g q hq hqS
  have h2 := hu n (-g) q hq hqS
  have hm := (e n).mul g (-g)
  rw [add_neg_cancel, (e n).one] at hm
  have hp : padicNorm q ((e n).val g) * padicNorm q ((e n).val (-g)) = 1 := by
    rw [← padicNorm.mul, ← hm, padicNorm.one]
  have h0 := padicNorm.nonneg (p := q) ((e n).val g)
  have h0' := padicNorm.nonneg (p := q) ((e n).val (-g))
  apply le_antisymm h1
  by_contra hlt
  push_neg at hlt
  have : padicNorm q ((e n).val g) * padicNorm q ((e n).val (-g)) < 1 := by
    calc _ ≤ padicNorm q ((e n).val g) * 1 := mul_le_mul_of_nonneg_left h2 h0
      _ < 1 := by linarith
  linarith

/-- **§2 of anton's argument: `ClassIndep` from the ratio property**, via a shortest
relation and the `S`-unit equation (`SubspaceHyp`). The classes are assumed
`S₀`-integral at every point (for the packet setting, `S₀ = {2,3}`). -/
theorem classIndep_of_ratio (hsub : SubspaceHyp) {S₀ : Finset ℕ}
    (hS₀ : ∀ p ∈ S₀, p.Prime) {e : ℕ → Point G} {F : Filter ℕ}
    (hu : ∀ n g q, q.Prime → q ∉ S₀ → padicNorm q ((e n).val g) ≤ 1)
    (hr : RatioProp e F) : ClassIndep e F := by
  classical
  intro s
  refine Finset.strongInduction (p := fun t => ∀ μ : G → ℚ, (∃ g ∈ t, μ g ≠ 0) →
      ∀ᶠ n in F, ∑ g ∈ t, μ g * (e n).val g ≠ 0) (fun t IH => ?_) s
  intro μ hμ
  by_cases hz : ∃ g ∈ t, μ g = 0
  · obtain ⟨g, hg, hg0⟩ := hz
    have hsum : ∀ n, ∑ x ∈ t, μ x * (e n).val x = ∑ x ∈ t.erase g, μ x * (e n).val x := by
      intro n; rw [← Finset.add_sum_erase t _ hg, hg0, zero_mul, zero_add]
    obtain ⟨g', hg', hg'0⟩ := hμ
    have hmem : g' ∈ t.erase g := Finset.mem_erase.mpr ⟨fun h => hg'0 (h ▸ hg0), hg'⟩
    simpa only [hsum] using IH _ (Finset.erase_ssubset hg) μ ⟨g', hmem, hg'0⟩
  push_neg at hz
  obtain ⟨g₀, hg₀, -⟩ := hμ
  have hsplit : ∀ n, ∑ x ∈ t, μ x * (e n).val x =
      μ g₀ * (e n).val g₀ + ∑ x ∈ t.erase g₀, μ x * (e n).val x :=
    fun n => (Finset.add_sum_erase t _ hg₀).symm
  have hD : ∀ n, μ g₀ * (e n).val g₀ ≠ 0 :=
    fun n => mul_ne_zero (hz g₀ hg₀) ((e n).val_ne_zero g₀)
  rcases Nat.lt_or_ge (t.erase g₀).card 2 with hc | hc
  · -- one or two classes
    rcases Nat.lt_or_ge (t.erase g₀).card 1 with hc1 | hc1
    · have hemp : t.erase g₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      refine Eventually.of_forall fun n => ?_
      rw [hsplit n, hemp, Finset.sum_empty, add_zero]
      exact hD n
    · obtain ⟨h, hh⟩ := Finset.card_eq_one.mp (show (t.erase g₀).card = 1 by omega)
      have hhm : h ∈ t.erase g₀ := by rw [hh]; exact Finset.mem_singleton_self h
      have hne : h ≠ g₀ := Finset.ne_of_mem_erase hhm
      have hμh : μ h ≠ 0 := hz h (Finset.mem_of_mem_erase hhm)
      filter_upwards [hr (h - g₀) (sub_ne_zero.mpr hne) (-(μ g₀) / μ h)] with n hn
      intro h0
      apply hn
      rw [hsplit n, hh, Finset.sum_singleton] at h0
      have hv : (e n).val h = (e n).val (h - g₀) * (e n).val g₀ := by
        rw [← (e n).mul, sub_add_cancel]
      rw [hv] at h0
      have hv0 := (e n).val_ne_zero g₀
      have h3 : ((e n).val (h - g₀) * μ h + μ g₀) * (e n).val g₀ = 0 := by
        linear_combination h0
      have h4 := (mul_eq_zero.mp h3).resolve_right hv0
      rw [eq_div_iff hμh]
      linarith
  · -- at least three classes: the unit equation
    by_contra hfr
    rw [Filter.not_eventually] at hfr
    simp only [not_not] at hfr
    set s' := t.erase g₀ with hs'
    have hcard' : 2 ≤ Fintype.card s' := by simpa using hc
    let S : Finset ℕ := S₀ ∪ t.biUnion
      (fun g => (μ g).num.natAbs.primeFactors ∪ (μ g).den.primeFactors)
    have hS : ∀ p ∈ S, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hS₀ p h
      · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp h
        rcases Finset.mem_union.mp hg with h' | h'
        · exact Nat.prime_of_mem_primeFactors h'
        · exact Nat.prime_of_mem_primeFactors h'
    have hμu : ∀ g ∈ t, ∀ q, q.Prime → q ∉ S → padicNorm q (μ g) = 1 := by
      intro g hg q hq hqS
      apply padicNorm_eq_one_of hq
      · intro hd
        apply hqS
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
        refine Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq, hd, ?_⟩)
        exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (hz g hg))
      · intro hd
        apply hqS
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
        exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, hd, (μ g).den_nz⟩)
    have hvu : ∀ n g q, q.Prime → q ∉ S → padicNorm q ((e n).val g) = 1 :=
      fun n g q hq hqS => val_unit hu n g hq (fun h => hqS (Finset.mem_union_left _ h))
    obtain ⟨Λ, hΛne, hΛ⟩ := unit_equation hsub s' hcard' S hS
    let x : ℕ → s' → ℚ := fun n i => (μ i * (e n).val i) / (μ g₀ * (e n).val g₀)
    have hxsum : ∀ n, ∑ i : s', x n i =
        (∑ g ∈ s', μ g * (e n).val g) / (μ g₀ * (e n).val g₀) := by
      intro n
      rw [Finset.sum_div]
      exact Finset.sum_coe_sort s' (fun g => μ g * (e n).val g / (μ g₀ * (e n).val g₀))
    have hbad : ∃ᶠ n in F, ∃ l ∈ Λ, ∑ i, l i * x n i = 0 := by
      refine hfr.mono fun n hn => hΛ (x n) ?_ ?_ ?_
      · intro i
        exact div_ne_zero (mul_ne_zero (hz i (Finset.mem_of_mem_erase i.2))
          ((e n).val_ne_zero _)) (hD n)
      · intro i q hq hqS
        haveI := Fact.mk hq
        simp only [x]
        rw [padicNorm.div, padicNorm.mul, padicNorm.mul,
          hμu i (Finset.mem_of_mem_erase i.2) q hq hqS, hμu g₀ hg₀ q hq hqS,
          hvu n i q hq hqS, hvu n g₀ q hq hqS]
        norm_num
      · rw [hxsum n]
        rw [hsplit n] at hn
        have hn' : ∑ g ∈ s', μ g * (e n).val g = -(μ g₀ * (e n).val g₀) := by
          linear_combination hn
        rw [hn', neg_div, div_self (hD n)]
        ring
    obtain ⟨l, hl, hfl⟩ : ∃ l ∈ Λ, ∃ᶠ n in F, ∑ i, l i * x n i = 0 := by
      by_contra hcon
      push_neg at hcon
      have hall : ∀ᶠ n in F, ∀ l ∈ Λ, ∑ i, l i * x n i ≠ 0 :=
        (Filter.eventually_all_finset Λ).mpr fun l hl => hcon l hl
      obtain ⟨n, ⟨l, hl, h0⟩, hn⟩ := (hbad.and_eventually hall).exists
      exact hn l hl h0
    let ν : G → ℚ := fun g => if hg : g ∈ s' then l ⟨g, hg⟩ * μ g else 0
    have hνne : ∃ g ∈ s', ν g ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hΛne l hl)
      refine ⟨i, i.2, ?_⟩
      simp only [ν, dif_pos i.2]
      exact mul_ne_zero hi (hz i (Finset.mem_of_mem_erase i.2))
    have hev := IH s' (Finset.erase_ssubset hg₀) ν hνne
    obtain ⟨n, hn0, hn1⟩ := (hfl.and_eventually hev).exists
    apply hn1
    have e1 : ∑ g ∈ s', ν g * (e n).val g = ∑ i : s', l i * (μ i * (e n).val i) := by
      rw [← Finset.sum_coe_sort s']
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ν, dif_pos i.2]
      ring
    have e2 : ∑ i : s', l i * x n i =
        (∑ i : s', l i * (μ i * (e n).val i)) / (μ g₀ * (e n).val g₀) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x]
      ring
    rw [e1]
    rw [e2] at hn0
    exact (div_eq_zero_iff.mp hn0).resolve_right (hD n)

/-- The ratio property is necessary for `ClassIndep` (take `s = {g, 0}`). -/
theorem ratio_of_classIndep {e : ℕ → Point G} {F : Filter ℕ} (h : ClassIndep e F) :
    RatioProp e F := by
  intro g hg c
  have := h {g, 0} (fun x => if x = g then 1 else -c) ⟨g, by simp, by simp⟩
  filter_upwards [this] with n hn
  rw [Finset.sum_pair hg] at hn
  simp only [if_true, if_neg (Ne.symm hg), (e n).one] at hn
  intro hgc
  apply hn
  rw [hgc]; ring

/-- **Under `SubspaceHyp`, `ClassIndep` is equivalent to the ratio property.** -/
theorem classIndep_iff_ratio (hsub : SubspaceHyp) {S₀ : Finset ℕ}
    (hS₀ : ∀ p ∈ S₀, p.Prime) {e : ℕ → Point G} {F : Filter ℕ}
    (hu : ∀ n g q, q.Prime → q ∉ S₀ → padicNorm q ((e n).val g) ≤ 1) :
    ClassIndep e F ↔ RatioProp e F :=
  ⟨ratio_of_classIndep, classIndep_of_ratio hsub hS₀ hu⟩

/-! ## Classes of nonzero weight have the ratio property automatically -/

variable {A : Type}

theorem ratio_of_weight_pos {B : System A G} {e : ℕ → Point G} {L : ℕ → ℝ}
    {F : Filter ℕ} (pl : Places B e L F) (hL : Tendsto L F atTop) {g : G}
    (hw : 0 < B.w g) (c : ℚ) : ∀ᶠ n in F, (e n).val g ≠ c := by
  by_cases hc : c = 0
  · exact Eventually.of_forall fun n => hc ▸ (e n).val_ne_zero g
  have hδ : 0 < B.w g / 4 := by linarith
  filter_upwards [pl.lower g _ hδ, eventually_small_const hL c⁻¹ hδ,
    hL.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
  intro hgc
  rw [hgc] at h1
  unfold Small at h1 h2
  rw [neg_neg] at h2
  have hm : ((padicNorm 2 c : ℚ) : ℝ) * ((padicNorm 2 c⁻¹ : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_mul, ← padicNorm.mul, mul_inv_cancel₀ hc, padicNorm.one, Rat.cast_one]
  have hn1 : (0 : ℝ) ≤ ((padicNorm 2 c : ℚ) : ℝ) := by
    exact_mod_cast padicNorm.nonneg c
  have hprod : ((padicNorm 2 c : ℚ) : ℝ) * ((padicNorm 2 c⁻¹ : ℚ) : ℝ) ≤
      (2 : ℝ) ^ (-((B.w g - B.w g / 4) * L n)) * (2 : ℝ) ^ (B.w g / 4 * L n) :=
    mul_le_mul h1 h2 (by exact_mod_cast padicNorm.nonneg _) (by positivity)
  rw [← Real.rpow_add (by norm_num)] at hprod
  have hexp : -((B.w g - B.w g / 4) * L n) + B.w g / 4 * L n < 0 := by nlinarith
  have hlt : (2 : ℝ) ^ (-((B.w g - B.w g / 4) * L n) + B.w g / 4 * L n) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  linarith

/-- **Classes of nonzero weight avoid every fixed value eventually**, from `Places`. -/
theorem ratio_of_weight_ne_zero {B : System A G} {e : ℕ → Point G} {L : ℕ → ℝ}
    {F : Filter ℕ} (pl : Places B e L F) (hL : Tendsto L F atTop) {g : G}
    (hw : B.w g ≠ 0) (c : ℚ) : ∀ᶠ n in F, (e n).val g ≠ c := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hw' : 0 < B.w (-g) := by rw [map_neg]; linarith
    filter_upwards [ratio_of_weight_pos pl hL hw' c⁻¹] with n hn
    intro hgc
    apply hn
    rw [(e n).val_neg, hgc]
  · exact ratio_of_weight_pos pl hL hpos c

/-- What §1 must still provide: the ratio property for the nonzero classes of
weight zero. -/
def RatioOnKernel (B : System A G) (e : ℕ → Point G) (F : Filter ℕ) : Prop :=
  ∀ g : G, g ≠ 0 → B.w g = 0 → ∀ c : ℚ, ∀ᶠ n in F, (e n).val g ≠ c

theorem ratio_of_places {B : System A G} {e : ℕ → Point G} {L : ℕ → ℝ}
    {F : Filter ℕ} (pl : Places B e L F) (hL : Tendsto L F atTop)
    (hk : RatioOnKernel B e F) : RatioProp e F := by
  intro g hg c
  by_cases hw : B.w g = 0
  · exact hk g hg hw c
  · exact ratio_of_weight_ne_zero pl hL hw c

/-- **`ClassIndep` in the packet setting**: from `SubspaceHyp`, `Places`
(the classes are `{2,3}`-units) and the ratio property on weight-zero classes. -/
theorem classIndep_of_places (hsub : SubspaceHyp) {B : System A G} {e : ℕ → Point G}
    {L : ℕ → ℝ} {F : Filter ℕ} (pl : Places B e L F) (hL : Tendsto L F atTop)
    (hk : RatioOnKernel B e F) : ClassIndep e F := by
  refine classIndep_of_ratio hsub (S₀ := {2, 3}) ?_ ?_ (ratio_of_places pl hL hk)
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro n g q hq hqS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqS
    exact pl.sint n g q hq hqS.1 hqS.2

namespace Packet

variable (B : System A G) [Fintype A]

/-- **The packet theorem on actual shortcut orbits, with §2 discharged**: as
`Packet.repeat_of_subspace` (lean-174), with the hypothesis `ClassIndep`
replaced by the ratio property for the weight-zero classes. -/
theorem repeat_of_subspace_ratio [DecidableEq A] (hsub : SubspaceHyp) {e : ℕ → Point G}
    {L : ℕ → ℝ} {F₀ : Filter ℕ} [F₀.NeBot] (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hk : RatioOnKernel B e F₀) {H : Type} [AddCommGroup H] [LinearOrder H]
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
      ∃ K : ℕ, ∀ t : ℕ, shortcut^[t] (x n) ≤ K :=
  Packet.repeat_of_subspace B hsub pl hL (classIndep_of_places hsub pl hL hk) ρ hρ hcompat he
    p x h hh hl hz hw hX0 hc

end Packet

end PacketWindow

end
