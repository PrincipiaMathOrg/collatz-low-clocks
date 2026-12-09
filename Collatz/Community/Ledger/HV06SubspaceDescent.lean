import Mathlib
import Collatz.Community.Ledger.HV06SeparatedClockBatches

/-!
# Fixed-dimensional signed equal-slope packets for HV06
Supporting the existing task lean-0bef13f05612.
The rational Subspace Theorem is an explicit hypothesis, never an axiom.
-/ 
namespace CollatzConjecture.HV06Subspace

set_option maxHeartbeats 2000000

open Finset Filter
open scoped Topology

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def pnorm (p : ℕ) (q : ℚ) : ℝ := (padicNorm p q : ℝ)

theorem pnorm_nonneg (p : ℕ) (q : ℚ) : 0 ≤ pnorm p q := by
  unfold pnorm
  exact_mod_cast padicNorm.nonneg (p := p) q

@[simp] theorem pnorm_mul (p : ℕ) [Fact p.Prime] (a b : ℚ) :
    pnorm p (a*b) = pnorm p a * pnorm p b := by
  simp [pnorm]

theorem pnorm_pos (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    0 < pnorm p q := by
  unfold pnorm
  exact_mod_cast (lt_of_le_of_ne (padicNorm.nonneg q)
    (Ne.symm (padicNorm.ne_zero (p := p) hq)))

theorem pnorm_int_le (p : ℕ) [Fact p.Prime] (x : ℤ) : pnorm p x ≤ 1 := by
  unfold pnorm
  exact_mod_cast padicNorm.of_int (p := p) x

@[simp] theorem pnorm_pow (p : ℕ) [Fact p.Prime] (q : ℚ) (n : ℕ) :
    pnorm p (q^n) = pnorm p q ^ n := by
  induction n with
  | zero => simp [pnorm]
  | succ n ih => simp [pow_succ, ih]

noncomputable def outside (z : ℤ) : ℝ := |(z : ℝ)| * pnorm 2 z * pnorm 3 z

theorem pnorm_nat_factorization {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    pnorm p n = ((p : ℝ)^n.factorization p)⁻¹ := by
  have hv : padicValRat p (n : ℚ) = (n.factorization p : ℤ) := by
    rw [padicValRat.of_nat, Nat.factorization_def _ hp]
  unfold pnorm
  rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn : (n : ℚ) ≠ 0), hv]
  simp

theorem outside_one_le {z : ℤ} (hz : z ≠ 0) : 1 ≤ outside z := by
  let n := z.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have h2 : 2 ^ n.factorization 2 ∣ n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn).mpr le_rfl
  have h3 : 3 ^ n.factorization 3 ∣ n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn).mpr le_rfl
  have hc : Nat.Coprime (2 ^ n.factorization 2) (3 ^ n.factorization 3) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hd : 2 ^ n.factorization 2 * 3 ^ n.factorization 3 ∣ n :=
    hc.mul_dvd_of_dvd_of_dvd h2 h3
  have hle : (2:ℝ)^n.factorization 2 * 3^n.factorization 3 ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have hp (p : ℕ) : pnorm p z = pnorm p (n : ℚ) := by
    unfold pnorm
    congr 1
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hz : (z:ℚ) ≠ 0),
      padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn : (n:ℚ) ≠ 0)]
    congr 1
  rw [outside, hp 2, hp 3, pnorm_nat_factorization (by decide) hn,
    pnorm_nat_factorization (by decide) hn]
  have hab : |(z:ℝ)| = (n:ℝ) := by
    dsimp [n]
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs z, Int.cast_natCast]
  rw [hab]
  calc
    1 ≤ (n:ℝ) / ((2:ℝ)^n.factorization 2 * 3^n.factorization 3) := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa using hle
    _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]

noncomputable def value (I : Finset ℕ) (c : ℕ → ℚ) (x : ℕ → ℤ) : ℚ :=
  ∑ i ∈ I, c i * (x i : ℚ)

noncomputable def height (I : Finset ℕ) (x : ℕ → ℤ) : ℝ :=
  1 + ∑ i ∈ I, |(x i : ℝ)|

/-- Coordinate forms at infinity and 3, and the form c.x replacing the jth
coordinate at 2. The displayed quotient is valid for nonzero coordinates. -/
noncomputable def localProduct (I : Finset ℕ) (c : ℕ → ℚ)
    (j : ℕ) (x : ℕ → ℤ) : ℝ :=
  pnorm 2 (value I c x) * (∏ i ∈ I, outside (x i)) / pnorm 2 (x j)



/-- Exact three-place product of the fixed linear forms in the outside
theorem. This verifies the quotient normalization used in localProduct. -/
theorem localProduct_eq_forms (I : Finset ℕ) (c : ℕ → ℚ) (x : ℕ → ℤ)
    (j : ℕ) (hj : j ∈ I) (hx : x j ≠ 0) :
    localProduct I c j x =
      (∏ i ∈ I, |(x i:ℝ)|) * (∏ i ∈ I, pnorm 3 (x i)) *
      (pnorm 2 (value I c x) * ∏ i ∈ I.erase j, pnorm 2 (x i)) := by
  have hprod : (∏ i ∈ I, outside (x i)) =
      (∏ i ∈ I, |(x i:ℝ)|) * (∏ i ∈ I, pnorm 2 (x i)) *
        (∏ i ∈ I, pnorm 3 (x i)) := by
    simp only [outside,Finset.prod_mul_distrib]
  unfold localProduct
  rw [hprod, ← Finset.mul_prod_erase I (fun i => pnorm 2 (x i)) hj]
  have hp := (pnorm_pos 2 (by exact_mod_cast hx : (x j:ℚ) ≠ 0)).ne'
  field_simp


/-- The actual sup norm used in the published Subspace Theorem. -/
def maxHeight (I : Finset ℕ) (x : ℕ → ℤ) : ℕ :=
  I.sup (fun i => (x i).natAbs)

theorem maxHeight_pos {I : Finset ℕ} (hI : I.Nonempty) (x : ℕ → ℤ)
    (hx : ∀ i ∈ I, x i ≠ 0) : 0 < (maxHeight I x : ℝ) := by
  obtain ⟨i,hi⟩ := hI
  have hn : 0 < maxHeight I x :=
    (Int.natAbs_pos.mpr (hx i hi)).trans_le (Finset.le_sup (f:=fun i => (x i).natAbs) hi)
  exact_mod_cast hn

theorem maxHeight_le_height (I : Finset ℕ) (x : ℕ → ℤ) :
    (maxHeight I x : ℝ) ≤ height I x := by
  have hm : maxHeight I x ≤ ∑ i ∈ I, (x i).natAbs := by
    apply Finset.sup_le
    intro i hi
    exact Finset.single_le_sum (f:=fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) hi
  have hab (i : ℕ) : ((x i).natAbs:ℝ) = |(x i:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hc : (maxHeight I x:ℝ) ≤ ∑ i ∈ I, |(x i:ℝ)| := by
    have hm' : (maxHeight I x:ℝ) ≤ ((∑ i ∈ I, (x i).natAbs:ℕ):ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_sum,hab] using hm'
  dsimp [height]
  linarith


/-- Evertse, The p-adic Subspace Theorem (May 2011), Theorem 1.1,
the rational r=n instance at infinity, 2, 3, in its all-integer corollary.
The primitive theorem gives this version on dividing by the gcd, because
(g*|g|_2*|g|_3)^n >= 1. The sup norm and positive constant C are explicit.
https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf
For card I >= 2 the c_j != 0 condition makes the 2-adic forms independent.
No orbit statement or desired clock bound is assumed. -/
def RationalSubspaceInput : Prop :=
  ∀ (I : Finset ℕ), 2 ≤ I.card →
  ∀ (c : ℕ → ℚ), (∀ i ∈ I, c i ≠ 0) →
  ∀ j ∈ I, ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η →
    ∃ R : Finset (ℕ → ℚ),
      (∀ a ∈ R, ∃ i ∈ I, a i ≠ 0) ∧
      ∀ x : ℕ → ℤ, (∀ i ∈ I, x i ≠ 0) →
        localProduct I c j x ≤ C * (maxHeight I x : ℝ) ^ (-η) →
        ∃ a ∈ R, value I a x = 0

theorem eliminate_value (I : Finset ℕ) (c a : ℕ → ℚ)
    (x : ℕ → ℤ) (j : ℕ) (hj : j ∈ I) (ha : a j ≠ 0)
    (hrel : value I a x = 0) :
    value (I.erase j) (fun i => c i - c j / a j * a i) x = value I c x := by
  have hc := Finset.sum_erase_add (s := I) (f := fun i => c i * (x i : ℚ)) hj
  have ha' := Finset.sum_erase_add (s := I) (f := fun i => a i * (x i : ℚ)) hj
  unfold value at *
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he : c j / a j * (a j * (x j : ℚ)) = c j * (x j : ℚ) := by
    field_simp
  rw [← he] at hc
  rw [hrel] at ha'
  linear_combination hc - (c j / a j) * ha'

theorem value_erase_zero (I : Finset ℕ) (c : ℕ → ℚ)
    (x : ℕ → ℤ) (j : ℕ) (hj : j ∈ I) (hc : c j = 0) :
    value (I.erase j) c x = value I c x := by
  simpa [value, hc] using
    (Finset.sum_erase_add (s := I) (f := fun i => c i * (x i : ℚ)) hj)

theorem value_erase_zero_coordinate (I : Finset ℕ) (c : ℕ → ℚ)
    (x : ℕ → ℤ) (j : ℕ) (hj : j ∈ I) (hx : x j = 0) :
    value (I.erase j) c x = value I c x := by
  simpa [value, hx] using
    (Finset.sum_erase_add (s := I) (f := fun i => c i * (x i : ℚ)) hj)

theorem localProduct_singleton (j : ℕ) (c : ℕ → ℚ) (x : ℕ → ℤ)
    (hx : x j ≠ 0) :
    localProduct {j} c j x = pnorm 2 (c j) * outside (x j) := by
  simp only [localProduct, value, Finset.sum_singleton, Finset.prod_singleton, pnorm_mul]
  have hn := (pnorm_pos 2 (by exact_mod_cast hx : (x j : ℚ) ≠ 0)).ne'
  field_simp


/-- The analytic estimate before exceptional-subspace descent: every fixed
nonzero linear combination representing F has exponentially small local
product, both absolutely and relative to height. -/
def SmallLinearForms (U : Finset ℕ) (X : ℕ → ℕ → ℤ) (F : ℕ → ℚ)
    (l : Filter ℕ := atTop) : Prop :=
  ∀ I : Finset ℕ, I ⊆ U → I.Nonempty → ∀ c : ℕ → ℚ, (∀ i ∈ I, c i ≠ 0) →
    ∃ j ∈ I,
      (∀ ε : ℝ, 0 < ε →
        ∀ᶠ k in l, value I c (X k) = F k →
          localProduct I c j (X k) < ε) ∧
      ∃ η : ℝ, 0 < η ∧
        ∀ᶠ k in l, value I c (X k) = F k →
          localProduct I c j (X k) ≤ (height I (X k)) ^ (-η)

/-- Rational elimination handles every exceptional subspace, including
exactly cancelling partial sums. No nondegeneracy premise is imposed. -/
theorem eventually_ne_value (hST : RationalSubspaceInput)
    (U : Finset ℕ) (X : ℕ → ℕ → ℤ) (F : ℕ → ℚ) {l : Filter ℕ}
    (hF : ∀ k, F k ≠ 0)
    (hsmall : SmallLinearForms U X F l) (I : Finset ℕ) (hIU : I ⊆ U)
    (c : ℕ → ℚ) : ∀ᶠ k in l, value I c (X k) ≠ F k := by
  classical
  have aux : ∀ n : ℕ, ∀ I : Finset ℕ, I.card ≤ n → I ⊆ U →
      ∀ c : ℕ → ℚ, ∀ᶠ k in l, value I c (X k) ≠ F k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hIn hIU c
      by_cases he : I = ∅
      · subst I
        exact Filter.Eventually.of_forall fun k => by simpa [value] using (hF k).symm
      have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      have hzeros : ∀ᶠ k in l, ∀ j ∈ I, X k j = 0 → value I c (X k) ≠ F k := by
        apply (Filter.eventually_all_finset I).mpr
        intro j hj
        have hcard : (I.erase j).card < n :=
          (Finset.card_erase_lt_of_mem hj).trans_le hIn
        filter_upwards [ih _ hcard (I.erase j) le_rfl
          (fun i hi => hIU (Finset.mem_of_mem_erase hi)) c] with k hk
        intro hz hrep
        exact hk ((value_erase_zero_coordinate I c (X k) j hj hz).trans hrep)
      by_cases hz : ∃ j ∈ I, c j = 0
      · obtain ⟨j, hj, hc⟩ := hz
        have hcard : (I.erase j).card < n :=
          (Finset.card_erase_lt_of_mem hj).trans_le hIn
        filter_upwards [ih _ hcard (I.erase j) le_rfl
          (fun i hi => hIU (Finset.mem_of_mem_erase hi)) c] with k hk
        simpa [value_erase_zero I c (X k) j hj hc] using hk
      have hc : ∀ i ∈ I, c i ≠ 0 := by simpa only [not_exists, not_and] using hz
      obtain ⟨j, hj, hzero, η, hη, hbound⟩ := hsmall I hIU hI c hc
      by_cases hone : I.card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
        subst I
        have hja : j = a := by simpa using hj
        subst j
        have hcp := pnorm_pos 2 (hc a (by simp))
        filter_upwards [hzero _ hcp,hzeros] with k hk hkz
        intro hrep
        have hxa : X k a ≠ 0 := fun hz => hkz a (by simp) hz hrep
        have hlow : pnorm 2 (c a) ≤ localProduct {a} c a (X k) := by
          rw [localProduct_singleton a c (X k) hxa]
          nlinarith [outside_one_le hxa]
        exact (not_lt_of_ge hlow) (hk hrep)
      have htwo : 2 ≤ I.card := by
        have := Finset.card_pos.mpr hI
        omega
      obtain ⟨R, hRnz, hR⟩ := hST I htwo c hc j hj 1 (by norm_num) η hη
      have hrels : ∀ᶠ k in l, ∀ a ∈ R,
          value I a (X k) = 0 → value I c (X k) ≠ F k := by
        apply (Filter.eventually_all_finset R).mpr
        intro a ha
        obtain ⟨p, hp, hap⟩ := hRnz a ha
        have hcard : (I.erase p).card < n :=
          (Finset.card_erase_lt_of_mem hp).trans_le hIn
        filter_upwards [ih _ hcard (I.erase p) le_rfl
          (fun i hi => hIU (Finset.mem_of_mem_erase hi))
          (fun i => c i - c p / a p * a i)] with k hk
        intro hrel hrep
        apply hk
        rw [eliminate_value I c a (X k) p hp hap hrel]
        exact hrep
      filter_upwards [hbound, hrels,hzeros] with k hk hr hz
      intro hrep
      have hxn : ∀ i ∈ I, X k i ≠ 0 := fun i hi hxi => hz i hi hxi hrep
      have hsup := Real.rpow_le_rpow_of_nonpos (maxHeight_pos hI (X k) hxn)
        (maxHeight_le_height I (X k)) (neg_nonpos.mpr hη.le)
      obtain ⟨a, ha, hrel⟩ := hR (X k) hxn (by simpa using (hk hrep).trans hsup)
      exact hr a ha hrel hrep
  exact aux I.card I le_rfl hIU c


theorem outside_nonneg (z : ℤ) : 0 ≤ outside z := by
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (pnorm_nonneg 2 z)) (pnorm_nonneg 3 z)

theorem height_pos (I : Finset ℕ) (x : ℕ → ℤ) : 0 < height I x := by
  dsimp [height]
  positivity

theorem height_mono {I U : Finset ℕ} (hIU : I ⊆ U) (x : ℕ → ℤ) :
    height I x ≤ height U x := by
  unfold height
  apply add_le_add_right
  exact Finset.sum_le_sum_of_subset_of_nonneg hIU (fun _ _ _ => abs_nonneg _)

theorem prod_outside_le_exp (I : Finset ℕ) (x : ℕ → ℤ) (e : ℝ)
    (h : ∀ i ∈ I, outside (x i) ≤ Real.exp e) :
    (∏ i ∈ I, outside (x i)) ≤ Real.exp ((I.card : ℝ)*e) := by
  calc
    _ ≤ ∏ _i ∈ I, Real.exp e := Finset.prod_le_prod₀
      (fun i _ => outside_nonneg (x i)) h
    _ = _ := by rw [← Real.exp_sum]; simp

/-- Finite product estimate valid after any rational elimination. It treats
both possibilities: the initial coordinate is retained, or it is absent. -/
theorem localProduct_exp_bound (I : Finset ℕ) (c : ℕ → ℚ) (x : ℕ → ℤ)
    (F : ℚ) (j : ℕ) (hj : j ∈ I) {H E T ε δ : ℝ}
    (hH : 0 ≤ H) (hE : 0 ≤ E) (hT : (1+ε)*H ≤ T)
    (hrep : value I c x = F)
    (hF : pnorm 2 F ≤ Real.exp (-T))
    (h0 : outside (x 0) / pnorm 2 (x 0) ≤ Real.exp (H+E))
    (hother : ∀ i ∈ I, i ≠ 0 → outside (x i) ≤ Real.exp E)
    (hinv : ∀ i ∈ I, i ≠ 0 → (pnorm 2 (x i))⁻¹ ≤ Real.exp (T-δ*H+E))
    (hchoose : 0 ∈ I → j = 0) :
    localProduct I c j x ≤
      Real.exp (-(min ε δ)*H + ((I.card:ℝ)+1)*E) := by
  have hn (i : ℕ) : 0 ≤ pnorm 2 (x i) := pnorm_nonneg _ _
  have hp (A : Finset ℕ) : 0 ≤ ∏ i ∈ A, outside (x i) :=
    Finset.prod_nonneg (fun i _ => outside_nonneg (x i))
  by_cases hmem : 0 ∈ I
  · have hj0 := hchoose hmem
    subst j
    have heq : localProduct I c 0 x =
        pnorm 2 F * (outside (x 0) / pnorm 2 (x 0)) *
          ∏ i ∈ I.erase 0, outside (x i) := by
      unfold localProduct
      rw [hrep, ← Finset.mul_prod_erase I (fun i => outside (x i)) hmem]
      ring
    have hq : 0 ≤ outside (x 0) / pnorm 2 (x 0) :=
      div_nonneg (outside_nonneg _) (hn _)
    have hpr := prod_outside_le_exp (I.erase 0) x E
      (fun i hi => hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    rw [heq]
    calc
      _ ≤ Real.exp (-T) * Real.exp (H+E) *
          Real.exp (((I.erase 0).card:ℝ)*E) :=
        mul_le_mul (mul_le_mul hF h0 hq (Real.exp_pos _).le) hpr
          (hp _) (by positivity)
      _ = Real.exp (-T+(H+E)+((I.erase 0).card:ℝ)*E) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hc : ((I.erase 0).card:ℝ)+1 = I.card := by
          exact_mod_cast Finset.card_erase_add_one hmem
        have hm := mul_le_mul_of_nonneg_right (min_le_left ε δ) hH
        nlinarith
  · have hj0 : j ≠ 0 := fun h => hmem (h ▸ hj)
    have hpr := prod_outside_le_exp I x E (fun i hi => hother i hi
      (fun h => hmem (h ▸ hi)))
    unfold localProduct
    rw [hrep, div_eq_mul_inv]
    calc
      _ ≤ Real.exp (-T) * Real.exp ((I.card:ℝ)*E) *
          Real.exp (T-δ*H+E) :=
        mul_le_mul (mul_le_mul hF hpr (hp _) (by positivity)) (hinv j hj hj0)
          (inv_nonneg.mpr (hn _)) (by positivity)
      _ = Real.exp (-T+(I.card:ℝ)*E+(T-δ*H+E)) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right (min_le_right ε δ) hH
        nlinarith

/-- Exponential local-product decay is enough for the precise Subspace
Theorem threshold and also for the one-coordinate product-formula base. -/
theorem smallLinearForms_of_exp_bounds
    (U : Finset ℕ) (X : ℕ → ℕ → ℤ) (F : ℕ → ℚ)
    (H E T : ℕ → ℝ) {l : Filter ℕ} {ε δ K : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 < K)
    (hgrow : Tendsto H l atTop)
    (hEsmall : ∀ q : ℝ, 0 < q → ∀ᶠ k in l, E k ≤ q * H k)
    (hE : ∀ᶠ k in l, 0 ≤ E k)
    (hT : ∀ᶠ k in l, (1+ε)*H k ≤ T k)
    (hF : ∀ᶠ k in l, pnorm 2 (F k) ≤ Real.exp (-T k))
    (h0 : ∀ᶠ k in l, outside (X k 0) / pnorm 2 (X k 0) ≤ Real.exp (H k+E k))
    (ho : ∀ᶠ k in l, ∀ i ∈ U, i ≠ 0 → outside (X k i) ≤ Real.exp (E k))
    (hi : ∀ᶠ k in l, ∀ i ∈ U, i ≠ 0 →
      (pnorm 2 (X k i))⁻¹ ≤ Real.exp (T k-δ*H k+E k))
    (hh : ∀ᶠ k in l, height U (X k) ≤ Real.exp (K*H k)) :
    SmallLinearForms U X F l := by
  intro I hIU hI c _hc
  classical
  obtain ⟨j,hj,hchoose⟩ : ∃ j ∈ I, 0 ∈ I → j = 0 := by
    by_cases h0 : 0 ∈ I
    · exact ⟨0,h0,fun _ => rfl⟩
    · obtain ⟨j,hj⟩ := hI
      exact ⟨j,hj,fun h => (h0 h).elim⟩
  let γ := min ε δ
  have hγ : 0 < γ := lt_min hε hδ
  have hcount : 0 < (I.card:ℝ)+1 := by positivity
  have he := hEsmall (γ/(2*((I.card:ℝ)+1))) (by positivity)
  have hH : ∀ᶠ k in l, 0 ≤ H k := (tendsto_atTop.1 hgrow) 0
  have hdec : ∀ᶠ k in l, value I c (X k) = F k →
      localProduct I c j (X k) ≤ Real.exp (-(γ/2)*H k) := by
    filter_upwards [hH,hE,he,hT,hF,h0,ho,hi] with k hH hE he hT hF h0 ho hi hrep
    have hb := localProduct_exp_bound I c (X k) (F k) j hj hH hE hT hrep hF h0
      (fun i hi' => ho i (hIU hi')) (fun i hi' => hi i (hIU hi')) hchoose
    apply hb.trans (Real.exp_le_exp.mpr ?_)
    have he' : ((I.card:ℝ)+1)*E k ≤ γ/2*H k := by
      have hm := mul_le_mul_of_nonneg_left he hcount.le
      have hc : ((I.card:ℝ)+1)*(γ/(2*((I.card:ℝ)+1))*H k) = γ/2*H k := by
        field_simp
      nlinarith [hm]
    change -γ*H k + ((I.card:ℝ)+1)*E k ≤ -(γ/2)*H k
    nlinarith
  refine ⟨j,hj,?_,γ/(2*K),by positivity,?_⟩
  · intro a ha
    have ht : Tendsto (fun k => Real.exp (-(γ/2)*H k)) l (𝓝 0) := by
      have hm : Tendsto (fun k => (γ/2)*H k) l atTop :=
        hgrow.const_mul_atTop (by positivity)
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
    have hevent : ∀ᶠ k in l, Real.exp (-(γ/2)*H k) < a :=
      (tendsto_order.1 ht).2 a ha
    filter_upwards [hdec,hevent] with k hk hka hrep
    exact (hk hrep).trans_lt hka
  · filter_upwards [hdec,hh] with k hk hhk hrep
    have hpow := Real.rpow_le_rpow_of_nonpos (height_pos I (X k))
      ((height_mono hIU (X k)).trans hhk)
      (neg_nonpos.mpr (by positivity) : -(γ/(2*K)) ≤ 0)
    apply (hk hrep).trans (le_trans ?_ hpow)
    rw [← Real.exp_mul]
    apply le_of_eq
    congr 1
    field_simp


/-- A fixed-dimensional excess-clock sequence is impossible even when its
coordinates lie in exceptional subspaces or its partial sums cancel. -/
theorem no_excess_packets (hST : RationalSubspaceInput)
    (U : Finset ℕ) (X : ℕ → ℕ → ℤ) (F : ℕ → ℚ)
    (H E T : ℕ → ℝ) {l : Filter ℕ} [NeBot l] {ε δ K : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 < K)
    (hFnz : ∀ k, F k ≠ 0)
    (hrep : ∀ k, value U (fun _ => 1) (X k) = F k)
    (hgrow : Tendsto H l atTop)
    (hEsmall : ∀ q : ℝ, 0 < q → ∀ᶠ k in l, E k ≤ q * H k)
    (hE : ∀ᶠ k in l, 0 ≤ E k)
    (hT : ∀ᶠ k in l, (1+ε)*H k ≤ T k)
    (hF : ∀ᶠ k in l, pnorm 2 (F k) ≤ Real.exp (-T k))
    (h0 : ∀ᶠ k in l, outside (X k 0) / pnorm 2 (X k 0) ≤ Real.exp (H k+E k))
    (ho : ∀ᶠ k in l, ∀ i ∈ U, i ≠ 0 → outside (X k i) ≤ Real.exp (E k))
    (hi : ∀ᶠ k in l, ∀ i ∈ U, i ≠ 0 →
      (pnorm 2 (X k i))⁻¹ ≤ Real.exp (T k-δ*H k+E k))
    (hh : ∀ᶠ k in l, height U (X k) ≤ Real.exp (K*H k)) : False := by
  have hsmall := smallLinearForms_of_exp_bounds U X F H E T hε hδ hK hgrow hEsmall
    hE hT hF h0 ho hi hh
  obtain ⟨k,hk⟩ := (eventually_ne_value hST U X F hFnz hsmall U
    (Finset.Subset.refl U) (fun _ => 1)).exists
  exact hk (hrep k)


/-- Uniform sequential fixed-block conclusion. The final shared run supplies
the positive dyadic margin δ; bridge cofactors have sublinear log-size.
The conclusion is derived from the Subspace Theorem, not supplied as an input. -/
theorem eventually_clock_lt (hST : RationalSubspaceInput)
    (U : Finset ℕ) (X : ℕ → ℕ → ℤ) (F : ℕ → ℚ)
    (H E T : ℕ → ℝ) {m : Filter ℕ} {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 < K)
    (hFnz : ∀ k, F k ≠ 0)
    (hrep : ∀ k, value U (fun _ => 1) (X k) = F k)
    (hgrow : Tendsto H m atTop)
    (hEsmall : ∀ q : ℝ, 0 < q → ∀ᶠ k in m, E k ≤ q * H k)
    (hE : ∀ᶠ k in m, 0 ≤ E k)
    (hF : ∀ᶠ k in m, pnorm 2 (F k) ≤ Real.exp (-T k))
    (h0 : ∀ᶠ k in m, outside (X k 0) / pnorm 2 (X k 0) ≤ Real.exp (H k+E k))
    (ho : ∀ᶠ k in m, ∀ i ∈ U, i ≠ 0 → outside (X k i) ≤ Real.exp (E k))
    (hi : ∀ᶠ k in m, ∀ i ∈ U, i ≠ 0 →
      (pnorm 2 (X k i))⁻¹ ≤ Real.exp (T k-δ*H k+E k))
    (hh : ∀ᶠ k in m, height U (X k) ≤ Real.exp (K*H k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in m, T k < (1+ε)*H k := by
  intro ε hε
  by_contra! hb
  have hf : ∃ᶠ k in m, (1+ε)*H k ≤ T k := hb
  let l : Filter ℕ := m ⊓ 𝓟 {k | (1+ε)*H k ≤ T k}
  have : NeBot l := Filter.frequently_iff_neBot.mp hf
  have hTl : ∀ᶠ k in l, (1+ε)*H k ≤ T k :=
    Filter.Eventually.filter_mono inf_le_right (by simp)
  exact no_excess_packets hST U X F H E T hε hδ hK hFnz hrep
    (hgrow.mono_left inf_le_left)
    (fun q hq => (hEsmall q hq).filter_mono inf_le_left)
    (hE.filter_mono inf_le_left) hTl (hF.filter_mono inf_le_left)
    (h0.filter_mono inf_le_left) (ho.filter_mono inf_le_left)
    (hi.filter_mono inf_le_left) (hh.filter_mono inf_le_left)

@[simp] theorem pnorm_two_two : pnorm 2 2 = 1/2 := by
  have h : padicNorm 2 (2:ℚ) = (2:ℚ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (p:=2) (by decide : 1 < 2)
  unfold pnorm
  rw [h]
  norm_num
@[simp] theorem pnorm_three_three : pnorm 3 3 = 1/3 := by
  have h : padicNorm 3 (3:ℚ) = (3:ℚ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (p:=3) (by decide : 1 < 3)
  unfold pnorm
  rw [h]
  norm_num
@[simp] theorem pnorm_two_three : pnorm 2 3 = 1 := by
  have h : padicNorm 2 (3:ℚ) = 1 := by
    simpa only [Nat.cast_ofNat] using
      padicNorm.padicNorm_of_prime_of_ne (p:=2) (q:=3) (by decide : 2 ≠ 3)
  unfold pnorm
  rw [h]
  norm_num
@[simp] theorem pnorm_three_two : pnorm 3 2 = 1 := by
  have h : padicNorm 3 (2:ℚ) = 1 := by
    simpa only [Nat.cast_ofNat] using
      padicNorm.padicNorm_of_prime_of_ne (p:=3) (q:=2) (by decide : 3 ≠ 2)
  unfold pnorm
  rw [h]
  norm_num

theorem outside_le_abs (z : ℤ) : outside z ≤ |(z:ℝ)| := by
  calc
    outside z ≤ |(z:ℝ)| * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pnorm_int_le 2 z) (abs_nonneg _))
        (pnorm_int_le 3 z) (pnorm_nonneg 3 z) (by positivity)
    _ = _ := by ring

theorem pnorm_inv_le_abs {z : ℤ} (hz : z ≠ 0) :
    (pnorm 2 z)⁻¹ ≤ |(z:ℝ)| := by
  have hp := pnorm_pos 2 (by exact_mod_cast hz : (z:ℚ) ≠ 0)
  have hbase : 1 ≤ |(z:ℝ)| * pnorm 2 z := by
    apply (outside_one_le hz).trans
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pnorm_nonneg 2 z))
      (pnorm_int_le 3 z)
  simpa [one_div] using (div_le_iff₀ hp).mpr hbase

/-- Multiplication by a 2,3-unit leaves the outside cofactor unchanged. -/
theorem outside_monomial (a b : ℕ) (c : ℤ) :
    outside ((2:ℤ)^a*3^b*c) = outside c := by
  unfold outside
  push_cast
  simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), pnorm_mul, pnorm_pow,
    pnorm_two_two, pnorm_two_three, pnorm_three_two, pnorm_three_three, one_pow, one_mul]
  have h2 : (2:ℝ)^a*(1/2:ℝ)^a = 1 := by rw [← mul_pow]; norm_num
  have h3 : (3:ℝ)^b*(1/3:ℝ)^b = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2:ℝ)^a*(1/2:ℝ)^a)*((3:ℝ)^b*(1/3:ℝ)^b)*
        (|(c:ℝ)| * pnorm 2 c*pnorm 3 c) := by ring
    _ = _ := by rw [h2,h3]; ring

theorem pnorm_inv_monomial_le (a b : ℕ) {c : ℤ} (hc : c ≠ 0) :
    (pnorm 2 ((2:ℤ)^a*3^b*c))⁻¹ ≤ (2:ℝ)^a*|(c:ℝ)| := by
  have he : pnorm 2 ((2:ℤ)^a*3^b*c) = (1/2:ℝ)^a*pnorm 2 c := by
    push_cast
    simp
  rw [he, mul_inv_rev, ← inv_pow]
  norm_num
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (pnorm_inv_le_abs hc)
    (by positivity : 0 ≤ (2:ℝ)^a)

theorem distinguished_monomial_le (J : ℕ) {D : ℤ} (hD : D ≠ 0) :
    outside ((3:ℤ)^J*D) / pnorm 2 ((3:ℤ)^J*D) ≤ |(D:ℝ)| := by
  have he : pnorm 2 ((3:ℤ)^J*D) = pnorm 2 D := by push_cast; simp
  have hout : outside ((3:ℤ)^J*D) = outside D := by
    simpa using outside_monomial 0 J D
  rw [he,hout,outside]
  have hp := (pnorm_pos 2 (by exact_mod_cast hD : (D:ℚ) ≠ 0)).ne'
  have hdiv : |(D:ℝ)| * pnorm 2 D*pnorm 3 D / pnorm 2 D =
      |(D:ℝ)| * pnorm 3 D := by field_simp
  rw [hdiv]
  exact mul_le_of_le_one_right (abs_nonneg _) (pnorm_int_le 3 D)


theorem pnorm_inv_monomial_le_all (a b : ℕ) (c : ℤ) :
    (pnorm 2 ((2:ℤ)^a*3^b*c))⁻¹ ≤ (2:ℝ)^a*|(c:ℝ)| := by
  by_cases hc : c = 0
  · subst c
    simp [pnorm]
  · exact pnorm_inv_monomial_le a b hc

theorem distinguished_monomial_le_all (J : ℕ) (D : ℤ) :
    outside ((3:ℤ)^J*D) / pnorm 2 ((3:ℤ)^J*D) ≤ |(D:ℝ)| := by
  by_cases hD : D = 0
  · subst D
    simp [outside,pnorm]
  · exact distinguished_monomial_le J hD

theorem pow_eq_exp (p n : ℕ) (hp : 0 < p) :
    (p:ℝ)^n = Real.exp ((n:ℝ)*Real.log p) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp)]

theorem pnorm_two_scaled_le (s : ℕ) (Y : ℤ) :
    pnorm 2 ((2:ℤ)^s*Y) ≤ Real.exp (-((s:ℝ)*Real.log 2)) := by
  have he : pnorm 2 ((2:ℤ)^s*Y) = (1/2:ℝ)^s*pnorm 2 Y := by
    push_cast
    simp
  have hpe : (2:ℝ)^s = Real.exp ((s:ℝ)*Real.log 2) := by
    simpa only [Nat.cast_ofNat] using pow_eq_exp 2 s (by decide)
  rw [he, Real.exp_neg, ← hpe]
  have hpow : (1/2:ℝ)^s = ((2:ℝ)^s)⁻¹ := by rw [← inv_pow]; norm_num
  rw [hpow]
  simpa using mul_le_mul_of_nonneg_left (pnorm_int_le 2 Y)
    (by positivity : 0 ≤ ((2:ℝ)^s)⁻¹)

/-- Fully signed monomial packets, including zero padding. The equality is
the actual cleared affine difference law. Duration uses natural-log units. -/
theorem monomial_clock_bound (hST : RationalSubspaceInput)
    (U : Finset ℕ)
    (X : ℕ → ℕ → ℤ) (D Y : ℕ → ℤ) (J S : ℕ → ℕ)
    (a b : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℤ)
    (H E : ℕ → ℝ) {m : Filter ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hY : ∀ n, Y n ≠ 0)
    (hx0 : ∀ n, X n 0 = 3^(J n)*D n)
    (hxi : ∀ n, ∀ i ∈ U, i ≠ 0 → X n i = 2^(a n i)*3^(b n i)*c n i)
    (hclose : ∀ n, ∑ i ∈ U, X n i = 2^(S n)*Y n)
    (hgrow : Tendsto H m atTop)
    (hEsmall : ∀ q : ℝ, 0 < q → ∀ᶠ n in m, E n ≤ q*H n)
    (hE : ∀ᶠ n in m, 0 ≤ E n)
    (hD : ∀ᶠ n in m, |(D n:ℝ)| ≤ Real.exp (H n+E n))
    (hc : ∀ᶠ n in m, ∀ i ∈ U, i ≠ 0 → |(c n i:ℝ)| ≤ Real.exp (E n))
    (hmargin : ∀ᶠ n in m, ∀ i ∈ U, i ≠ 0 → c n i ≠ 0 →
      (a n i:ℝ)*Real.log 2 ≤ (S n:ℝ)*Real.log 2-δ*H n)
    (hheight : ∀ᶠ n in m, height U (X n) ≤ Real.exp (K*H n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in m,
      (S n:ℝ)*Real.log 2 < (1+ε)*H n := by
  let F : ℕ → ℚ := fun n => ((2:ℤ)^S n*Y n:ℤ)
  apply eventually_clock_lt hST U X F H E (fun n => (S n:ℝ)*Real.log 2) hδ hK
  · intro n
    dsimp [F]
    exact_mod_cast mul_ne_zero (by positivity : (2:ℤ)^S n ≠ 0) (hY n)
  · intro n
    dsimp [F,value]
    simp only [one_mul]
    exact_mod_cast hclose n
  · exact hgrow
  · exact hEsmall
  · exact hE
  · exact Filter.Eventually.of_forall fun n => by
      simpa only [F, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
        pnorm_two_scaled_le (S n) (Y n)
  · filter_upwards [hD] with n hDn
    rw [hx0 n]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      (distinguished_monomial_le_all (J n) (D n)).trans hDn
  · filter_upwards [hc] with n hcn i hi hi0
    rw [hxi n i hi hi0, outside_monomial]
    exact (outside_le_abs (c n i)).trans (hcn i hi hi0)
  · filter_upwards [hc,hmargin] with n hcn hmn i hi hi0
    rw [hxi n i hi hi0]
    by_cases hci : c n i = 0
    · simp [hci,pnorm, (Real.exp_pos _).le]
    calc
      _ ≤ (2:ℝ)^(a n i)*|(c n i:ℝ)| := by
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
          pnorm_inv_monomial_le_all (a n i) (b n i) (c n i)
      _ ≤ (2:ℝ)^(a n i)*Real.exp (E n) :=
        mul_le_mul_of_nonneg_left (hcn i hi hi0) (by positivity)
      _ = Real.exp ((a n i:ℝ)*Real.log 2+E n) := by
        have hpe : (2:ℝ)^(a n i) = Real.exp ((a n i:ℝ)*Real.log 2) := by
          simpa only [Nat.cast_ofNat] using pow_eq_exp 2 (a n i) (by decide)
        rw [hpe, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hmn i hi hi0 hci])
  · exact hheight


/-- Trim after the last macroscopic run. Every discarded run is short,
and the total bridge cost is retained. No limiting run decomposition is assumed. -/
theorem last_long_run {r : ℕ} (s t : Fin r → ℝ) {T E b : ℝ}
    (hb : 0 ≤ b) (htotal : T ≤ (∑ i, s i)+E)
    (htail : ∀ p, T ≤ t p + (∑ i ∈ Finset.univ.filter (fun i => p < i), s i)+E)
    (hexcess : (r:ℝ)*b+E < T) :
    ∃ p, b ≤ s p ∧ T ≤ t p+(r:ℝ)*b+E := by
  classical
  let P := Finset.univ.filter (fun i => b ≤ s i)
  have hP : P.Nonempty := by
    by_contra! hn
    have hsmall : ∀ i, s i ≤ b := by
      intro i
      by_contra! hi
      have him : i ∈ P := by simp [P,hi.le]
      simp [hn] at him
    have hsum : (∑ i, s i) ≤ (r:ℝ)*b := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsmall i)
    linarith
  let p := P.max' hP
  have hp : b ≤ s p := (Finset.mem_filter.mp (P.max'_mem hP)).2
  have hsmall : ∀ i ∈ Finset.univ.filter (fun i => p < i), s i ≤ b := by
    intro i hi
    by_contra! hh
    have him : i ∈ P := by simp [P,hh.le]
    have hip := P.le_max' i him
    have hpi := (Finset.mem_filter.mp hi).2
    exact (not_lt_of_ge hip) hpi
  have hsum : (∑ i ∈ Finset.univ.filter (fun i => p < i), s i) ≤ (r:ℝ)*b := by
    have h1 := Finset.sum_le_sum hsmall
    have hcard : ((Finset.univ.filter (fun i : Fin r => p < i)).card:ℝ) ≤ r := by
      exact_mod_cast (show (Finset.univ.filter (fun i : Fin r => p < i)).card ≤ r by
        simpa using Finset.card_filter_le (s:=Finset.univ) (p:=fun i : Fin r => p < i))
    have h1' : (∑ i ∈ Finset.univ.filter (fun i => p < i), s i) ≤
        ((Finset.univ.filter (fun i : Fin r => p < i)).card:ℝ)*b := by simpa using h1
    exact h1'.trans (mul_le_mul_of_nonneg_right hcard hb)
  exact ⟨p,hp,by linarith [htail p]⟩

/-- Fixed-run-count clock theorem with no hypothesis that the last run is
macroscopic. All prefixes end at actual shared-run boundaries. The small
bridges pay the error E; a last-long-run selection supplies the dyadic margin.
Zero coefficients and all exceptional rational subspaces are allowed. -/
theorem fixed_block_clock_bound (hST : RationalSubspaceInput)
    {r : ℕ} (hr : 0 < r) (U : Finset ℕ)
    (X : ℕ → Fin r → ℕ → ℤ) (D : ℕ → ℤ) (Y : ℕ → Fin r → ℤ)
    (J S : ℕ → Fin r → ℕ) (a b : ℕ → Fin r → ℕ → ℕ)
    (c : ℕ → Fin r → ℕ → ℤ)
    (H E T : ℕ → ℝ) (runs : ℕ → Fin r → ℝ)
    {m : Filter ℕ} {K : ℝ} (hK : 0 < K)
    (hY : ∀ n q, Y n q ≠ 0)
    (hx0 : ∀ n q, X n q 0 = 3^(J n q)*D n)
    (hxi : ∀ n q, ∀ i ∈ U, i ≠ 0 →
      X n q i = 2^(a n q i)*3^(b n q i)*c n q i)
    (hclose : ∀ n q, ∑ i ∈ U, X n q i = 2^(S n q)*Y n q)
    (hgrow : Tendsto H m atTop)
    (hEsmall : ∀ z : ℝ, 0 < z → ∀ᶠ n in m, E n ≤ z*H n)
    (hE : ∀ᶠ n in m, 0 ≤ E n)
    (hD : ∀ᶠ n in m, |(D n:ℝ)| ≤ Real.exp (H n+E n))
    (hc : ∀ᶠ n in m, ∀ q, ∀ i ∈ U, i ≠ 0 → |(c n q i:ℝ)| ≤ Real.exp (E n))
    (hmargin : ∀ᶠ n in m, ∀ q, ∀ i ∈ U, i ≠ 0 → c n q i ≠ 0 →
      (a n q i:ℝ)*Real.log 2 ≤ (S n q:ℝ)*Real.log 2-runs n q)
    (hheight : ∀ᶠ n in m, ∀ q, height U (X n q) ≤ Real.exp (K*H n))
    (htotal : ∀ᶠ n in m, T n ≤ (∑ q, runs n q)+E n)
    (htail : ∀ᶠ n in m, ∀ q, T n ≤ (S n q:ℝ)*Real.log 2+
      (∑ i ∈ Finset.univ.filter (fun i => q < i), runs n i)+E n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in m, T n < (1+ε)*H n := by
  intro ε hε
  by_contra! hf
  let l : Filter ℕ := m ⊓ 𝓟 {n | (1+ε)*H n ≤ T n}
  have : NeBot l := Filter.frequently_iff_neBot.mp hf
  have hbad : ∀ᶠ n in l, (1+ε)*H n ≤ T n :=
    Filter.Eventually.filter_mono inf_le_right (by simp)
  let τ := ε/(8*((r:ℝ)+1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτr : (r:ℝ)*τ ≤ ε/8 := by
    have he : ((r:ℝ)+1)*τ = ε/8 := by dsimp [τ]; field_simp
    nlinarith
  have hpos : ∀ᶠ n in l, 0 < H n :=
    ((hgrow.mono_left inf_le_left).eventually_gt_atTop 0)
  have heighth : ∀ᶠ n in l, E n ≤ ε/8*H n :=
    (hEsmall (ε/8) (by positivity)).filter_mono inf_le_left
  have hexists : ∀ᶠ n in l, ∃ p : Fin r,
      τ*H n ≤ runs n p ∧ T n ≤ (S n p:ℝ)*Real.log 2+(r:ℝ)*(τ*H n)+E n := by
    filter_upwards [hbad,hpos,heighth,htotal.filter_mono inf_le_left,
      htail.filter_mono inf_le_left] with n hn hp he ht htailn
    apply last_long_run (runs n) (fun p => (S n p:ℝ)*Real.log 2)
      (mul_nonneg hτ.le hp.le) ht htailn
    have hm := mul_le_mul_of_nonneg_right hτr hp.le
    nlinarith
  classical
  let p : ℕ → Fin r := fun n =>
    if h : ∃ p : Fin r, τ*H n ≤ runs n p ∧
        T n ≤ (S n p:ℝ)*Real.log 2+(r:ℝ)*(τ*H n)+E n then
      Classical.choose h else ⟨0,hr⟩
  have hp : ∀ᶠ n in l, τ*H n ≤ runs n (p n) ∧
      T n ≤ (S n (p n):ℝ)*Real.log 2+(r:ℝ)*(τ*H n)+E n := by
    filter_upwards [hexists] with n hn
    simpa only [p,dite_eq_left hn] using Classical.choose_spec hn
  have hmp : ∀ᶠ n in l, ∀ i ∈ U, i ≠ 0 → c n (p n) i ≠ 0 →
      (a n (p n) i:ℝ)*Real.log 2 ≤ (S n (p n):ℝ)*Real.log 2-τ*H n := by
    filter_upwards [hmargin.filter_mono inf_le_left,hp] with n hm hp i hi hi0 hci
    have hh := hm (p n) i hi hi0 hci
    linarith [hp.1]
  have hclock := monomial_clock_bound (m:=l) hST U (fun n => X n (p n)) D
    (fun n => Y n (p n)) (fun n => J n (p n)) (fun n => S n (p n))
    (fun n => a n (p n)) (fun n => b n (p n)) (fun n => c n (p n)) H E
    hτ hK (fun n => hY n _) (fun n => hx0 n _) (fun n => hxi n _)
    (fun n => hclose n _) (hgrow.mono_left inf_le_left)
    (fun z hz => (hEsmall z hz).filter_mono inf_le_left)
    (hE.filter_mono inf_le_left) (hD.filter_mono inf_le_left)
    ((hc.filter_mono inf_le_left).mono fun n hn => hn (p n))
    hmp ((hheight.filter_mono inf_le_left).mono fun n hn => hn (p n))
    (ε/4) (by positivity)
  obtain ⟨n,hcl,hp',hn,he,hposn⟩ := (hclock.and (hp.and (hbad.and (heighth.and hpos)))).exists
  have hm := mul_le_mul_of_nonneg_right hτr hposn.le
  nlinarith [hp'.2]


/-- Explicit finite data required from a typical actual equal-slope block.
All fields are affine equations, size estimates, or chronological accounting.
There is no Subspace-Theorem conclusion among the fields. -/
structure BlockModel (r : ℕ) (U : Finset ℕ) (K : ℝ) where
  H : ℝ
  E : ℝ
  T : ℝ
  input : ℤ
  output : Fin r → ℤ
  odds : Fin r → ℕ
  clock : Fin r → ℕ
  point : Fin r → ℕ → ℤ
  binary : Fin r → ℕ → ℕ
  ternary : Fin r → ℕ → ℕ
  coefficient : Fin r → ℕ → ℤ
  runClock : Fin r → ℝ
  output_ne : ∀ q, output q ≠ 0
  first : ∀ q, point q 0 = 3^(odds q)*input
  monomial : ∀ q, ∀ i ∈ U, i ≠ 0 →
    point q i = 2^(binary q i)*3^(ternary q i)*coefficient q i
  closes : ∀ q, ∑ i ∈ U, point q i = 2^(clock q)*output q
  error_nonneg : 0 ≤ E
  input_bound : |(input:ℝ)| ≤ Real.exp (H+E)
  coefficient_bound : ∀ q, ∀ i ∈ U, i ≠ 0 →
    |(coefficient q i:ℝ)| ≤ Real.exp E
  chronological : ∀ q, ∀ i ∈ U, i ≠ 0 → coefficient q i ≠ 0 →
    (binary q i:ℝ)*Real.log 2 ≤ (clock q:ℝ)*Real.log 2-runClock q
  height_bound : ∀ q, height U (point q) ≤ Real.exp (K*H)
  total_clock : T ≤ (∑ q, runClock q)+E
  tail_clock : ∀ q, T ≤ (clock q:ℝ)*Real.log 2+
    (∑ i ∈ Finset.univ.filter (fun i => q < i), runClock i)+E

/-- The fixed-block theorem applied to the finite structural model. -/
theorem BlockModel.clock_bound (hST : RationalSubspaceInput)
    {r : ℕ} (hr : 0 < r) {U : Finset ℕ} {K : ℝ} (hK : 0 < K)
    (P : ℕ → BlockModel r U K) {m : Filter ℕ}
    (hgrow : Tendsto (fun n => (P n).H) m atTop)
    (hsmall : ∀ z : ℝ, 0 < z →
      ∀ᶠ n in m, (P n).E ≤ z*(P n).H) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in m, (P n).T < (1+ε)*(P n).H := by
  apply fixed_block_clock_bound (m:=m) hST hr U
    (fun n => (P n).point) (fun n => (P n).input) (fun n => (P n).output)
    (fun n => (P n).odds) (fun n => (P n).clock)
    (fun n => (P n).binary) (fun n => (P n).ternary) (fun n => (P n).coefficient)
    (fun n => (P n).H) (fun n => (P n).E) (fun n => (P n).T)
    (fun n => (P n).runClock) hK
  · exact fun n => (P n).output_ne
  · exact fun n => (P n).first
  · exact fun n => (P n).monomial
  · exact fun n => (P n).closes
  · exact hgrow
  · exact hsmall
  · exact Filter.Eventually.of_forall fun n => (P n).error_nonneg
  · exact Filter.Eventually.of_forall fun n => (P n).input_bound
  · exact Filter.Eventually.of_forall fun n => (P n).coefficient_bound
  · exact Filter.Eventually.of_forall fun n => (P n).chronological
  · exact Filter.Eventually.of_forall fun n => (P n).height_bound
  · exact Filter.Eventually.of_forall fun n => (P n).total_clock
  · exact Filter.Eventually.of_forall fun n => (P n).tail_clock

/-- Typical parity drift converts the derived clock estimate to a uniform
retention fraction. This does not assume the desired clock estimate. -/
theorem BlockModel.retention (hST : RationalSubspaceInput)
    {r : ℕ} (hr : 0 < r) {U : Finset ℕ} {K : ℝ} (hK : 0 < K)
    (P : ℕ → BlockModel r U K) (finalHeight : ℕ → ℝ) {m : Filter ℕ}
    (hgrow : Tendsto (fun n => (P n).H) m atTop)
    (hsmall : ∀ z : ℝ, 0 < z →
      ∀ᶠ n in m, (P n).E ≤ z*(P n).H)
    (hdrop : ∀ᶠ n in m,
      (P n).H-(24/100:ℝ)*(P n).T-(P n).E ≤ finalHeight n) :
    ∀ᶠ n in m, (7/10:ℝ)*(P n).H ≤ finalHeight n := by
  have hc := BlockModel.clock_bound hST hr hK P hgrow hsmall (1/5) (by norm_num)
  filter_upwards [hc,hsmall (1/100) (by norm_num),hdrop,
    hgrow.eventually_ge_atTop 0] with n hn he hd hp
  linarith


/-- Valid groups of at most q consecutive runs, including the empty group. -/
def GroupIndex (n q : ℕ) :=
  {ij : ℕ × ℕ // ij.1 ≤ ij.2 ∧ ij.2 ≤ n ∧ ij.2 ≤ ij.1+q}

/-- An explicit typicality interface for the equal-slope class. Models contain
only the raw signed packets and estimates defined above. Constructing this
interface for actual first-hit paths is a separate parent typicality input. -/
structure TypicalFrame where
  count : ℕ → ℕ
  budget : ℕ → ℕ → ℝ
  lower : ℕ → ℝ
  error : ℕ → ℕ → ℝ
  coordinates : ℕ → Finset ℕ
  K : ℕ → ℝ
  K_pos : ∀ q, 0 < K q
  model : ∀ q n, GroupIndex (count n) q →
    BlockModel q (coordinates q) (K q)
  model_height : ∀ q n g, (model q n g).H = budget n g.val.1
  model_error : ∀ q n g, (model q n g).E ≤ error q n
  drift : ∀ q n g, (model q n g).H-(24/100:ℝ)*(model q n g).T-
    (model q n g).E ≤ budget n g.val.2
  lower_bound : ∀ n i, i ≤ count n → lower n ≤ budget n i
  lower_grows : Tendsto lower atTop atTop
  error_sublinear : ∀ q, ∀ z : ℝ, 0 < z →
    ∀ᶠ n in atTop, error q n ≤ z*lower n

/-- The uniform retention estimate follows from packet estimates for ALL
possible groups. A violating group may depend arbitrarily on the source. -/
theorem TypicalFrame.retains (hST : RationalSubspaceInput) (F : TypicalFrame)
    (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n in atTop, EqualSlopeBatch.Retains q (F.count n) (7/10) (F.budget n) := by
  classical
  let bad : ℕ → Prop := fun n => ∃ g : GroupIndex (F.count n) q,
    F.budget n g.val.2 < (7/10:ℝ)*F.budget n g.val.1
  have hiff (n : ℕ) : ¬ EqualSlopeBatch.Retains q (F.count n) (7/10) (F.budget n) ↔ bad n := by
    simp only [EqualSlopeBatch.Retains, not_forall, not_le]
    constructor
    · rintro ⟨i,j,hij,hjn,hjq,h⟩
      exact ⟨⟨(i,j),hij,hjn,hjq⟩,h⟩
    · rintro ⟨g,h⟩
      exact ⟨g.val.1,g.val.2,g.property.1,g.property.2.1,g.property.2.2,h⟩
  by_contra! hf
  have hb : ∃ᶠ n in atTop, bad n := hf.mono (fun n h => (hiff n).mp h)
  let l : Filter ℕ := atTop ⊓ 𝓟 {n | bad n}
  have : NeBot l := Filter.frequently_iff_neBot.mp hb
  let g : (n : ℕ) → GroupIndex (F.count n) q := fun n =>
    if h : bad n then Classical.choose h else ⟨(0,0),by simp⟩
  let P : ℕ → BlockModel q (F.coordinates q) (F.K q) := fun n => F.model q n (g n)
  have hbelow (n : ℕ) : F.lower n ≤ (P n).H := by
    rw [show (P n).H = F.budget n (g n).val.1 from F.model_height q n (g n)]
    exact F.lower_bound n _ ((g n).property.1.trans (g n).property.2.1)
  have hgrow : Tendsto (fun n => (P n).H) l atTop := by
    apply tendsto_atTop_mono hbelow
    exact F.lower_grows.mono_left inf_le_left
  have hsmall : ∀ z : ℝ, 0 < z → ∀ᶠ n in l, (P n).E ≤ z*(P n).H := by
    intro z hz
    filter_upwards [(F.error_sublinear q z hz).filter_mono inf_le_left] with n hn
    exact (F.model_error q n (g n)).trans
      (hn.trans (mul_le_mul_of_nonneg_left (hbelow n) hz.le))
  have hret := BlockModel.retention hST hq (F.K_pos q) P
    (fun n => F.budget n (g n).val.2) hgrow hsmall
    (Filter.Eventually.of_forall fun n => F.drift q n (g n))
  have hbad : ∀ᶠ n in l,
      F.budget n (g n).val.2 < (7/10:ℝ)*(P n).H := by
    have hb' : ∀ᶠ n in l, bad n :=
      Filter.Eventually.filter_mono inf_le_right (by simp)
    filter_upwards [hb'] with n hn
    have hc := Classical.choose_spec hn
    rw [show (P n).H = F.budget n (g n).val.1 from F.model_height q n (g n)]
    simpa [g,hn] using hc
  obtain ⟨n,hr,hb⟩ := (hret.and hbad).exists
  exact (not_lt_of_ge hr) hb

/-- Complete grouping consequence for the explicit typicality interface:
crossing to a subpower terminal budget requires more than A log L runs,
for EVERY fixed A. The only Diophantine assumption is hST. -/
theorem TypicalFrame.superlogarithmic (hST : RationalSubspaceInput) (F : TypicalFrame)
    {L : ℕ → ℝ} {A α : ℝ} (hA : 0 < A) (hα : α < 1)
    (hgrow : Tendsto (fun n => Real.log (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hstart : ∀ᶠ n in atTop, L n ≤ F.budget n 0)
    (hend : ∀ᶠ n in atTop, F.budget n (F.count n) ≤ A*(L n)^α) :
    ∀ C : ℝ, ∀ᶠ n in atTop, C*Real.log (L n) < (F.count n:ℝ) := by
  apply EqualSlopeBatch.superlog_run_count (r:=7/10) (by norm_num) (by norm_num)
    hα hA hgrow hL hstart hend
  exact F.retains hST

/-- No typical sequence in this model can obey an O(log L) run budget.
This is a conditional exclusion of the entire modeled class, not a new
unconditional no-divergence statement. -/
theorem TypicalFrame.no_logarithmic_run_budget (hST : RationalSubspaceInput)
    (F : TypicalFrame) {L : ℕ → ℝ} {A α C : ℝ}
    (hA : 0 < A) (hα : α < 1)
    (hgrow : Tendsto (fun n => Real.log (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hstart : ∀ᶠ n in atTop, L n ≤ F.budget n 0)
    (hend : ∀ᶠ n in atTop, F.budget n (F.count n) ≤ A*(L n)^α)
    (hcount : ∀ᶠ n in atTop, (F.count n:ℝ) ≤ C*Real.log (L n)) : False := by
  have hlarge := F.superlogarithmic hST hA hα hgrow hL hstart hend C
  obtain ⟨n,hn,hc⟩ := (hlarge.and hcount).exists
  exact (not_lt_of_ge hc) hn


/-- Independence of the dyadic forms after every elimination step.
The other local places use the coordinate basis itself. -/
theorem replacement_forms_kernel (I : Finset ℕ) (c v : ℕ → ℚ)
    (j : ℕ) (hj : j ∈ I) (hcj : c j ≠ 0)
    (hsum : ∑ i ∈ I, c i*v i = 0)
    (hrest : ∀ i ∈ I.erase j, v i = 0) : ∀ i ∈ I, v i = 0 := by
  classical
  have he := Finset.sum_erase_add (s:=I) (f:=fun i => c i*v i) hj
  have hr : (∑ i ∈ I.erase j, c i*v i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hrest i hi,mul_zero])
  rw [hr,zero_add,hsum] at he
  have hvj : v j = 0 := (mul_eq_zero.mp he).resolve_left hcj
  intro i hi
  by_cases hij : i = j
  · simpa [hij] using hvj
  · exact hrest i (Finset.mem_erase.mpr ⟨hij,hi⟩)

/-- Elementary signed intercept estimate at every clock, including zero.
The imported stronger bound 6^u is used for nonempty bridges. -/
theorem bridge_intercept_bound (u v : List ℕ) (hs : u.sum = v.sum)
    (hj : u.length = v.length) (hlen : u.length ≤ u.sum) :
    |(wordNumerator u:ℤ)-wordNumerator v| ≤ (u.sum:ℤ)*6^u.sum := by
  by_cases hz : u.sum = 0
  · have hu : u = [] := by
      cases u with
      | nil => rfl
      | cons a w => simp only [List.length_cons] at hlen; omega
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons a w => simp [hu] at hj
    simp [hu,hv,wordNumerator]
  · have h1 : (1:ℤ) ≤ u.sum := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hb := EqualSlopeDefect.signed_defect_le_six_pow u v hs hj hlen
    have hp : (0:ℤ) ≤ 6^u.sum := by positivity
    nlinarith


/-- The still-explicit parent typicality input. Every cofinal sequence of
purported typical source pairs must supply the raw packet model, its actual
initial/terminal horizon estimates, and its logarithmic run budget.
No clock bound, retention estimate or mass conclusion is a field. -/
def TypicalityInput (Good : ℕ → (ℕ × ℕ) → Prop) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ e : ℕ → (ℕ × ℕ), (∀ n, Good (φ n) (e n)) →
    ∃ (F : TypicalFrame) (L : ℕ → ℝ) (A C : ℝ),
      0 < A ∧
      Tendsto (fun n => Real.log (L n)) atTop atTop ∧
      (∀ᶠ n in atTop, 0 < L n) ∧
      (∀ᶠ n in atTop, L n ≤ F.budget n 0) ∧
      (∀ᶠ n in atTop, F.budget n (F.count n) ≤ A*(L n)^(4/5:ℝ)) ∧
      (∀ᶠ n in atTop, (F.count n:ℝ) ≤ C*Real.log (L n))

/-- Conditional exclusion of ALL pairs in the modeled typical class at
large cutoffs. This is stronger than excluding only one fixed sequence. -/
theorem eventually_no_typical_pairs (hST : RationalSubspaceInput)
    (Good : ℕ → (ℕ × ℕ) → Prop) (htyp : TypicalityInput Good) :
    ∀ᶠ N in atTop, ∀ e, ¬ Good N e := by
  classical
  by_contra! hf
  obtain ⟨φ,hφ,hgood⟩ := Filter.extraction_of_frequently_atTop hf
  choose e he using hgood
  obtain ⟨F,L,A,C,hA,hlog,hL,hs,he,hc⟩ := htyp φ hφ e he
  exact F.no_logarithmic_run_budget hST hA (by norm_num) hlog hL hs he hc

noncomputable def exceptionalMass (Good : ℕ → (ℕ × ℕ) → Prop)
    (pairs : ℕ → Finset (ℕ × ℕ)) (ρ : ℕ → (ℕ × ℕ) → ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ e ∈ (pairs N).filter (fun e => ¬Good N e), ρ N e

/-- Physical capacity consequence. The parent must provide its actual
typicality model and prove the exceptional mass vanishes using its literal
marginal bounds. No such mass estimate is silently imported here. -/
theorem capacity_vanishes (hST : RationalSubspaceInput)
    (Good : ℕ → (ℕ × ℕ) → Prop) (htyp : TypicalityInput Good)
    (pairs : ℕ → Finset (ℕ × ℕ)) (ρ : ℕ → (ℕ × ℕ) → ℝ)
    (hbad : Tendsto (exceptionalMass Good pairs ρ) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ e ∈ pairs N, ρ N e) atTop (𝓝 0) := by
  classical
  apply hbad.congr'
  filter_upwards [eventually_no_typical_pairs hST Good htyp] with N hN
  have heq : (pairs N).filter (fun e => ¬Good N e) = pairs N :=
    Finset.filter_eq_self.mpr (fun e _ => hN e)
  unfold exceptionalMass
  rw [heq]

end CollatzConjecture.HV06Subspace
