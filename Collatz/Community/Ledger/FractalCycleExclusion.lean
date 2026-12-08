import Mathlib
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Collatz.Community.Ledger.CycleRankPolynomial
import Collatz.Community.Ledger.JointResultantQuantitative
import Collatz.Ledger.CycleComparison

/-!
# Actual infinite fractal-family exclusion on the cycle branch

Every word, canonical rank profile, trinomial factor and numerical cost is derived.
No integer Collatz cycle can have one of these profiles in the proved shape window.
The two universal Collatz obligations are unchanged.
-/


/-! Component: ElementaryCycleShapes -/

/-!
# Elementary positive coprime approximants and near-critical cycle shapes

No lower bound for linear forms in logarithms is assumed. A Farey companion
turns a lower reduced Dirichlet approximant into an upper one.
-/

namespace CollatzConjecture.ElementaryCycleShapes

theorem irrational_log_three_div_log_two :
    Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨r, hr⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hrpos : (0 : ℝ) < r := by rw [hr]; exact div_pos h3 h2
  have hrposQ : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrposQ
  let p := r.num.toNat
  have hp : 0 < p := by dsimp [p]; omega
  have hpcast : (p : ℝ) = (r.num : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum.le)
  have hc : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num r
  rw [hr, ← hpcast] at hc
  have he : (r.den : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2 := by
    field_simp [h2.ne'] at hc
    nlinarith
  have hpow : (3 : ℝ) ^ r.den = (2 : ℝ) ^ p := by
    have h := congrArg Real.exp he
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  have hpowN : (3 : ℕ) ^ r.den = (2 : ℕ) ^ p := by exact_mod_cast hpow
  have hmod := congrArg (fun n : ℕ => n % 2) hpowN
  simp [Nat.pow_mod, hp.ne'] at hmod

/-- A positive Farey companion, with determinant one and smaller denominator. -/
theorem exists_positive_companion (q p : ℕ) (hq : 2 ≤ q)
    (hcop : Nat.Coprime q p) :
    ∃ a b : ℕ, 0 < a ∧ a < q ∧ q * b = p * a + 1 := by
  obtain ⟨a, haq, ha⟩ := Nat.exists_mul_mod_eq_of_coprime (q - 1) hcop.symm (by omega)
  have hmod : p * a % q = q - 1 := by
    simpa only [Nat.mod_eq_of_lt (by omega : q - 1 < q)] using ha
  have ha0 : 0 < a := by
    by_contra! hz
    have he : a = 0 := by omega
    simp [he] at hmod
    omega
  have hdiv : q ∣ p * a + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    have he : q - 1 + 1 = q := by omega
    rw [he, Nat.mod_self]
  obtain ⟨b, hb⟩ := hdiv
  exact ⟨a, b, ha0, haq, hb.symm⟩

/-- Good reduced approximants have arbitrarily large denominators. -/
theorem exists_good_rat_large_den (x : ℝ) (hx : Irrational x)
    (hx1 : 1 < x) (hx2 : x < 2) (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ |x - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
  classical
  let bad : Finset ℚ := ((Finset.range (3 * N + 1)).product (Finset.range (N + 1))).image
    (fun ab : ℕ × ℕ => (ab.1 : ℚ) / ab.2)
  obtain ⟨r, hr, hnot⟩ :=
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx).exists_notMem_finset bad
  refine ⟨r, ?_, hr⟩
  by_contra! hn
  have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsmall : 1 / (r.den : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have herr : |x - (r : ℝ)| < 1 := hr.trans_le hsmall
  have hrpos : (0 : ℝ) < r := by have h := (abs_lt.mp herr).2; linarith
  have hrlt : (r : ℝ) < 3 := by have h := (abs_lt.mp herr).1; linarith
  have hrposQ : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrposQ
  let p := r.num.toNat
  have hpcast : (p : ℝ) = (r.num : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum.le)
  have hmul : (r : ℝ) * r.den = (r.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num r
  have hnR : (r.den : ℝ) ≤ N := by exact_mod_cast hn
  have hpbound : p ≤ 3 * N := by
    have hmulLt := mul_lt_mul_of_pos_right hrlt hdpos
    have hpR : (p : ℝ) ≤ 3 * N := by rw [hpcast]; nlinarith
    exact_mod_cast hpR
  have heq : (p : ℚ) / r.den = r := by
    have hpQ : (p : ℚ) = (r.num : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum.le)
    rw [hpQ]
    exact r.num_div_den
  apply hnot
  apply Finset.mem_image.mpr
  refine ⟨(p, r.den), Finset.mem_product.mpr ⟨?_, ?_⟩, heq⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_range.mpr (by omega)


/-- Positive upper coprime approximants with arbitrarily small linear error. -/
theorem exists_upper_approx_small (x : ℝ) (hx : Irrational x)
    (hx1 : 1 < x) (hx2 : x < 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ p q : ℕ, 0 < q ∧ Nat.Coprime q p ∧
      0 < (p : ℝ) - q * x ∧ (p : ℝ) - q * x < 1 / q ∧
      (p : ℝ) - q * x < ε := by
  let N : ℕ := max 2 ⌈1 / ε⌉₊
  obtain ⟨r, hn, herr⟩ := exists_good_rat_large_den x hx hx1 hx2 N
  let n := r.den
  have hn2 : 2 < n := by have := le_max_left 2 ⌈1 / ε⌉₊; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : 1 / ε ≤ (N : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
  have hneps : 1 / (n : ℝ) < ε := by
    have hlarge : 1 / ε < (n : ℝ) := hN.trans_lt (by exact_mod_cast hn)
    apply (div_lt_iff₀ hnR).mpr
    have := (div_lt_iff₀ hε).mp hlarge
    nlinarith
  have hsmall : 1 / (n : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hrpos : (0 : ℝ) < r := by
    have h := (abs_lt.mp (herr.trans_le hsmall)).2
    linarith
  have hrposQ : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrposQ
  let p := r.num.toNat
  have hpcast : (p : ℝ) = (r.num : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum.le)
  have hcast : (r : ℝ) * (n : ℝ) = (p : ℝ) := by
    rw [hpcast]
    exact_mod_cast Rat.mul_den_eq_num r
  have habs : r.num.toNat = r.num.natAbs := by
    exact_mod_cast ((Int.natCast_toNat_eq_self.mpr hnum.le).trans
      (Int.natAbs_of_nonneg hnum.le).symm)
  have hcop : Nat.Coprime n p := by
    simpa only [n, p, habs] using r.reduced.symm
  let δ : ℝ := (p : ℝ) - n * x
  have herrδ : |δ| < 1 / (n : ℝ) := by
    calc
      |δ| = |((r : ℝ) - x) * n| := by
        dsimp [δ]
        rw [sub_mul, hcast, mul_comm x (n : ℝ)]
      _ = |x - (r : ℝ)| * n := by rw [abs_mul, abs_sub_comm, abs_of_pos hnR]
      _ < (1 / (n : ℝ) ^ 2) * n := mul_lt_mul_of_pos_right herr hnR
      _ = _ := by field_simp
  have hδne : δ ≠ 0 := by
    intro he
    apply hx.ne_rat r
    apply mul_right_cancel₀ hnR.ne'
    dsimp [δ] at he
    nlinarith [hcast]
  rcases lt_or_gt_of_ne hδne with hδ | hδ
  · obtain ⟨a, b, ha, haq, he⟩ := exists_positive_companion n p (by omega) hcop
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have haqR : (a : ℝ) < n := by exact_mod_cast haq
    have heR : (n : ℝ) * b = (p : ℝ) * a + 1 := by exact_mod_cast he
    let δ' : ℝ := (b : ℝ) - a * x
    have hrel : (n : ℝ) * δ' = (a : ℝ) * δ + 1 := by
      dsimp [δ', δ]
      nlinarith [heR]
    have hlow : -(1 : ℝ) < (n : ℝ) * δ := by
      have h := (abs_lt.mp herrδ).1
      have hm := mul_lt_mul_of_pos_left h hnR
      field_simp at hm
      linarith
    have hscale : (n : ℝ) * δ < (a : ℝ) * δ :=
      mul_lt_mul_of_neg_right haqR hδ
    have hdpos : 0 < δ' := by nlinarith [hrel]
    have hdupper : δ' < 1 / (n : ℝ) := by
      apply (lt_div_iff₀ hnR).mpr
      have hh := mul_neg_of_pos_of_neg haR hδ
      nlinarith [hrel]
    have habcop : Nat.Coprime a b := by
      have hd1 : Nat.gcd a b ∣ n * b :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) n
      have hd2 : Nat.gcd a b ∣ p * a :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) p
      rw [he] at hd1
      exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd2).mpr hd1)
    refine ⟨b, a, ha, habcop, hdpos, ?_, hdupper.trans hneps⟩
    exact hdupper.trans (one_div_lt_one_div_of_lt haR haqR)
  · exact ⟨p, n, by omega, hcop, hδ, (abs_lt.mp herrδ).2,
      ((abs_lt.mp herrδ).2).trans hneps⟩

/-- Positive upper reduced approximants exist above every denominator cutoff. -/
theorem exists_upper_approx_large (x : ℝ) (hx : Irrational x)
    (hx1 : 1 < x) (hx2 : x < 2) (B : ℕ) :
    ∃ p q : ℕ, B < q ∧ Nat.Coprime q p ∧
      0 < (p : ℝ) - q * x ∧ (p : ℝ) - q * x < 1 / q := by
  let gap : Fin (B + 1) → ℝ := fun i =>
    (⌊((i.val + 1 : ℕ) : ℝ) * x⌋ : ℝ) + 1 -
      ((i.val + 1 : ℕ) : ℝ) * x
  obtain ⟨i₀, hmin⟩ := Finite.exists_min gap
  have hgap : 0 < gap i₀ := by
    have h := Int.lt_floor_add_one (((i₀.val + 1 : ℕ) : ℝ) * x)
    dsimp [gap]
    linarith
  obtain ⟨p, q, hq, hcop, hpos, hupper, hsmall⟩ :=
    exists_upper_approx_small x hx hx1 hx2 (gap i₀) hgap
  refine ⟨p, q, ?_, hcop, hpos, hupper⟩
  by_contra! hqB
  let i : Fin (B + 1) := ⟨q - 1, by omega⟩
  have hi : i.val + 1 = q := by dsimp [i]; omega
  have hp : (q : ℝ) * x < p := by linarith
  have hf : ⌊(q : ℝ) * x⌋ < (p : ℤ) := Int.floor_lt.mpr hp
  have hf' : (⌊(q : ℝ) * x⌋ : ℝ) + 1 ≤ (p : ℝ) := by
    exact_mod_cast (show ⌊(q : ℝ) * x⌋ + 1 ≤ (p : ℤ) by omega)
  have hg : gap i ≤ (p : ℝ) - q * x := by
    dsimp only [gap]
    rw [hi]
    linarith
  exact (not_lt_of_ge ((hmin i).trans hg)) hsmall

/-- The one-sided logarithmic shape supply used by the cycle consumers. -/
theorem exists_upper_cycle_shape (B : ℕ) :
    ∃ s k : ℕ, B < k ∧ Nat.Coprime k s ∧
      0 < (s : ℝ) * Real.log 2 - k * Real.log 3 ∧
      (s : ℝ) * Real.log 2 - k * Real.log 3 < Real.log 2 / k := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h32 : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    simpa using h
  have hx1 : 1 < Real.log 3 / Real.log 2 := (lt_div_iff₀ h2).mpr (by linarith)
  have hx2 : Real.log 3 / Real.log 2 < 2 := (div_lt_iff₀ h2).mpr h32
  obtain ⟨s, k, hk, hcop, hp, he⟩ :=
    exists_upper_approx_large _ irrational_log_three_div_log_two hx1 hx2 B
  have hscale : ((s : ℝ) - k * (Real.log 3 / Real.log 2)) * Real.log 2 =
      (s : ℝ) * Real.log 2 - k * Real.log 3 := by field_simp
  refine ⟨s, k, hk, hcop, ?_, ?_⟩
  · nlinarith [mul_pos hp h2]
  · have h := mul_lt_mul_of_pos_right he h2
    rw [hscale] at h
    simpa only [one_div, mul_comm, div_eq_mul_inv, mul_one] using h

end CollatzConjecture.ElementaryCycleShapes


/-! Component: NearCriticalCycleShapes -/

/-!
# Unbounded odd coprime shapes with a fixed small positive logarithmic defect

A unimodular companion preserves coprimality while a parity-adjusted
coefficient puts the defect into [1/64,1/32]. No logarithmic lower bound,
prime equidistribution or continued-fraction parity assumption is used.
-/

namespace CollatzConjecture.NearCriticalCycleShapes

open ElementaryCycleShapes

private theorem coprime_combination (q p a b t : ℕ) (he : q * b = p * a + 1) :
    Nat.Coprime (t * q + a) (t * p + b) := by
  let d := Nat.gcd (t * q + a) (t * p + b)
  have hd1 : d ∣ q * (t * p + b) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) q
  have hd2 : d ∣ p * (t * q + a) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p
  have hdet : q * (t * p + b) = p * (t * q + a) + 1 := by nlinarith [he]
  rw [hdet] at hd1
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd2).mpr hd1)

private theorem odd_combination (q p a b n : ℕ) (he : q * b = p * a + 1) :
    Odd ((2 * n + (a + 1) % 2) * q + a) := by
  rw [Nat.odd_iff]
  have hqcases : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hacases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hqcases with hq | hq
  · have ha : a % 2 = 1 := by
      rcases hacases with ha | ha
      · have h := congrArg (fun m : ℕ => m % 2) he
        simp [Nat.add_mod, Nat.mul_mod, hq, ha] at h
      · exact ha
    simp [Nat.add_mod, Nat.mul_mod, hq, ha]
  · rcases hacases with ha | ha <;>
      simp [Nat.add_mod, Nat.mul_mod, hq, ha]

/-- The actual odd coprime shape supply in a small fixed positive defect window. -/
theorem exists_odd_small_defect_shape (B : ℕ) :
    ∃ k s : ℕ, B < k ∧ Odd k ∧ Nat.Coprime k s ∧
      (1 / 64 : ℝ) ≤ (s : ℝ) * Real.log 2 - k * Real.log 3 ∧
      (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ (1 / 32 : ℝ) := by
  obtain ⟨p, q, hq, hcop, hdpos, hdupper⟩ :=
    exists_upper_cycle_shape (max B 1024)
  have hqB : B < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hqbig : 1024 < q := lt_of_le_of_lt (le_max_right _ _) hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  let δ : ℝ := (p : ℝ) * Real.log 2 - q * Real.log 3
  have hd : 0 < δ := hdpos
  have hdq : δ < 1 / (q : ℝ) := by
    apply hdupper.trans_le
    exact (div_le_div_iff_of_pos_right hqR).mpr hlog2le
  obtain ⟨a, b, ha, haq, he⟩ :=
    exists_positive_companion q p (by omega) hcop
  let c : ℝ := (b : ℝ) * Real.log 2 - a * Real.log 3
  have hc_rel : (q : ℝ) * c = (a : ℝ) * δ + Real.log 2 := by
    have heR : (q : ℝ) * b = (p : ℝ) * a + 1 := by exact_mod_cast he
    dsimp [c, δ]
    nlinarith [heR]
  have hcpos : 0 < c := by
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hd.le
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hqR.le hn
    nlinarith [hc_rel]
  have hcup : c < 2 / (q : ℝ) := by
    apply (lt_div_iff₀ hqR).mpr
    have haqR : (a : ℝ) < q := by exact_mod_cast haq
    have hh := mul_lt_mul_of_pos_right haqR hd
    have hdq' : δ * (q : ℝ) < 1 := (lt_div_iff₀ hqR).mp hdq
    nlinarith [hc_rel]
  let n : ℕ := ⌈(1 / 64 : ℝ) / (2 * δ)⌉₊
  let parity : ℕ := (a + 1) % 2
  let t : ℕ := 2 * n + parity
  let k : ℕ := t * q + a
  let s : ℕ := t * p + b
  have htwoδ : 0 < 2 * δ := by positivity
  have hnpos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have htpos : 0 < t := by dsimp [t]; omega
  have hparR : (0 : ℝ) ≤ parity := Nat.cast_nonneg _
  have hparLe : (parity : ℝ) ≤ 1 := by
    have h : parity ≤ 1 := by dsimp [parity]; omega
    exact_mod_cast h
  have hnlo : (1 / 64 : ℝ) ≤ (n : ℝ) * (2 * δ) :=
    (div_le_iff₀ htwoδ).mp (Nat.le_ceil _)
  have hnhi : (n : ℝ) * (2 * δ) < (1 / 64 : ℝ) + 2 * δ := by
    have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 / 64 : ℝ) / (2 * δ))) htwoδ
    rwa [add_mul, div_mul_cancel₀ _ htwoδ.ne', one_mul] at h
  have htlo : (1 / 64 : ℝ) ≤ (t : ℝ) * δ := by
    have h := mul_nonneg hparR hd.le
    dsimp [t]
    push_cast
    nlinarith
  have hthi : (t : ℝ) * δ < (1 / 64 : ℝ) + 3 * δ := by
    have h := mul_le_mul_of_nonneg_right hparLe hd.le
    dsimp [t]
    push_cast
    nlinarith
  have hdef : (s : ℝ) * Real.log 2 - k * Real.log 3 = (t : ℝ) * δ + c := by
    dsimp [s, k, δ, c]
    push_cast
    ring
  have hfrac : 5 / (q : ℝ) < (1 / 64 : ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    have hqbigR : (1024 : ℝ) < q := by exact_mod_cast hqbig
    nlinarith
  have hkwide : B < k := by
    have hmul : q ≤ t * q := Nat.le_mul_of_pos_left q htpos
    dsimp [k]
    omega
  refine ⟨k, s, hkwide, odd_combination q p a b n he,
    coprime_combination q p a b t he, ?_, ?_⟩
  · rw [hdef]
    linarith
  · rw [hdef]
    have hlast : 5 * (1 / (q : ℝ)) < (1 / 64 : ℝ) := by
      simpa only [div_eq_mul_inv, one_mul] using hfrac
    have hcup' : c < 2 * (1 / (q : ℝ)) := by
      simpa only [div_eq_mul_inv, one_mul] using hcup
    nlinarith

end CollatzConjecture.NearCriticalCycleShapes


/-! Component: FractalRankProfile -/

/-!
# Binary rank profiles with a constructed trinomial factorization

The middle block is a complement of the previous binary block. The exact
factorization is proved here, instead of supplied as a certificate premise.
-/

noncomputable section

namespace CollatzConjecture.FractalRankProfile

open Polynomial
open scoped BigOperators

def trinomial : ℤ[X] := 1 - X + X ^ 3

def band (L : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.Ico L (3 * L), monomial r 1

def extend (L : ℕ) (B : ℤ[X]) : ℤ[X] :=
  B - X ^ L * B + X ^ (3 * L) * B + band L

def profile : ℕ → ℤ[X]
  | 0 => 0
  | J + 1 => extend (4 ^ J) (profile J)

def factors (J : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range J, trinomial.comp (X ^ (4 ^ j))

theorem band_coeff (L r : ℕ) :
    (band L).coeff r = if L ≤ r ∧ r < 3 * L then 1 else 0 := by
  classical
  rw [band, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  simp [eq_comm]

private theorem extend_coeff (L : ℕ) (hL : 0 < L) (B : ℤ[X])
    (hzero : ∀ r, L ≤ r + 1 → B.coeff r = 0) (r : ℕ) :
    (extend L B).coeff r =
      if r < L then B.coeff r
      else if r < 2 * L then 1 - B.coeff (r - L)
      else if r < 3 * L then 1
      else B.coeff (r - 3 * L) := by
  have hc : (extend L B).coeff r =
      B.coeff r - (if L ≤ r then B.coeff (r - L) else 0) +
      (if 3 * L ≤ r then B.coeff (r - 3 * L) else 0) +
      (if L ≤ r ∧ r < 3 * L then 1 else 0) := by
    simp only [extend, coeff_add, coeff_sub, coeff_X_pow_mul', band_coeff]
  by_cases h0 : r < L
  · have h1 : ¬L ≤ r := by omega
    have h2 : ¬3 * L ≤ r := by omega
    simp [hc, h0, h1, h2]
  · have h0' : L ≤ r := by omega
    have hz := hzero r (by omega)
    by_cases h1 : r < 2 * L
    · have h2 : ¬3 * L ≤ r := by omega
      have h3 : r < 3 * L := by omega
      simp [hc, h0, h0', h1, h2, h3, hz]
      ring
    · have hz1 := hzero (r - L) (by omega)
      by_cases h2 : r < 3 * L
      · have h3 : ¬3 * L ≤ r := by omega
        simp [hc, h0, h0', h1, h2, h3, hz, hz1]
      · have h3 : 3 * L ≤ r := by omega
        simp [hc, h0, h0', h1, h2, h3, hz, hz1]

private theorem coeff_spec (J : ℕ) :
    (∀ r, (profile J).coeff r = 0 ∨ (profile J).coeff r = 1) ∧
      (∀ r, r = 0 ∨ 4 ^ J ≤ r + 1 → (profile J).coeff r = 0) := by
  induction J with
  | zero => simp [profile]
  | succ J ih =>
    let L := 4 ^ J
    have hL : 0 < L := by dsimp [L]; positivity
    have hz : ∀ r, L ≤ r + 1 → (profile J).coeff r = 0 :=
      fun r hr => ih.2 r (Or.inr hr)
    have he : ∀ r, (profile (J + 1)).coeff r =
        if r < L then (profile J).coeff r
        else if r < 2 * L then 1 - (profile J).coeff (r - L)
        else if r < 3 * L then 1
        else (profile J).coeff (r - 3 * L) := by
      intro r
      exact extend_coeff L hL (profile J) hz r
    refine ⟨?_, ?_⟩
    · intro r
      rw [he]
      split_ifs
      · exact ih.1 r
      · rcases ih.1 (r - L) with h | h <;> simp [h]
      · exact Or.inr rfl
      · exact ih.1 (r - 3 * L)
    · intro r hr
      rcases hr with rfl | hr
      · rw [he, ite_eq_left hL]
        exact ih.2 0 (Or.inl rfl)
      · have hcut : 4 * L ≤ r + 1 := by simpa only [pow_succ, L, mul_comm] using hr
        have h0 : ¬r < L := by omega
        have h1 : ¬r < 2 * L := by omega
        have h2 : ¬r < 3 * L := by omega
        rw [he, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        exact hz _ (by omega)

theorem coeff_binary (J r : ℕ) :
    (profile J).coeff r = 0 ∨ (profile J).coeff r = 1 := (coeff_spec J).1 r

theorem coeff_zero (J : ℕ) : (profile J).coeff 0 = 0 :=
  (coeff_spec J).2 0 (Or.inl rfl)

theorem coeff_eq_zero_of_large (J r : ℕ) (hr : 4 ^ J ≤ r + 1) :
    (profile J).coeff r = 0 := (coeff_spec J).2 r (Or.inr hr)

theorem band_identity (L : ℕ) :
    (X - 1) * band L = (X : ℤ[X]) ^ (3 * L) - X ^ L := by
  have hband : band L = ∑ r ∈ Finset.Ico L (3 * L), (X : ℤ[X]) ^ r := by
    simp only [band, monomial_one_right_eq_X_pow]
  rw [hband, mul_comm]
  exact geom_sum_Ico_mul (X : ℤ[X]) (by omega : L ≤ 3 * L)

/-- The factorization is exact, at every scale. -/
theorem factorization (J : ℕ) :
    1 + (X - 1) * profile J = factors J := by
  induction J with
  | zero => simp [profile, factors]
  | succ J ih =>
    rw [factors, Finset.prod_range_succ, ← factors, ← ih]
    simp only [trinomial, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.pow_comp]
    change 1 + (X - 1) * extend (4 ^ J) (profile J) =
      (1 + (X - 1) * profile J) * (1 - X ^ (4 ^ J) + (X ^ (4 ^ J)) ^ 3)
    have hb := band_identity (4 ^ J)
    rw [extend, ← pow_mul]
    have he : 4 ^ J * 3 = 3 * 4 ^ J := by omega
    rw [he]
    linear_combination hb


/-- The canonical polynomial represented by a flat profile plus the binary fractal mask. -/
def rankPolynomial (k J : ℕ) : ℤ[X] :=
  (∑ r ∈ Finset.range k, monomial r 1) + profile J

/-- The complete factor certificate has no supplied polynomial witness. -/
theorem rank_factor_certificate (k J : ℕ) :
    (X - 1) * rankPolynomial k J - factors J = X ^ k - C 2 := by
  have hg : (X - 1) * (∑ r ∈ Finset.range k, (monomial r 1 : ℤ[X])) =
      X ^ k - 1 := by
    simp only [monomial_one_right_eq_X_pow]
    exact mul_geom_sum (X : ℤ[X]) k
  rw [rankPolynomial, ← factorization J]
  simp only [map_ofNat]
  linear_combination hg

theorem trinomial_monic : trinomial.Monic := by
  dsimp [trinomial]
  monicity!

theorem trinomial_natDegree : trinomial.natDegree = 3 := by
  dsimp [trinomial]
  compute_degree!

end CollatzConjecture.FractalRankProfile
end



/-! Component: FractalCycleCost -/

/-!
# Explicit cost of the constructed fractal factorization

Every factor is the fixed monic trinomial 1-X+X^3. Its Mahler bound comes
from the actual coefficients. The geometric scale sum is then below k/64.
-/

noncomputable section

namespace CollatzConjecture.FractalCycleCost

open Polynomial FractalRankProfile JointResultantQuantitative
open scoped BigOperators

theorem trinomial_logMahler_le : logMahler trinomial ≤ 3 := by
  let p : ℂ[X] := trinomial.map (Int.castRingHom ℂ)
  have hp : p.Monic := trinomial_monic.map _
  have hdeg : p.natDegree = 3 := by
    dsimp only [p]
    rw [trinomial_monic.natDegree_map, trinomial_natDegree]
  have hsum : p.sum (fun _ a => ‖a‖) = 3 := by
    calc
      p.sum (fun _ a => ‖a‖) = ∑ r ∈ Finset.range 4, ‖p.coeff r‖ := by
        rw [Polynomial.sum_def]
        apply Finset.sum_subset
        · intro r hr
          apply Finset.mem_range.mpr
          have hle := le_natDegree_of_ne_zero (mem_support_iff.mp hr)
          omega
        · intro r _ hr
          simp only [notMem_support_iff.mp hr, norm_zero]
      _ = 3 := by
        have he : p = (1 : ℂ[X]) - X + X ^ 3 := by
          simp only [p, FractalRankProfile.trinomial, Polynomial.map_add,
            Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow]
        rw [he]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_sub,
          coeff_one, coeff_X, coeff_X_pow]
        norm_num
  have hM : p.mahlerMeasure ≤ 3 := (mahlerMeasure_le_sum_norm_coeff p).trans_eq hsum
  have hMp : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp.ne_zero
  have hlog := Real.log_le_log hMp hM
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  rw [logMahler, logMahlerMeasure_eq_log_MahlerMeasure]
  change Real.log p.mahlerMeasure ≤ 3
  linarith

private theorem four_pow_as_square (j : ℕ) :
    (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]

theorem single_scale_cost (k j : ℕ) :
    factorCost trinomial k (4 ^ j) ≤
      15 * (4 : ℝ) ^ j + 15 * (2 : ℝ) ^ j * Real.sqrt k := by
  have hL := trinomial_logMahler_le
  have hmul := mul_le_mul_of_nonneg_left hL
    (by positivity : 0 ≤ 3 * (4 : ℝ) ^ j * k)
  have hs : 3 * (4 : ℝ) ^ j * k * logMahler trinomial ≤
      9 * (4 : ℝ) ^ j * k := by nlinarith
  have hsqrt := Real.sqrt_le_sqrt hs
  have hroot : Real.sqrt (9 * (4 : ℝ) ^ j * k) =
      3 * (2 : ℝ) ^ j * Real.sqrt k := by
    rw [four_pow_as_square]
    have he : 9 * ((2 : ℝ) ^ j) ^ 2 * k =
        (3 * (2 : ℝ) ^ j) ^ 2 * k := by ring
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by positivity)]
  simp only [factorCost, trinomial_natDegree, Nat.cast_ofNat, Nat.cast_pow]
  rw [hroot] at hsqrt
  nlinarith

theorem geometric_cost_bound (k J : ℕ) :
    (∑ j ∈ Finset.range J, factorCost trinomial k (4 ^ j)) ≤
      5 * ((4 : ℝ) ^ J - 1) +
        15 * Real.sqrt k * ((2 : ℝ) ^ J - 1) := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range J) => single_scale_cost k j)
  have h4 := geom_sum_mul (4 : ℝ) J
  have h2 := geom_sum_mul (2 : ℝ) J
  norm_num only at h4 h2
  have he : (∑ j ∈ Finset.range J,
      (15 * (4 : ℝ) ^ j + 15 * (2 : ℝ) ^ j * Real.sqrt k)) =
      15 * (∑ j ∈ Finset.range J, (4 : ℝ) ^ j) +
      15 * Real.sqrt k * (∑ j ∈ Finset.range J, (2 : ℝ) ^ j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at h
  simp only [mul_one] at h2
  rw [h2] at h
  nlinarith

/-- The cost is proved small from the actual scale budget. -/
theorem cost_le_period_div_sixtyfour (k J : ℕ) (hscale : 2 ^ 20 * 4 ^ J ≤ k) :
    (∑ j ∈ Finset.range J, factorCost trinomial k (4 ^ j)) ≤ (k : ℝ) / 64 := by
  have h := geometric_cost_bound k J
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsR : (1048576 : ℝ) * (4 : ℝ) ^ J ≤ k := by
    exact_mod_cast hscale
  rw [four_pow_as_square] at hsR h
  have hsqrt : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt hk
  have hroot : 1024 * (2 : ℝ) ^ J ≤ Real.sqrt k := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (k : ℝ))
  have hs : 1024 * Real.sqrt k * (2 : ℝ) ^ J ≤ k := by nlinarith [hsqrt]
  have hs0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  nlinarith

end CollatzConjecture.FractalCycleCost
end



/-! Component: FractalProfileDenominator -/

/-!
# Exponential actual denominator from the constructed fractal profile

The final family theorem supplies the canonical polynomial identity from
its explicit word construction. All numerical factor costs are derived.
-/

noncomputable section

namespace CollatzConjecture.FractalProfileDenominator

open Polynomial FractalRankProfile FractalCycleCost JointResultantQuantitative
open scoped BigOperators

private theorem log_bounds :
    Real.log 2 ≤ 1 ∧ (2 / 3 : ℝ) ≤ Real.log 3 ∧
      (1 / 4 : ℝ) ≤ 2 * Real.log 2 - Real.log 3 := by
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h3
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h34
  constructor
  · norm_num at h2
    exact h2
  · constructor <;> linarith

/-- The shape window supplies positivity and the range needed by the joint estimate. -/
theorem shape_range (k s : ℕ) (hk : 1 ≤ k)
    (hlow : (1 / 64 : ℝ) ≤ (s : ℝ) * Real.log 2 - k * Real.log 3)
    (hup : (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ (1 / 32 : ℝ)) :
    k < s ∧ s ≤ 2 * k ∧ (3 : ℕ) ^ k < 2 ^ s := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : k < s := by
    by_contra! hn
    have hnR : (s : ℝ) ≤ k := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hnR h2.le
    have hg := mul_nonneg hk0 (sub_nonneg.mpr h3.le)
    nlinarith
  have hsk : s ≤ 2 * k := by
    by_contra! hn
    have hnR : (2 : ℝ) * k ≤ s := by exact_mod_cast (Nat.le_of_lt hn)
    have hm := mul_le_mul_of_nonneg_right hnR h2.le
    have hg := mul_le_mul_of_nonneg_left log_bounds.2.2 hk0
    nlinarith
  have hpow : (3 : ℝ) ^ k < (2 : ℝ) ^ s := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact ⟨hks, hsk, by exact_mod_cast hpow⟩

/-- An elementary exponential lower bound for the actual signed difference. -/
theorem log_denominator_lower (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hlow : (1 / 64 : ℝ) ≤ (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3) :
    (2 / 3 : ℝ) * w.length - 6 ≤ Real.log (cycleDenominatorNat w : ℝ) := by
  let δ : ℝ := (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3
  have hp3 : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  have hDpos : (0 : ℝ) < cycleDenominatorNat w := by
    exact_mod_cast CycleRankPolynomial.denominator_pos w hd
  have hDcast : (cycleDenominatorNat w : ℝ) =
      (2 : ℝ) ^ w.sum - (3 : ℝ) ^ w.length := by
    have hz : (cycleDenominatorNat w : ℤ) =
        (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length := cycleDenominatorNat_cast w hd
    exact_mod_cast hz
  have he : Real.exp δ = (2 : ℝ) ^ w.sum / (3 : ℝ) ^ w.length := by
    dsimp [δ]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp := Real.add_one_le_exp δ
  have hprod : (3 : ℝ) ^ w.length * (Real.exp δ - 1) =
      (cycleDenominatorNat w : ℝ) := by
    rw [he, hDcast]
    field_simp
  have hsmall : (1 / 64 : ℝ) ≤ Real.exp δ - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsmall hp3.le
  rw [hprod] at hmul
  have hDbound : (3 : ℝ) ^ w.length / 64 ≤ cycleDenominatorNat w := by linarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ w.length / 64) hDbound
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hlog2 := log_bounds.1
  have hlog3 := mul_le_mul_of_nonneg_left log_bounds.2.1
    (Nat.cast_nonneg (α := ℝ) w.length)
  nlinarith

/-- This bound consumes an actual canonical profile; the family builder supplies that identity. -/
theorem exponential_denominator (w : List ℕ) (J : ℕ)
    (hcop : Nat.Coprime w.length w.sum)
    (hscale : 2 ^ 20 * 4 ^ J ≤ w.length)
    (hlow : (1 / 64 : ℝ) ≤ (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3)
    (hup : (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3 ≤ (1 / 32 : ℝ))
    (hprofile : CycleRankPolynomial.polynomial w = rankPolynomial w.length J) :
    Real.exp ((w.length : ℝ) / 2) ≤ ((cycleRoot w).den : ℝ) := by
  have hfour : 1 ≤ (4 : ℕ) ^ J := by have h := pow_pos (by decide : (0 : ℕ) < 4) J; omega
  have hmul := Nat.mul_le_mul_left (2 ^ 20) hfour
  have hkbig : 1048576 ≤ w.length := by norm_num at hmul; omega
  obtain ⟨hks, hsk, hpow⟩ := shape_range w.length w.sum (by omega) hlow hup
  have hd : 0 < cycleDenominator w := by
    change (0 : ℤ) < (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length
    exact sub_pos.mpr (by exact_mod_cast hpow)
  have hfactor : X ^ w.length - C 2 ∣
      (X - 1) * CycleRankPolynomial.polynomial w -
        ∏ j ∈ Finset.range J, FractalRankProfile.trinomial.comp (X ^ (4 ^ j)) := by
    rw [hprofile, ← factors, rank_factor_certificate]
  have hb := actual_denominator_lower_bound w hd hcop hks hsk
    (Finset.range J) (fun _ => FractalRankProfile.trinomial) (fun j => 4 ^ j) (X - 1)
    (fun _ _ => trinomial_monic) (fun _ _ => by positivity) hfactor
  have hc := cost_le_period_div_sixtyfour w.length J hscale
  have hD := log_denominator_lower w hd hlow
  have hkR : (1048576 : ℝ) ≤ w.length := by exact_mod_cast hkbig
  have hstrong : (w.length : ℝ) / 2 ≤
      Real.log (cycleDenominatorNat w : ℝ) -
        ∑ j ∈ Finset.range J, factorCost FractalRankProfile.trinomial w.length (4 ^ j) := by nlinarith
  calc
    Real.exp ((w.length : ℝ) / 2) ≤
        Real.exp (Real.log (cycleDenominatorNat w : ℝ) -
          ∑ j ∈ Finset.range J, factorCost FractalRankProfile.trinomial w.length (4 ^ j)) :=
      Real.exp_le_exp.mpr hstrong
    _ = (cycleDenominatorNat w : ℝ) *
        Real.exp (-(∑ j ∈ Finset.range J, factorCost FractalRankProfile.trinomial w.length (4 ^ j))) := by
      rw [sub_eq_add_neg, Real.exp_add,
        Real.exp_log (by exact_mod_cast CycleRankPolynomial.denominator_pos w hd)]
    _ ≤ ((cycleRoot w).den : ℝ) := hb

end CollatzConjecture.FractalProfileDenominator
end



/-! Component: RankProfileWord -/

/-! # Actual words realizing legal rank-height profiles -/
noncomputable section
namespace CollatzConjecture.RankProfileWord
open RankLift Polynomial
open scoped BigOperators

variable (n s : ℕ) (h : Fin (n + 1) → ℕ)

def cumulative (i : ℕ) : ℕ := clock n s i + h (rankAt n s i)
def exponent (i : ℕ) : ℕ :=
  wrap n s (rankAt n s i) + h (rankAt n s (i + 1)) - h (rankAt n s i)
def Legal : Prop := ∀ i : ℕ,
  h (rankAt n s i) < wrap n s (rankAt n s i) + h (rankAt n s (i + 1))
def word : List ℕ := List.ofFn (fun i : Fin (n + 1) => exponent n s h i.val)

theorem length_word : (word n s h).length = n + 1 := by simp [word]
theorem get_word (i : Fin (n + 1)) :
    (word n s h)[i.val]'(by rw [length_word]; exact i.isLt) = exponent n s h i.val := by
  simp only [word, List.getElem_ofFn]

theorem cumulative_zero (hzero : h 0 = 0) : cumulative n s h 0 = 0 := by
  simp [cumulative, clock_zero, rankAt, hzero]
theorem cumulative_total (hzero : h 0 = 0) : cumulative n s h (n + 1) = s := by
  simp [cumulative, clock_total, rankAt, hzero]
theorem cumulative_step (hl : Legal n s h) (i : ℕ) :
    cumulative n s h (i + 1) = cumulative n s h i + exponent n s h i := by
  have he := hl i
  dsimp [cumulative, exponent]
  rw [clock_step]
  omega

theorem prefix_word (hzero : h 0 = 0) (hl : Legal n s h) (i : ℕ) (hi : i ≤ n + 1) :
    ((word n s h).take i).sum = cumulative n s h i := by
  induction i with
  | zero => simp [cumulative_zero n s h hzero]
  | succ i ih =>
    have hlt : i < (word n s h).length := by rw [length_word]; omega
    rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton,
      ih (by omega), cumulative_step n s h hl]
    congr 1
    exact get_word n s h ⟨i, by omega⟩

theorem sum_word (hzero : h 0 = 0) (hl : Legal n s h) : (word n s h).sum = s := by
  have hh := prefix_word n s h hzero hl (n + 1) le_rfl
  have ht : (word n s h).take (n + 1) = word n s h :=
    List.take_of_length_le (by rw [length_word])
  rw [ht] at hh
  exact hh.trans (cumulative_total n s h hzero)

theorem positive_word (hl : Legal n s h) : ∀ a ∈ word n s h, 0 < a := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hh := hl i.val
  dsimp [exponent]
  omega

theorem raw_cumulative (i : Fin (n + 1)) :
    NormalizedRankPolynomial.raw n s (fun j => cumulative n s h j.val) i =
      ((rankAt n s i.val).val : ℤ) + (n + 1 : ℕ) * (h (rankAt n s i.val) : ℤ) := by
  have hc := clock_identity n s i.val
  have hcZ : ((n + 1 : ℕ) : ℤ) * (clock n s i.val : ℤ) =
      (i.val : ℤ) * s + (rankAt n s i.val).val := by exact_mod_cast hc
  simp only [NormalizedRankPolynomial.raw, cumulative, Nat.cast_add]
  push_cast at hcZ
  linear_combination hcZ

theorem baseline_cumulative (hzero : h 0 = 0) :
    NormalizedRankPolynomial.baseline n s (fun j => cumulative n s h j.val) = 0 := by
  apply le_antisymm
  · have hh := NormalizedRankPolynomial.baseline_le n s
      (fun j => cumulative n s h j.val) 0
    simpa [raw_cumulative, rankAt, hzero] using hh
  · rw [NormalizedRankPolynomial.baseline, raw_cumulative]
    positivity

theorem excess_cumulative (hzero : h 0 = 0) (i : Fin (n + 1)) :
    NormalizedRankPolynomial.excess n s (fun j => cumulative n s h j.val) i =
      (rankAt n s i.val).val + (n + 1) * h (rankAt n s i.val) := by
  simp only [NormalizedRankPolynomial.excess, baseline_cumulative n s h hzero,
    sub_zero, raw_cumulative]
  norm_cast

theorem rank_cumulative (hzero : h 0 = 0) (i : Fin (n + 1)) :
    NormalizedRankPolynomial.rank n s (fun j => cumulative n s h j.val) i =
      rankAt n s i.val := by
  apply Fin.ext
  simp [NormalizedRankPolynomial.rank, excess_cumulative n s h hzero,
    Nat.mod_eq_of_lt (rankAt n s i.val).isLt]

theorem height_cumulative (hzero : h 0 = 0) (i : Fin (n + 1)) :
    NormalizedRankPolynomial.height n s (fun j => cumulative n s h j.val) i =
      h (rankAt n s i.val) := by
  simp [NormalizedRankPolynomial.height, excess_cumulative n s h hzero,
    Nat.add_mul_div_left, Nat.div_eq_of_lt (rankAt n s i.val).isLt]

theorem polynomial_word (hzero : h 0 = 0) (hl : Legal n s h)
    (hcop : Nat.Coprime s (n + 1)) :
    CycleRankPolynomial.polynomial (word n s h) =
      ∑ r : Fin (n + 1), monomial r.val ((2 : ℤ) ^ h r) := by
  have hn := length_word n s h
  have hs := sum_word n s h hzero hl
  have hp := prefix_word n s h hzero hl
  generalize hw : word n s h = w at hn hs hp ⊢
  cases w with
  | nil => simp at hn
  | cons a v =>
    have hn' : n = v.length := by simpa using hn.symm
    subst n
    change NormalizedRankPolynomial.polynomial v.length (a :: v).sum
      (CycleRankPolynomial.prefixData a v) = _
    rw [hs]
    have hA : CycleRankPolynomial.prefixData a v =
        fun i => cumulative v.length s h i.val := by
      funext i
      exact hp i.val i.isLt.le
    rw [hA]
    simp only [NormalizedRankPolynomial.polynomial, rank_cumulative v.length s h hzero,
      height_cumulative v.length s h hzero]
    have he := Equiv.sum_comp (phaseRank v.length s hcop)
      (fun r : Fin (v.length + 1) => monomial r.val ((2 : ℤ) ^ h r))
    simpa only [phaseRank_apply] using he

/-- Binary heights supported below `s-k` give positive letters at most three. -/
theorem binary_legal (hks : n + 1 < s) (hsk : s ≤ 2 * (n + 1))
    (hbinary : ∀ r, h r ≤ 1)
    (hsupport : ∀ r, h r ≠ 0 → r.val < s - (n + 1)) :
    Legal n s h ∧ ∀ i, exponent n s h i ≤ 3 := by
  have hw (r : Fin (n + 1)) : 1 ≤ wrap n s r ∧ wrap n s r ≤ 2 := by
    have hh := wrap_identity n s r
    have hr := r.isLt
    have hp := (predecessor n s r).isLt
    constructor <;> nlinarith
  have hw2 (r : Fin (n + 1)) (hr : h r ≠ 0) : wrap n s r = 2 := by
    have hh := wrap_identity n s r
    have hs := hsupport r hr
    have hb := hw r
    rcases (by omega : wrap n s r = 1 ∨ wrap n s r = 2) with hw1 | hw2
    · rw [hw1] at hh
      have hp := (predecessor n s r).isLt
      omega
    · exact hw2
  constructor
  · intro i
    by_cases hz : h (rankAt n s i) = 0
    · have hh := (hw (rankAt n s i)).1
      omega
    · have hh := hw2 (rankAt n s i) hz
      have hb := hbinary (rankAt n s i)
      omega
  · intro i
    have hb := hbinary (rankAt n s (i + 1))
    have hh := (hw (rankAt n s i)).2
    dsimp [exponent]
    omega

end CollatzConjecture.RankProfileWord
end



/-! Component: RankProfilePhaseBounds -/

/-! # Large rational phases for bounded binary rank profiles -/
noncomputable section
namespace CollatzConjecture.RankProfilePhaseBounds
open RankProfileWord RankLift
open scoped BigOperators

/-- A two-unit prefix discrepancy bound persists at every cyclic starting point. -/
theorem rotated_prefix_lower (w : List ℕ) (k s : ℕ)
    (hlen : w.length = k) (hsum : w.sum = s)
    (hb : ∀ t ≤ k, t * s ≤ k * (w.take t).sum ∧
      k * (w.take t).sum ≤ t * s + 2 * k)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    j * s ≤ k * (((w.rotate i).take j).sum + 2) := by
  rw [List.rotate_eq_drop_append_take (by omega)]
  by_cases hij : i + j ≤ k
  · rw [List.take_append_of_le_length (by simp only [List.length_drop, hlen]; omega)]
    have ht : (w.take (i + j)).sum = (w.take i).sum + ((w.drop i).take j).sum := by
      rw [List.take_add, List.sum_append]
    have h1 := (hb (i + j) hij).1
    have h2 := (hb i hi).2
    rw [ht] at h1
    nlinarith
  · have hdrop : (w.drop i).length ≤ j := by simp only [List.length_drop, hlen]; omega
    rw [List.take_append, List.take_of_length_le hdrop, List.take_take]
    have hlenDrop : (w.drop i).length = k - i := by simp [hlen]
    rw [hlenDrop, min_eq_left (by omega : j - (k - i) ≤ i), List.sum_append]
    have ht := List.sum_take_add_sum_drop w i
    rw [hsum] at ht
    have h1 := (hb (j - (k - i)) (by omega)).1
    have h2 := (hb i hi).2
    have hsplit : j = (k - i) + (j - (k - i)) := by omega
    have hki : k = i + (k - i) := by omega
    have hjs : j * s = (k - i) * s + (j - (k - i)) * s := by
      conv_lhs => rw [hsplit, Nat.add_mul]
    have hks : k * s = i * s + (k - i) * s := by
      conv_lhs => rw [hki, Nat.add_mul]
    have htot := congrArg (fun t : ℕ => k * t) ht
    simp only [Nat.mul_add] at htot
    nlinarith

/-- Integer exponent comparison avoids any root or linear-logarithm hypothesis. -/
theorem prefix_power_lower (k s A j : ℕ) (hk : 0 < k)
    (hshape : (3 : ℕ) ^ k ≤ 2 ^ s) (hp : j * s ≤ k * (A + 2)) :
    (3 : ℕ) ^ j ≤ 4 * 2 ^ A := by
  have hh : ((3 : ℕ) ^ j) ^ k ≤ (2 ^ (A + 2)) ^ k := by
    calc
      ((3 : ℕ) ^ j) ^ k = (3 ^ k) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2 ^ s) ^ j := Nat.pow_le_pow_left hshape j
      _ = 2 ^ (j * s) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (k * (A + 2)) := Nat.pow_le_pow_right (by decide) hp
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have h := (Nat.pow_le_pow_iff_left hk.ne').mp hh
  simpa only [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_comm] using h

/-- A word with small positive defect and bounded prefix discrepancy has large roots
at every phase. This is a rational statement, with no integrality premise. -/
theorem every_phase_lower (w : List ℕ) (k s : ℕ) (hk : 0 < k)
    (hlen : w.length = k) (hsum : w.sum = s)
    (hshape : (3 : ℕ) ^ k < 2 ^ s)
    (hupper : (2 : ℝ) ^ s < 2 * (3 : ℝ) ^ k)
    (hb : ∀ t ≤ k, t * s ≤ k * (w.take t).sum ∧
      k * (w.take t).sum ≤ t * s + 2 * k)
    (i : ℕ) (hi : i < k) :
    (k : ℝ) / 12 ≤ (cycleRoot (w.rotate i) : ℝ) := by
  let v := w.rotate i
  have hvlen : v.length = k := by simp [v, hlen]
  have hvsum : v.sum = s := by simp [v, hsum]
  have hp (j : ℕ) (hj : j < k) : (3 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ (v.take j).sum := by
    have hh := prefix_power_lower k s (v.take j).sum j hk hshape.le
      (rotated_prefix_lower w k s hlen hsum hb i j hi.le hj.le)
    exact_mod_cast hh
  have hn : (wordNumerator v : ℝ) =
      ∑ j ∈ Finset.range k, (3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (v.take j).sum := by
    have hh := CycleRankPolynomial.numerator_sum v
    rw [hvlen] at hh
    exact_mod_cast hh
  have hnum : (k : ℝ) * 3 ^ (k - 1) ≤ 4 * (wordNumerator v : ℝ) := by
    calc
      (k : ℝ) * 3 ^ (k - 1) = ∑ j ∈ Finset.range k, (3 : ℝ) ^ (k - 1) := by simp
      _ ≤ ∑ j ∈ Finset.range k,
          4 * ((3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (v.take j).sum) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk := Finset.mem_range.mp hj
        have hh := mul_le_mul_of_nonneg_left (hp j hjk)
          (by positivity : (0 : ℝ) ≤ 3 ^ (k - 1 - j))
        have he : (3 : ℝ) ^ (k - 1 - j) * 3 ^ j = 3 ^ (k - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [he] at hh
        nlinarith
      _ = 4 * (wordNumerator v : ℝ) := by rw [← Finset.mul_sum, hn]
  have hthree : (3 : ℝ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    ring
  have hD0 : (0 : ℝ) < (2 : ℝ) ^ s - (3 : ℝ) ^ k := by
    exact sub_pos.mpr (by exact_mod_cast hshape)
  have hD : (2 : ℝ) ^ s - (3 : ℝ) ^ k ≤ 3 ^ k := by linarith
  have hroot : (cycleRoot v : ℝ) =
      (wordNumerator v : ℝ) / ((2 : ℝ) ^ s - (3 : ℝ) ^ k) := by
    unfold cycleRoot cycleDenominator
    push_cast
    rw [hvlen, hvsum]
  rw [hroot]
  apply (le_div_iff₀ hD0).mpr
  have hm := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ k / 12 by positivity)
  rw [hthree] at hm
  nlinarith

/-- The constructed binary profile supplies the needed actual prefix bounds. -/
theorem binary_prefix_bounds (n s : ℕ) (h : Fin (n + 1) → ℕ)
    (hzero : h 0 = 0) (hl : Legal n s h) (hh : ∀ r, h r ≤ 1)
    (t : ℕ) (ht : t ≤ n + 1) :
    t * s ≤ (n + 1) * ((word n s h).take t).sum ∧
      (n + 1) * ((word n s h).take t).sum ≤ t * s + 2 * (n + 1) := by
  rw [prefix_word n s h hzero hl t ht]
  have hc := clock_identity n s t
  have hr := (rankAt n s t).isLt
  have hheight := hh (rankAt n s t)
  dsimp [cumulative]
  constructor <;> nlinarith

/-- The numerical defect window gives the strict upper denominator estimate. -/
theorem upper_pow_of_defect (k s : ℕ)
    (hup : (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ (1 / 32 : ℝ)) :
    (2 : ℝ) ^ s < 2 * (3 : ℝ) ^ k := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hh
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  linarith

end CollatzConjecture.RankProfilePhaseBounds
end



/-! Component: FractalCycleWords -/

/-! # Nonvacuous actual cycle words for the binary fractal profiles -/
noncomputable section
namespace CollatzConjecture.FractalCycleWords
open Polynomial FractalRankProfile RankProfileWord
open scoped BigOperators

def heights (n J : ℕ) (r : Fin (n + 1)) : ℕ := (profile J).coeff r.val |>.toNat

theorem heights_zero (n J : ℕ) : heights n J 0 = 0 := by
  simp [heights, FractalRankProfile.coeff_zero]
theorem heights_le_one (n J : ℕ) (r : Fin (n + 1)) : heights n J r ≤ 1 := by
  rcases coeff_binary J r.val with hc | hc <;> simp [heights, hc]
theorem power_height (n J : ℕ) (r : Fin (n + 1)) :
    (2 : ℤ) ^ heights n J r = 1 + (profile J).coeff r.val := by
  rcases coeff_binary J r.val with hc | hc <;> simp [heights, hc]

theorem strong_shape_range (k s : ℕ) (hk : 1 ≤ k)
    (hlow : (1 / 64 : ℝ) ≤ (s : ℝ) * Real.log 2 - k * Real.log 3)
    (hup : (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ (1 / 32 : ℝ)) :
    3 * k < 2 * s ∧ k < s ∧ s ≤ 2 * k ∧ (3 : ℕ) ^ k < 2 ^ s := by
  have hlog : (3 : ℝ) * Real.log 2 < 2 * Real.log 3 := by
    have hh := Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) < 9)
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 3 * k < 2 * s := by
    by_contra! hn
    have hnR : (2 : ℝ) * s ≤ 3 * k := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hnR h2.le
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hlog.le)
    nlinarith
  exact ⟨hratio, FractalProfileDenominator.shape_range k s hk hlow hup⟩

theorem legal_heights (n s J : ℕ) (hscale : 2 ^ 20 * 4 ^ J ≤ n + 1)
    (hlow : (1 / 64 : ℝ) ≤ (s : ℝ) * Real.log 2 - (n + 1 : ℕ) * Real.log 3)
    (hup : (s : ℝ) * Real.log 2 - (n + 1 : ℕ) * Real.log 3 ≤ (1 / 32 : ℝ)) :
    Legal n s (heights n J) ∧ ∀ i, exponent n s (heights n J) i ≤ 3 := by
  obtain ⟨hratio, hks, hsk, _⟩ := strong_shape_range (n + 1) s (by omega) hlow hup
  apply binary_legal n s (heights n J) hks hsk (heights_le_one n J)
  intro r hr
  have hsupp : r.val + 1 < 4 ^ J := by
    by_contra! hn
    have hc := coeff_eq_zero_of_large J r.val hn
    exact hr (by simp [heights, hc])
  have hfour : 2 * 4 ^ J ≤ n + 1 := by
    have hm := Nat.mul_le_mul_right (4 ^ J) (by norm_num : 2 ≤ 2 ^ 20)
    omega
  omega

theorem polynomial_realization (n s J : ℕ) (hcop : Nat.Coprime s (n + 1))
    (hl : Legal n s (heights n J)) (hlarge : 4 ^ J ≤ n + 1) :
    CycleRankPolynomial.polynomial (word n s (heights n J)) = rankPolynomial (n + 1) J := by
  rw [polynomial_word n s (heights n J) (heights_zero n J) hl hcop]
  have hs : (∑ r : Fin (n + 1), monomial r.val ((2 : ℤ) ^ heights n J r)) =
      ∑ r ∈ Finset.range (n + 1), monomial r ((2 : ℤ) ^ ((profile J).coeff r).toNat) := by
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ =>
      (monomial r ((2 : ℤ) ^ ((profile J).coeff r).toNat) : ℤ[X])) (n + 1)
  rw [hs]
  ext r
  simp only [rankPolynomial, coeff_add, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hr : r < n + 1
  · simp only [ite_eq_left hr]
    rcases coeff_binary J r with hc | hc <;> simp [hc]
  · have hc := coeff_eq_zero_of_large J r (by omega)
    simp [hr, hc]

set_option maxHeartbeats 2000000 in
/-- Every requested scale and cutoff has an actual legal positive word,
with its exact canonical profile and exponentially large reduced denominator. -/
theorem exists_actual_exponential_family (J K : ℕ) :
    ∃ w : List ℕ, K < w.length ∧ Odd w.length ∧ Nat.Coprime w.length w.sum ∧
      2 ^ 20 * 4 ^ J ≤ w.length ∧
      (∀ a ∈ w, 1 ≤ a ∧ a ≤ 3) ∧
      (1 / 64 : ℝ) ≤ (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3 ∧
      (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3 ≤ (1 / 32 : ℝ) ∧
      CycleRankPolynomial.polynomial w = rankPolynomial w.length J ∧
      Real.exp ((w.length : ℝ) / 2) ≤ ((cycleRoot w).den : ℝ) ∧
      1 < (cycleRoot w).den ∧
      (∀ i < w.length, (w.length : ℝ) / 12 ≤ (cycleRoot (w.rotate i) : ℝ)) := by
  obtain ⟨k, s, hk, hodd, hcop, hlow, hup⟩ :=
    NearCriticalCycleShapes.exists_odd_small_defect_shape (max K (2 ^ 20 * 4 ^ J))
  have hscale : 2 ^ 20 * 4 ^ J ≤ k := by omega
  have hkpos : 0 < k := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  have hl := legal_heights n s J hscale hlow hup
  let w := word n s (heights n J)
  have hlen : w.length = n + 1 := length_word _ _ _
  have hsum : w.sum = s := sum_word n s (heights n J) (heights_zero n J) hl.1
  have hfour : 4 ^ J ≤ n + 1 := by
    have hm := Nat.mul_le_mul_right (4 ^ J) (by norm_num : 1 ≤ 2 ^ 20)
    omega
  have hprofile := polynomial_realization n s J hcop.symm hl.1 hfour
  have hden : Real.exp ((w.length : ℝ) / 2) ≤ ((cycleRoot w).den : ℝ) := by
    apply FractalProfileDenominator.exponential_denominator w J
    · simpa only [hlen, hsum] using hcop
    · simpa only [hlen] using hscale
    · simpa only [hlen, hsum] using hlow
    · simpa only [hlen, hsum] using hup
    · simpa only [hlen] using hprofile
  have hden1 : 1 < (cycleRoot w).den := by
    have he : (1 : ℝ) < Real.exp ((w.length : ℝ) / 2) := by
      apply Real.one_lt_exp_iff.mpr
      rw [hlen]
      positivity
    exact_mod_cast (lt_of_lt_of_le he hden)
  have hphase : ∀ i < w.length, (w.length : ℝ) / 12 ≤ (cycleRoot (w.rotate i) : ℝ) := by
    intro i hi
    have hshape := (strong_shape_range (n + 1) s (by omega) hlow hup).2.2.2
    have hupper := RankProfilePhaseBounds.upper_pow_of_defect (n + 1) s hup
    have hprefix := RankProfilePhaseBounds.binary_prefix_bounds n s (heights n J)
      (heights_zero n J) hl.1 (heights_le_one n J)
    have hh := RankProfilePhaseBounds.every_phase_lower w (n + 1) s (by omega)
      hlen hsum hshape hupper hprefix i (by simpa only [hlen] using hi)
    simpa only [hlen] using hh
  refine ⟨w, by omega, by simpa only [hlen] using hodd,
    by simpa only [hlen, hsum] using hcop, by simpa only [hlen] using hscale,
    ?_, by simpa only [hlen, hsum] using hlow,
    by simpa only [hlen, hsum] using hup, by simpa only [hlen] using hprofile, hden, hden1, hphase⟩
  intro a ha
  constructor
  · exact positive_word n s (heights n J) hl.1 a ha
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hl.2 i.val

/-- The direct consumer on the cycle branch: an actual integer cycle cannot have
one of these canonical profiles in the proved shape window. -/
theorem no_integer_cycle_of_profile (w : List ℕ) (J x : ℕ)
    (hcop : Nat.Coprime w.length w.sum)
    (hscale : 2 ^ 20 * 4 ^ J ≤ w.length)
    (hlow : (1 / 64 : ℝ) ≤ (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3)
    (hup : (w.sum : ℝ) * Real.log 2 - w.length * Real.log 3 ≤ (1 / 32 : ℝ))
    (hprofile : CycleRankPolynomial.polynomial w = rankPolynomial w.length J) :
    ¬ AffineWord w x x := by
  intro hw
  have hk : 0 < w.length := by
    have hp : 0 < 2 ^ 20 * 4 ^ J := by positivity
    omega
  have hwne : w ≠ [] := by intro he; simp [he] at hk
  have hroot := cycleRoot_of_affineWord hwne hw
  have hden := FractalProfileDenominator.exponential_denominator w J hcop hscale hlow hup hprofile
  rw [hroot, Rat.den_natCast] at hden
  norm_num only [Nat.cast_one] at hden
  have he : (1 : ℝ) < Real.exp ((w.length : ℝ) / 2) := by
    apply Real.one_lt_exp_iff.mpr
    positivity
  linarith

end CollatzConjecture.FractalCycleWords
end



/-! Explicit standard-axiom audit, excluding generated declarations. -/

#print axioms CollatzConjecture.ElementaryCycleShapes.irrational_log_three_div_log_two
#print axioms CollatzConjecture.ElementaryCycleShapes.exists_positive_companion
#print axioms CollatzConjecture.ElementaryCycleShapes.exists_good_rat_large_den
#print axioms CollatzConjecture.ElementaryCycleShapes.exists_upper_approx_small
#print axioms CollatzConjecture.ElementaryCycleShapes.exists_upper_approx_large
#print axioms CollatzConjecture.ElementaryCycleShapes.exists_upper_cycle_shape
#print axioms CollatzConjecture.NearCriticalCycleShapes.exists_odd_small_defect_shape
#print axioms CollatzConjecture.FractalRankProfile.band_coeff
#print axioms CollatzConjecture.FractalRankProfile.coeff_binary
#print axioms CollatzConjecture.FractalRankProfile.coeff_zero
#print axioms CollatzConjecture.FractalRankProfile.coeff_eq_zero_of_large
#print axioms CollatzConjecture.FractalRankProfile.band_identity
#print axioms CollatzConjecture.FractalRankProfile.factorization
#print axioms CollatzConjecture.FractalRankProfile.rank_factor_certificate
#print axioms CollatzConjecture.FractalRankProfile.trinomial_monic
#print axioms CollatzConjecture.FractalRankProfile.trinomial_natDegree
#print axioms CollatzConjecture.FractalCycleCost.trinomial_logMahler_le
#print axioms CollatzConjecture.FractalCycleCost.single_scale_cost
#print axioms CollatzConjecture.FractalCycleCost.geometric_cost_bound
#print axioms CollatzConjecture.FractalCycleCost.cost_le_period_div_sixtyfour
#print axioms CollatzConjecture.FractalProfileDenominator.shape_range
#print axioms CollatzConjecture.FractalProfileDenominator.log_denominator_lower
#print axioms CollatzConjecture.FractalProfileDenominator.exponential_denominator
#print axioms CollatzConjecture.RankProfileWord.length_word
#print axioms CollatzConjecture.RankProfileWord.get_word
#print axioms CollatzConjecture.RankProfileWord.cumulative_zero
#print axioms CollatzConjecture.RankProfileWord.cumulative_total
#print axioms CollatzConjecture.RankProfileWord.cumulative_step
#print axioms CollatzConjecture.RankProfileWord.prefix_word
#print axioms CollatzConjecture.RankProfileWord.sum_word
#print axioms CollatzConjecture.RankProfileWord.positive_word
#print axioms CollatzConjecture.RankProfileWord.raw_cumulative
#print axioms CollatzConjecture.RankProfileWord.baseline_cumulative
#print axioms CollatzConjecture.RankProfileWord.excess_cumulative
#print axioms CollatzConjecture.RankProfileWord.rank_cumulative
#print axioms CollatzConjecture.RankProfileWord.height_cumulative
#print axioms CollatzConjecture.RankProfileWord.polynomial_word
#print axioms CollatzConjecture.RankProfileWord.binary_legal
#print axioms CollatzConjecture.RankProfilePhaseBounds.rotated_prefix_lower
#print axioms CollatzConjecture.RankProfilePhaseBounds.prefix_power_lower
#print axioms CollatzConjecture.RankProfilePhaseBounds.every_phase_lower
#print axioms CollatzConjecture.RankProfilePhaseBounds.binary_prefix_bounds
#print axioms CollatzConjecture.RankProfilePhaseBounds.upper_pow_of_defect
#print axioms CollatzConjecture.FractalCycleWords.heights_zero
#print axioms CollatzConjecture.FractalCycleWords.heights_le_one
#print axioms CollatzConjecture.FractalCycleWords.power_height
#print axioms CollatzConjecture.FractalCycleWords.strong_shape_range
#print axioms CollatzConjecture.FractalCycleWords.legal_heights
#print axioms CollatzConjecture.FractalCycleWords.polynomial_realization
#print axioms CollatzConjecture.FractalCycleWords.exists_actual_exponential_family
#print axioms CollatzConjecture.FractalCycleWords.no_integer_cycle_of_profile
