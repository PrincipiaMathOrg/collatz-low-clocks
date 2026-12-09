import Collatz.Ledger.ShortcutIncomingGlobal

/-! # Root defect in the incoming sum of a stopped ancestor cone -/

namespace CollatzConjecture

open Erdos1135.Tao Function

private theorem shortcutHits_iff_syracuse_of_ne_odd {x a : ℕ} (hx : Odd x) (ha : Odd a)
    (hne : x ≠ a) :
    (∃ t : ℕ, shortcutStep^[t] x = a) ↔ ∃ t : ℕ, shortcutStep^[t] (syracuse x) = a := by
  obtain ⟨hfinish, hcount⟩ := shortcut_syracuse_return hx
  constructor
  · rintro ⟨t, ht⟩
    have htpos : 0 < t := by
      by_contra! h
      have hz : t = 0 := by omega
      subst t
      exact hne ht
    let e := syracuseExponent x
    have hle : e ≤ t := by
      by_contra! h
      let j := e - t - 1
      have heq : t + (j+1) = e := by dsimp [j]; omega
      have hprefix : 1 ≤ shortcutOddCount t x := by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
        rw [shortcutOddCount, ite_eq_right (Nat.not_even_iff_odd.mpr hx)]
        omega
      have hsplit := shortcutOddCount_add t (j+1) x
      rw [heq, show e = syracuseExponent x from rfl, hcount, ht] at hsplit
      rw [shortcutOddCount, ite_eq_right (Nat.not_even_iff_odd.mpr ha)] at hsplit
      omega
    refine ⟨t-e, ?_⟩
    rw [← hfinish, ← iterate_add_apply, show t - e + syracuseExponent x = t from Nat.sub_add_cancel hle, ht]
  · rintro ⟨t, ht⟩
    refine ⟨t + syracuseExponent x, ?_⟩
    rw [iterate_add_apply, hfinish, ht]

/-- Restricting the stationary profile commutes with the physical odd
transport except at the root, whose outgoing term is deleted. -/
theorem shortcutIncomingCone_transport_with_root_deleted {p : ℕ → ℝ} {a x : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (hnp : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a) (hx : Odd x) (s : ℝ) :
    let v := shortcutDirichletAncestorProfile p a
    (3 : ℝ)^s * stationaryDirichletTerm v s (syracuse x) *
      shortcutIncomingWeight s ((2 : ℝ)^(-s)) (syracuse x) (syracuseExponent x) =
      (if x = a then 0 else stationaryDirichletTerm v s x) := by
  classical
  let v := shortcutDirichletAncestorProfile p a
  change (3 : ℝ)^s * stationaryDirichletTerm v s (syracuse x) *
    shortcutIncomingWeight s ((2 : ℝ)^(-s)) (syracuse x) (syracuseExponent x) =
    (if x = a then 0 else stationaryDirichletTerm v s x)
  by_cases hxeq : x = a
  · subst x
    have hno : ¬ ∃ t : ℕ, shortcutStep^[t] (syracuse a) = a := by
      rintro ⟨t, ht⟩
      have he := syracuseExponent_pos_of_odd ha
      apply hnp (t + syracuseExponent a) (by omega)
      rw [iterate_add_apply, (shortcut_syracuse_return ha).1, ht]
    simp [stationaryDirichletTerm, v, shortcutDirichletAncestorProfile, hno]
  · have hh := shortcutHits_iff_syracuse_of_ne_odd hx ha hxeq
    by_cases ht : ∃ t : ℕ, shortcutStep^[t] (syracuse x) = a
    · have hxhit := hh.mpr ht
      simpa only [hxeq, ite_false, v, stationaryDirichletTerm, shortcutDirichletAncestorProfile, ht, hxhit,
        ite_true] using (stationaryDirichletTerm_syracuse_exact_incomingWeight hp s hx).symm
    · have hxhit : ¬ ∃ t : ℕ, shortcutStep^[t] x = a := fun h => ht (hh.mp h)
      simp [hxeq, v, stationaryDirichletTerm, shortcutDirichletAncestorProfile, ht, hxhit]

/-- The exact incoming sum of an ancestor cone is the signed odd-source
sum with just the root removed. This formula holds before choosing a
particular Mellin exponent or root residue. -/
theorem shortcutIncomingCone_eq_odd_sum_sub_root {p : ℕ → ℝ} {a : ℕ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (hnp : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a) (hs : 1 < s) :
    let v := shortcutDirichletAncestorProfile p a
    let c := shortcutIncomingCoefficient ((2 : ℝ)^(-s))
    (3 : ℝ)^s * (∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
      stationaryDirichletTerm v s y.val * shortcutIncomingTotal s y.val) =
      (∑' x : {x : ℕ // Odd x}, c (x.val % 3) * stationaryDirichletTerm v s x.val) -
        c (a % 3) * stationaryDirichletTerm p s a := by
  classical
  let v := shortcutDirichletAncestorProfile p a
  let q := (2 : ℝ)^(-s)
  let c := shortcutIncomingCoefficient q
  let f := fun n : ℕ => c (n % 3) * stationaryDirichletTerm v s n
  let g := fun n : ℕ => if n = a then 0 else f n
  have hv (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    unfold v shortcutDirichletAncestorProfile
    split_ifs <;> simp [hbound n]
  have hf_abs : Summable (fun x : {x : ℕ // Odd x} => |f x.val|) :=
    stationaryDirichletOdd_weight_abs_summable hv hs c
  have hf : Summable (fun x : {x : ℕ // Odd x} => f x.val) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hf_abs)
  have hg_abs : Summable (fun x : {x : ℕ // Odd x} => |g x.val|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hf_abs
    intro x
    by_cases hx : x.val = a <;> simp [g, hx]
  have hroot (x : {x : ℕ // Odd x}) : x.val = a ↔ x = (⟨a,ha⟩ : {x : ℕ // Odd x}) := by
    constructor
    · intro h
      apply Subtype.ext
      exact h
    · intro h
      exact congrArg (fun n : {n : ℕ // Odd n} => n.val) h
  have hdelete : (∑' x : {x : ℕ // Odd x}, g x.val) =
      (∑' x : {x : ℕ // Odd x}, f x.val) - f a := by
    have h := hf.tsum_eq_add_tsum_ite (⟨a,ha⟩ : {x : ℕ // Odd x})
    have heq : (∑' x : {x : ℕ // Odd x}, if x = ⟨a,ha⟩ then 0 else f x.val) =
        ∑' x : {x : ℕ // Odd x}, g x.val := by
      apply tsum_congr
      intro x
      simp only [g, hroot]
    rw [heq] at h
    linarith only [h]
  have hfa : f a = c (a % 3) * stationaryDirichletTerm p s a := by
    have hr : ∃ t : ℕ, shortcutStep^[t] a = a := ⟨0,rfl⟩
    simp only [f, v, stationaryDirichletTerm, shortcutDirichletAncestorProfile, hr, ite_true]
  have hterm (y : {y : ℕ // Odd y ∧ y % 3 ≠ 0}) (k : ℕ) :
      g (shortcutIncomingPredecessor y.val (shortcutIncomingBaseExponent y.val + 2*k)) =
        (3 : ℝ)^s * stationaryDirichletTerm v s y.val * shortcutIncomingTerm s y.val k := by
    let e := shortcutIncomingBaseExponent y.val + 2*k
    let x := shortcutIncomingPredecessor y.val e
    have hodd : Odd x ∧ syracuse x = y.val ∧ syracuseExponent x = e :=
      shortcutIncomingPredecessor_odd_hit y.property.1 y.property.2 k
    have ht := shortcutIncomingCone_transport_with_root_deleted hp ha hnp hodd.1 s
    change (3 : ℝ)^s * stationaryDirichletTerm v s (syracuse x) *
      shortcutIncomingWeight s q (syracuse x) (syracuseExponent x) =
        (if x = a then 0 else stationaryDirichletTerm v s x) at ht
    rw [hodd.2.1, hodd.2.2] at ht
    have hg : g x = c (x % 3) * (if x = a then 0 else stationaryDirichletTerm v s x) := by
      by_cases hx : x = a <;> simp [g, f, hx]
    change g x = _
    rw [hg, ← ht]
    change _ = (3 : ℝ)^s * stationaryDirichletTerm v s y.val *
      (c (x % 3) * shortcutIncomingWeight s q y.val e)
    ring
  have hGrouped : (∑' x : {x : ℕ // Odd x}, g x.val) =
      (3 : ℝ)^s * ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        stationaryDirichletTerm v s y.val * shortcutIncomingTotal s y.val := by
    rw [tsum_odd_eq_tsum_shortcutIncoming g hg_abs]
    calc
      _ = ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        (3 : ℝ)^s * stationaryDirichletTerm v s y.val * shortcutIncomingTotal s y.val := by
          apply tsum_congr
          intro y
          unfold shortcutIncomingTotal
          rw [← tsum_mul_left]
          exact tsum_congr (hterm y)
      _ = _ := by simp_rw [mul_assoc]; rw [tsum_mul_left]
  change _ = (∑' x : {x : ℕ // Odd x}, f x.val) - c (a % 3) * stationaryDirichletTerm p s a
  rw [← hGrouped, hdelete, hfa]

/-- Exact stopped-cone charge, with the root subtraction for each residue.
Multiplying by `3^s` keeps the identity free of an extra normalization
division. -/
theorem shortcutIncomingCone_eq_proper_terms_sub_root {p : ℕ → ℝ} {a : ℕ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (hnp : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a) (hs : 1 < s) :
    let v := shortcutDirichletAncestorProfile p a
    let q := (2 : ℝ)^(-s)
    (3 : ℝ)^s * (∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
      stationaryDirichletTerm v s y.val * shortcutIncomingTotal s y.val) =
      3*(1-q^2) * (∑' k : ℕ, if 2*k+1 = a then 0 else shortcutDirichletOddCoefficient s (2*k+1) *
        stationaryDirichletTerm v s (2*k+1)) -
      (if a % 3 = 0 then 0 else if a % 3 = 1 then 3*q else 3) * stationaryDirichletTerm p s a := by
  classical
  let v := shortcutDirichletAncestorProfile p a
  let q := (2 : ℝ)^(-s)
  let c := shortcutIncomingCoefficient q
  let proper := ∑' k : ℕ, if 2*k+1 = a then 0 else shortcutDirichletOddCoefficient s (2*k+1) *
    stationaryDirichletTerm v s (2*k+1)
  let V := stationaryDirichletTerm p s a
  have hv (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    unfold v shortcutDirichletAncestorProfile
    split_ifs <;> simp [hbound n]
  have hself : ∃ t : ℕ, shortcutStep^[t] a = a := ⟨0,rfl⟩
  have hroot : v a = p a := by simp [v, shortcutDirichletAncestorProfile, hself]
  have hdef (n : ℕ) : shortcutDirichletDefect v n = if n = a then v a else 0 := by
    rw [hroot]
    exact shortcutDirichletAncestorProfile_defect hp hnp n
  have hdouble (n : ℕ) : v (2*n) = v n := by
    have he := even_two_mul n
    have hne : 2*n ≠ a := fun h => (Nat.not_even_iff_odd.mpr ha) (h ▸ he)
    have ht : shortcutStep (2*n) = n := by rw [shortcutStep, ite_eq_left he]; omega
    have hγ : shortcutSurvival 1 (2*n) = 1 := by
      simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
    have h := hdef (2*n)
    rw [shortcutDirichletDefect, ite_eq_right hne, ht, hγ, one_mul] at h
    exact sub_eq_zero.mp h
  have hq : (1 : ℝ)/(2 : ℝ)^s = q := by
    dsimp [q]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hq₁ : q < 1 := by
    rw [← hq]
    exact (div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by linarith only [hs]))
  have hd := stationaryDirichletContrast_mul_eq_odd_weighted_of_even_profile hv hdouble hs c
    (by simp [c, shortcutIncomingCoefficient, hq])
    (by simp [c, shortcutIncomingCoefficient, hq])
    (by simp [c, shortcutIncomingCoefficient, hq])
  rw [hq] at hd
  have hcontrast := stationaryDirichletContrast_eq_of_single_odd_defect hv hdouble hs ha hdef
  have hrv : stationaryDirichletTerm v s a = V := by simp [V, stationaryDirichletTerm, hroot]
  rw [hq, hrv] at hcontrast
  have hscale : (3 : ℝ)*(1-q^2)*(1/(3*(1-q))) = 1+q := by
    field_simp [show 1-q ≠ 0 by linarith only [hq₁]]
    ring
  have hcoeff : 1+q+c (a % 3) = if a % 3 = 0 then 0 else if a % 3 = 1 then 3*q else 3 := by
    unfold c shortcutIncomingCoefficient
    split_ifs <;> ring
  change _ = 3*(1-q^2)*proper - (if a % 3 = 0 then 0 else if a % 3 = 1 then 3*q else 3)*V
  calc
    _ = (∑' x : {x : ℕ // Odd x}, c (x.val % 3) * stationaryDirichletTerm v s x.val) -
        c (a % 3)*V := shortcutIncomingCone_eq_odd_sum_sub_root hbound hp ha hnp hs
    _ = 3*(1-q^2)*stationaryDirichletContrast v s - c (a % 3)*V := by rw [← hd]
    _ = 3*(1-q^2)*proper - (3*(1-q^2)*(1/(3*(1-q))) + c (a % 3))*V := by rw [hcontrast]; ring
    _ = _ := by rw [hscale, hcoeff]

/-- At three halves, a root in residue two has the exact subtraction `8/7`
inside the common normalization. -/
theorem shortcutIncomingCone_threeHalves_eq_of_root_residue_two {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (ha₂ : a % 3 = 2) (hnp : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a) :
    let s : ℝ := 3/2
    let v := shortcutDirichletAncestorProfile p a
    (3 : ℝ)^s * (∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
      stationaryDirichletTerm v s y.val * shortcutIncomingTotal s y.val) =
      (21/8 : ℝ) * ((∑' k : ℕ, if 2*k+1 = a then 0 else shortcutDirichletOddCoefficient s (2*k+1) *
        stationaryDirichletTerm v s (2*k+1)) - (8/7 : ℝ)*stationaryDirichletTerm p s a) := by
  dsimp
  have h := shortcutIncomingCone_eq_proper_terms_sub_root (s := (3/2 : ℝ)) hbound hp ha hnp (by norm_num)
  dsimp at h
  have hq₂ : ((2 : ℝ)^(-(3/2 : ℝ)))^2 = 1/8 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show -(3/2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [hq₂, ha₂] at h
  norm_num at h
  linarith only [h]

#print axioms shortcutIncomingCone_transport_with_root_deleted
#print axioms shortcutIncomingCone_eq_odd_sum_sub_root
#print axioms shortcutIncomingCone_eq_proper_terms_sub_root
#print axioms shortcutIncomingCone_threeHalves_eq_of_root_residue_two

end CollatzConjecture
