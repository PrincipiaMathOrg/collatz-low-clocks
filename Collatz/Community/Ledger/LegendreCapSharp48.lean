import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-48 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-48 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B48(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2352 B = 0`;
* `basis_abs_le`: the sharp bound `|B48(u)| ≤ B48(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B48/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B48(u)/2 du = 0` for every `p ≤ 47` and every real `c`;
* `moment_top`: the `p = 48` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp48

noncomputable def coeff : ℕ → ℝ
  | 0 => (3065857/611797249923114848257 : ℝ)
  | 1 => (-73580568/12485658161696221393 : ℝ)
  | 2 => (846176532/734450480099777729 : ℝ)
  | 3 => (-6205294568/69287781141488465 : ℝ)
  | 4 => (51193680186/13857556228297693 : ℝ)
  | 5 => (-68258240248/729345064647247 : ℝ)
  | 6 => (58950298396/37085342270199 : ℝ)
  | 7 => (-353701790376/18441345063323 : ℝ)
  | 8 => (2254848913647/13172389330945 : ℝ)
  | 9 => (-235801193584/202652143553 : ℝ)
  | 10 => (18615883704/3024658859 : ℝ)
  | 11 => (-77848240944/3024658859 : ℝ)
  | 12 => (3666764972/42600829 : ℝ)
  | 13 => (-3384706128/14589325 : ℝ)
  | 14 => (6205294568/12255033 : ℝ)
  | 15 => (-136516480496/152312553 : ℝ)
  | 16 => (8532280031/6640913 : ℝ)
  | 17 => (-167542953336/112895521 : ℝ)
  | 18 => (9307941852/6800935 : ℝ)
  | 19 => (-1509395976/1520209 : ℝ)
  | 20 => (377348994/681473 : ℝ)
  | 21 => (-12271512/53599 : ℝ)
  | 22 => (38916/589 : ℝ)
  | 23 => (-1128/95 : ℝ)
  | 24 => (1 : ℝ)
  | _ => 0

/-- The degree-48 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 25 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (3065857/1223594499846229696514 : ℝ)
  | 1 => (-12263428/12485658161696221393 : ℝ)
  | 2 => (423088266/3672252400498888645 : ℝ)
  | 3 => (-3102647284/485014467990419255 : ℝ)
  | 4 => (8532280031/41572668684893079 : ℝ)
  | 5 => (-3102647284/729345064647247 : ℝ)
  | 6 => (29475149198/482109449512587 : ℝ)
  | 7 => (-58950298396/92206725316615 : ℝ)
  | 8 => (132638171391/26344778661890 : ℝ)
  | 9 => (-6205294568/202652143553 : ℝ)
  | 10 => (3102647284/21172612013 : ℝ)
  | 11 => (-1692353064/3024658859 : ℝ)
  | 12 => (1833382486/1065020725 : ℝ)
  | 13 => (-564117688/131303925 : ℝ)
  | 14 => (3102647284/355395957 : ℝ)
  | 15 => (-68258240248/4721689143 : ℝ)
  | 16 => (775661821/39845478 : ℝ)
  | 17 => (-83771476668/3951343235 : ℝ)
  | 18 => (125782998/6800935 : ℝ)
  | 19 => (-251565996/19762717 : ℝ)
  | 20 => (4601817/681473 : ℝ)
  | 21 => (-142692/53599 : ℝ)
  | 22 => (2162/2945 : ℝ)
  | 23 => (-12/95 : ℝ)
  | 24 => (1/98 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (3065857/2447188999692459393028 : ℝ)
  | 1 => (-3065857/12485658161696221393 : ℝ)
  | 2 => (70514711/3672252400498888645 : ℝ)
  | 3 => (-775661821/970028935980838510 : ℝ)
  | 4 => (8532280031/415726686848930790 : ℝ)
  | 5 => (-775661821/2188035193941741 : ℝ)
  | 6 => (14737574599/3374766146588109 : ℝ)
  | 7 => (-14737574599/368826901266460 : ℝ)
  | 8 => (14737574599/52689557323780 : ℝ)
  | 9 => (-1551323642/1013260717765 : ℝ)
  | 10 => (141029422/21172612013 : ℝ)
  | 11 => (-70514711/3024658859 : ℝ)
  | 12 => (70514711/1065020725 : ℝ)
  | 13 => (-141029422/919127475 : ℝ)
  | 14 => (1551323642/5330939355 : ℝ)
  | 15 => (-8532280031/18886756572 : ℝ)
  | 16 => (775661821/1354746252 : ℝ)
  | 17 => (-2326985463/3951343235 : ℝ)
  | 18 => (62891499/129217765 : ℝ)
  | 19 => (-62891499/197627170 : ℝ)
  | 20 => (1533939/9540622 : ℝ)
  | 21 => (-3243/53599 : ℝ)
  | 22 => (47/2945 : ℝ)
  | 23 => (-1/380 : ℝ)
  | 24 => (1/4900 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-65231/61179724992311484825700 : ℝ)
  | 1 => (4500939/3598807352488910872100 : ℝ)
  | 2 => (-16503443/67902025518658695700 : ℝ)
  | 3 => (181537873/9700289359808385100 : ℝ)
  | 4 => (-544613619/714758163354302060 : ℝ)
  | 5 => (3449219587/181718177123975100 : ℝ)
  | 6 => (-313565417/992995503409700 : ℝ)
  | 7 => (47975508801/12908941544326100 : ℝ)
  | 8 => (-15991836267/496497751704850 : ℝ)
  | 9 => (313565417/1482082840910 : ℝ)
  | 10 => (-1138737567/1058630600650 : ℝ)
  | 11 => (448593587/104372031050 : ℝ)
  | 12 => (-19504069/1429753850 : ℝ)
  | 13 => (49510329/1429753850 : ℝ)
  | 14 => (-181537873/2573556930 : ℝ)
  | 15 => (181537873/1574539050 : ℝ)
  | 16 => (-4901522571/32540473700 : ℝ)
  | 17 => (148530987/952130900 : ℝ)
  | 18 => (-49510329/392053900 : ℝ)
  | 19 => (4014351/51372580 : ℝ)
  | 20 => (-1338117/37519300 : ℝ)
  | 21 => (32637/2886100 : ℝ)
  | 22 => (-207/93100 : ℝ)
  | 23 => (1/4900 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 25 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 25 t + (0 : ℝ) * t + (-65231/61179724992311484825700 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 24 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (70368744177664/1608766753466574727105400775 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (70368744177664/1608766753466574727105400775 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 25
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 25

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 25 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 25 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2352 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (70368744177664/1608766753466574727105400775 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2352)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (70368744177664/1608766753466574727105400775 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (70368744177664/1608766753466574727105400775 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(70368744177664/1608766753466574727105400775 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-65231/61179724992311484825700 : ℝ) := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_one : R 1 = 0 := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_neg_one : R (-1) = 0 := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_factor (t : ℝ) : R t = (t ^ 2 - 1) ^ 2 * Q (t ^ 2) := by
  simp only [R, Q, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc, Qc]
  norm_num
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  have hd : ∀ x, HasDerivAt F (basis x / 2) x := by
    intro x
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 25 x).add_const (0 : ℝ)
    convert h using 1
    · rfl
    · simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc, coeff]
      norm_num
      try ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((basis_continuous.div_const 2).intervalIntegrable _ _), F_neg_one, sub_zero]

theorem F_continuous : Continuous F := by
  unfold F; exact (continuous_mono _ _ _).add continuous_const

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = R t := by
  have hd : ∀ x, HasDerivAt R (F x) x := by
    intro x
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 25 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-65231/61179724992311484825700 : ℝ))
    convert h using 1
    · ext y; simp [R]
    · simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc, Rc]
      norm_num
      try ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (F_continuous.intervalIntegrable _ _), R_neg_one, sub_zero]

theorem integral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume (-1) 1) :
    ∫ u in (-1 : ℝ)..1, ∑ i ∈ Finset.range n, f i u
      = ∑ i ∈ Finset.range n, ∫ u in (-1 : ℝ)..1, f i u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [intervalIntegral.integral_congr
        (fun u _ => Finset.sum_range_succ (fun i => f i u) n),
      intervalIntegral.integral_add, ih, Finset.sum_range_succ]
    · have hint : ∀ m : ℕ, IntervalIntegrable
          (fun x => ∑ i ∈ Finset.range m, f i x)
          MeasureTheory.volume (-1) 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hfun : (fun x => ∑ i ∈ Finset.range (m + 1), f i x)
              = (fun x => (∑ i ∈ Finset.range m, f i x) + f m x) :=
            funext fun x => Finset.sum_range_succ _ _
          rw [hfun]
          exact ihm.add (hf m)
      exact hint n
    · exact hf n

theorem mono_eq_sum (p : ℕ) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 25, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 25, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
    intro u
    rw [basis, mono_eq, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun j u => (coeff j / 2) * u ^ (p + (2 * j + 0)))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · intro j
    exact IntervalIntegrable.const_mul
      ((continuous_id.pow _).intervalIntegrable _ _) _

theorem mono_sym (p : ℕ) (hp : Odd p) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  have h1 : (∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2)
      = ∫ u in (-1 : ℝ)..1, (-u) ^ p * basis (-u) / 2 := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ p * basis x / 2)
      (a := (-1 : ℝ)) (b := (1 : ℝ))
    simpa using h.symm
  have h2 : ∀ u : ℝ, (-u) ^ p * basis (-u) / 2 = -(u ^ p * basis u / 2) := by
    intro u; rw [basis_even, hp.neg_pow]; ring
  rw [intervalIntegral.integral_congr (fun u _ => h2 u),
    intervalIntegral.integral_neg] at h1
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_le (p : ℕ) (hp : p ≤ 47) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 23 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 48 * basis u / 2 = (4951760157141521099596496896/251048655304760134193016160220151596401393008816948260625 : ℝ) := by
  rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]

theorem moment_sum (p : ℕ) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2
      = ∑ i ∈ Finset.range (p + 1),
          ((-c) ^ (p - i) * (p.choose i : ℝ))
            * ∫ u in (-1 : ℝ)..1, u ^ i * basis u / 2 := by
  have hexp : ∀ u : ℝ, (u - c) ^ p * basis u / 2
      = ∑ i ∈ Finset.range (p + 1),
          ((-c) ^ (p - i) * (p.choose i : ℝ)) * (u ^ i * basis u / 2) := by
    intro u
    rw [show u - c = u + (-c) by ring, add_pow, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun i u =>
      ((-c) ^ (p - i) * (p.choose i : ℝ)) * (u ^ i * basis u / 2))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
  · intro i
    apply IntervalIntegrable.const_mul
    exact (((continuous_id.pow i).mul basis_continuous).div_const 2).intervalIntegrable _ _

/-- Moment neutrality: every centred moment of order `p ≤ 47` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 47) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-48 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 48 * basis u / 2 = (4951760157141521099596496896/251048655304760134193016160220151596401393008816948260625 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 48]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp48
