import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-47 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-47 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B47(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2256 B = 0`;
* `basis_abs_le`: the sharp bound `|B47(u)| ≤ B47(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B47/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B47(u)/2 du = 0` for every `p ≤ 46` and every real `c`;
* `moment_top`: the `p = 47` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

namespace LegendreCapSharp47

noncomputable def coeff : ℕ → ℝ
  | 0 => (-15329285/32199855259111307803 : ℝ)
  | 1 => (352573555/1971419709741508641 : ℝ)
  | 2 => (-775661821/38655288426304091 : ℝ)
  | 3 => (775661821/729345064647247 : ℝ)
  | 4 => (-213307000775/6564105581825223 : ℝ)
  | 5 => (1400069586905/2188035193941741 : ℝ)
  | 6 => (-1400069586905/160703149837529 : ℝ)
  | 7 => (4760236595477/55324035189969 : ℝ)
  | 8 => (-1680083504286/2634477866189 : ℝ)
  | 9 => (736878729950/202652143553 : ℝ)
  | 10 => (-147375745990/9073976577 : ℝ)
  | 11 => (174171336170/3024658859 : ℝ)
  | 12 => (-34834267234/213004145 : ℝ)
  | 13 => (29475149198/78782355 : ℝ)
  | 14 => (-736878729950/1066187871 : ℝ)
  | 15 => (1621133205890/1573896381 : ℝ)
  | 16 => (-73687872995/59768217 : ℝ)
  | 17 => (132638171391/112895521 : ℝ)
  | 18 => (-1194938481/1360187 : ℝ)
  | 19 => (524095825/1040143 : ℝ)
  | 20 => (-7669695/35867 : ℝ)
  | 21 => (178365/2821 : ℝ)
  | 22 => (-1081/93 : ℝ)
  | 23 => (1 : ℝ)
  | _ => 0

/-- The degree-47 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 24 u

noncomputable def Fc : ℕ → ℝ
  | 0 => (-15329285/128799421036445231212 : ℝ)
  | 1 => (352573555/15771357677932069128 : ℝ)
  | 2 => (-775661821/463863461115649092 : ℝ)
  | 3 => (775661821/11669521034355952 : ℝ)
  | 4 => (-42661400155/26256422327300892 : ℝ)
  | 5 => (1400069586905/52512844654601784 : ℝ)
  | 6 => (-1400069586905/4499688195450812 : ℝ)
  | 7 => (4760236595477/1770369126079008 : ℝ)
  | 8 => (-280013917381/15806867197134 : ℝ)
  | 9 => (73687872995/810608574212 : ℝ)
  | 10 => (-6698897545/18147953154 : ℝ)
  | 11 => (87085668085/72591812616 : ℝ)
  | 12 => (-1339779509/426008290 : ℝ)
  | 13 => (14737574599/2205905940 : ℝ)
  | 14 => (-73687872995/6397127226 : ℝ)
  | 15 => (810566602945/50364684192 : ℝ)
  | 16 => (-73687872995/4064238756 : ℝ)
  | 17 => (14737574599/903164168 : ℝ)
  | 18 => (-62891499/5440748 : ℝ)
  | 19 => (104819165/16642288 : ℝ)
  | 20 => (-2556565/1004276 : ℝ)
  | 21 => (16215/22568 : ℝ)
  | 22 => (-47/372 : ℝ)
  | 23 => (1/96 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-15329285/386398263109335693636 : ℝ)
  | 1 => (70514711/15771357677932069128 : ℝ)
  | 2 => (-775661821/3247044227809543644 : ℝ)
  | 3 => (775661821/105025689309203568 : ℝ)
  | 4 => (-3878309105/26256422327300892 : ℝ)
  | 5 => (1400069586905/682666980509823192 : ℝ)
  | 6 => (-280013917381/13499064586352436 : ℝ)
  | 7 => (280013917381/1770369126079008 : ℝ)
  | 8 => (-14737574599/15806867197134 : ℝ)
  | 9 => (73687872995/17022780058452 : ℝ)
  | 10 => (-291256415/18147953154 : ℝ)
  | 11 => (17417133617/362959063080 : ℝ)
  | 12 => (-1339779509/11502223830 : ℝ)
  | 13 => (14737574599/63971272260 : ℝ)
  | 14 => (-73687872995/198310944006 : ℝ)
  | 15 => (73687872995/151094052576 : ℝ)
  | 16 => (-14737574599/28449671292 : ℝ)
  | 17 => (398312827/903164168 : ℝ)
  | 18 => (-20963833/70729724 : ℝ)
  | 19 => (2556565/16642288 : ℝ)
  | 20 => (-59455/1004276 : ℝ)
  | 21 => (1081/67704 : ℝ)
  | 22 => (-1/372 : ℝ)
  | 23 => (1/4704 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (326155/3091186104874685549088 : ℝ)
  | 1 => (-3587705/90917238378667222032 : ℝ)
  | 2 => (717541/163373294480983328 : ℝ)
  | 3 => (-197323775/857709796025162472 : ℝ)
  | 4 => (71233882775/10292517552301949664 : ℝ)
  | 5 => (-1295161505/9691636113278672 : ℝ)
  | 6 => (22017745585/12392583882553056 : ℝ)
  | 7 => (-4403549117/258178830886522 : ℝ)
  | 8 => (19427422575/158879280545552 : ℝ)
  | 9 => (-340831975/508142688312 : ℝ)
  | 10 => (20381752105/7113997636368 : ℝ)
  | 11 => (-80560285/8349762484 : ℝ)
  | 12 => (177232627/6862818480 : ℝ)
  | 13 => (-340831975/6176536632 : ℝ)
  | 14 => (3749151725/39804347184 : ℝ)
  | 15 => (-749830345/5857285266 : ℝ)
  | 16 => (204499185/1487564512 : ℝ)
  | 17 => (-122699511/1066386608 : ℝ)
  | 18 => (9211675/125457248 : ℝ)
  | 19 => (-484825/14059864 : ℝ)
  | 20 => (7095/631904 : ℝ)
  | 21 => (-55/24304 : ℝ)
  | 22 => (1/4704 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 24 t + (326155/3091186104874685549088 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 24 t + (326155/3091186104874685549088 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 23 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (4398046511104/50803160635786570329644235 : ℝ) := by
  simp only [basis, mono, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-4398046511104/50803160635786570329644235 : ℝ) := by
  simp only [basis, mono, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 24
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 24

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 24 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 24 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2256 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (4398046511104/50803160635786570329644235 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2256)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (4398046511104/50803160635786570329644235 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (4398046511104/50803160635786570329644235 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(4398046511104/50803160635786570329644235 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_even (t : ℝ) : F (-t) = F t := by
  simp only [F, mono, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_odd (t : ℝ) : R (-t) = -R t := by
  simp only [R, mono, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (0 : ℝ) := by
  simp only [R, mono, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_one : R 1 = 0 := by
  simp only [R, mono, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_neg_one : R (-1) = 0 := by
  simp only [R, mono, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_factor (t : ℝ) : R t = t * (t ^ 2 - 1) ^ 2 * Q (t ^ 2) := by
  simp only [R, Q, mono, Finset.sum_range_succ, Finset.sum_range_zero, Rc, Qc]
  norm_num
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  have hd : ∀ x, HasDerivAt F (basis x / 2) x := by
    intro x
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 24 x).add_const (326155/3091186104874685549088 : ℝ)
    convert h using 1
    · rfl
    · simp only [basis, mono, Finset.sum_range_succ, Finset.sum_range_zero, Fc, coeff]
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 24 x).add
      ((hasDerivAt_id x).const_mul (326155/3091186104874685549088 : ℝ))).add_const (0 : ℝ))
    convert h using 1
    · ext y; simp [R]
    · simp only [F, mono, Finset.sum_range_succ, Finset.sum_range_zero, Fc, Rc]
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
      = ∑ j ∈ Finset.range 24, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 24, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
    intro u
    rw [basis, mono, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun j u => (coeff j / 2) * u ^ (p + (2 * j + 1)))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · intro j
    exact IntervalIntegrable.const_mul
      ((continuous_id.pow _).intervalIntegrable _ _) _

theorem mono_sym (p : ℕ) (hp : Even p) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  have h1 : (∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2)
      = ∫ u in (-1 : ℝ)..1, (-u) ^ p * basis (-u) / 2 := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ p * basis x / 2)
      (a := (-1 : ℝ)) (b := (1 : ℝ))
    simpa using h.symm
  have h2 : ∀ u : ℝ, (-u) ^ p * basis (-u) / 2 = -(u ^ p * basis u / 2) := by
    intro u; rw [basis_odd, hp.neg_pow]; ring
  rw [intervalIntegral.integral_congr (fun u _ => h2 u),
    intervalIntegral.integral_neg] at h1
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_le (p : ℕ) (hp : p ≤ 46) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 22 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 47 * basis u / 2 = (19342813113834066795298816/245191307405625741479885560714201233598756058529846375 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 46` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 46) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-47 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 47 * basis u / 2 = (19342813113834066795298816/245191307405625741479885560714201233598756058529846375 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 47]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp47
