import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-51 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-51 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B51(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2652 B = 0`;
* `basis_abs_le`: the sharp bound `|B51(u)| ≤ B51(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B51/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B51(u)/2 du = 0` for every `p ≤ 50` and every real `c`;
* `moment_top`: the `p = 51` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp51

noncomputable def coeff : ℕ → ℝ
  | 0 => (-2553858881/79149524888912746521143 : ℝ)
  | 1 => (63846472025/4480161786164872444593 : ℝ)
  | 2 => (-255385888100/135762478368632498321 : ℝ)
  | 3 => (839125060900/7145393598349078859 : ℝ)
  | 4 => (-4615187834950/1089975294663418809 : ℝ)
  | 5 => (587387542630/5956149151166223 : ℝ)
  | 6 => (-41117127984100/25809979655053633 : ℝ)
  | 7 => (111603633099700/5956149151166223 : ℝ)
  | 8 => (-4923689695575/29632582841623 : ℝ)
  | 9 => (33774783701225/29632582841623 : ℝ)
  | 10 => (-7719950560280/1252080965139 : ℝ)
  | 11 => (1678250121800/62889911491 : ℝ)
  | 12 => (-5873875426300/62889911491 : ℝ)
  | 13 => (41117127984100/154366146387 : ℝ)
  | 14 => (-11747750852600/18888684579 : ℝ)
  | 15 => (77535155627160/65061024661 : ℝ)
  | 16 => (-1468468856575/783867767 : ℝ)
  | 17 => (1888031387025/783867767 : ℝ)
  | 18 => (-68037167100/27029923 : ℝ)
  | 19 => (158753389900/75015629 : ℝ)
  | 20 => (-8131271190/5770433 : ℝ)
  | 21 => (135070950/186143 : ℝ)
  | 22 => (-90047300/323301 : ℝ)
  | 23 => (83300/1111 : ℝ)
  | 24 => (-1275/101 : ℝ)
  | 25 => (1 : ℝ)
  | _ => 0

/-- The degree-51 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 26 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-2553858881/316598099555650986084572 : ℝ)
  | 1 => (63846472025/35841294289318979556744 : ℝ)
  | 2 => (-63846472025/407287435105897494963 : ℝ)
  | 3 => (209781265225/28581574393396315436 : ℝ)
  | 4 => (-461518783495/2179950589326837618 : ℝ)
  | 5 => (293693771315/71473789813994676 : ℝ)
  | 6 => (-1468468856575/25809979655053633 : ℝ)
  | 7 => (27900908274925/47649193209329784 : ℝ)
  | 8 => (-1641229898525/355590994099476 : ℝ)
  | 9 => (6754956740245/237060662732984 : ℝ)
  | 10 => (-1929987640070/13772890616529 : ℝ)
  | 11 => (209781265225/377339468946 : ℝ)
  | 12 => (-1468468856575/817568849383 : ℝ)
  | 13 => (1468468856575/308732292774 : ℝ)
  | 14 => (-587387542630/56666053737 : ℝ)
  | 15 => (9691894453395/520488197288 : ℝ)
  | 16 => (-86380520975/3135471068 : ℝ)
  | 17 => (209781265225/6270942136 : ℝ)
  | 18 => (-17009291775/513568537 : ℝ)
  | 19 => (7937669495/300062516 : ℝ)
  | 20 => (-193601695/11540866 : ℝ)
  | 21 => (67535475/8190292 : ℝ)
  | 22 => (-978775/323301 : ℝ)
  | 23 => (20825/26664 : ℝ)
  | 24 => (-51/404 : ℝ)
  | 25 => (1/104 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-2553858881/949794298666952958253716 : ℝ)
  | 1 => (12769294405/35841294289318979556744 : ℝ)
  | 2 => (-9120924575/407287435105897494963 : ℝ)
  | 3 => (209781265225/257234169540566838924 : ℝ)
  | 4 => (-41956253045/2179950589326837618 : ℝ)
  | 5 => (293693771315/929159267581930788 : ℝ)
  | 6 => (-293693771315/77429938965160899 : ℝ)
  | 7 => (1641229898525/47649193209329784 : ℝ)
  | 8 => (-86380520975/355590994099476 : ℝ)
  | 9 => (964993820035/711181988198952 : ℝ)
  | 10 => (-83912506090/13772890616529 : ℝ)
  | 11 => (8391250609/377339468946 : ℝ)
  | 12 => (-1468468856575/22074358933341 : ℝ)
  | 13 => (1468468856575/8953236490446 : ℝ)
  | 14 => (-587387542630/1756647665847 : ℝ)
  | 15 => (293693771315/520488197288 : ℝ)
  | 16 => (-2468014885/3135471068 : ℝ)
  | 17 => (5669763925/6270942136 : ℝ)
  | 18 => (-5669763925/6676390981 : ℝ)
  | 19 => (193601695/300062516 : ℝ)
  | 20 => (-4502365/11540866 : ℝ)
  | 21 => (4502365/24570876 : ℝ)
  | 22 => (-20825/323301 : ℝ)
  | 23 => (425/26664 : ℝ)
  | 24 => (-1/404 : ℝ)
  | 25 => (1/5512 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (150226993/24694651765340776914596616 : ℝ)
  | 1 => (-751134965/280621042787963374029507 : ℝ)
  | 2 => (3455220839/9846352378525030667702 : ℝ)
  | 3 => (-5429632747/250330992674365186467 : ℝ)
  | 4 => (38007429229/49245441181842331764 : ℝ)
  | 5 => (-24186545873/1367928921717842549 : ℝ)
  | 6 => (2297721857935/8207573530307055294 : ℝ)
  | 7 => (-65649195941/20416849577878247 : ℝ)
  | 8 => (4529794519929/163334796623025976 : ℝ)
  | 9 => (-158940158594/862683784980771 : ℝ)
  | 10 => (11352868471/11817586095627 : ℝ)
  | 11 => (-172761041950/43331149017299 : ℝ)
  | 12 => (24186545873/1818090168558 : ℝ)
  | 13 => (-48373091746/1346307276717 : ℝ)
  | 14 => (114022287687/1446033741659 : ℝ)
  | 15 => (-76014858458/540084891463 : ℝ)
  | 16 => (881081313945/4320679131704 : ℝ)
  | 17 => (-4442426793/18623616947 : ℝ)
  | 18 => (93384347/418508246 : ℝ)
  | 19 => (-653690429/3975828337 : ℝ)
  | 20 => (47831007/513010108 : ℝ)
  | 21 => (-264845/6750133 : ℝ)
  | 22 => (52969/4592874 : ℝ)
  | 23 => (-147/69589 : ℝ)
  | 24 => (1/5512 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 26 t + (150226993/24694651765340776914596616 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 26 t + (150226993/24694651765340776914596616 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 25 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (140737488355328/24975553429171528252000152507 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-140737488355328/24975553429171528252000152507 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 26
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 26

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 26 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 26 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2652 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (140737488355328/24975553429171528252000152507 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2652)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (140737488355328/24975553429171528252000152507 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (140737488355328/24975553429171528252000152507 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(140737488355328/24975553429171528252000152507 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_even (t : ℝ) : F (-t) = F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_odd (t : ℝ) : R (-t) = -R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (0 : ℝ) := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_one : R 1 = 0 := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

theorem R_neg_one : R (-1) = 0 := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_factor (t : ℝ) : R t = t * (t ^ 2 - 1) ^ 2 * Q (t ^ 2) := by
  simp only [R, Q, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc, Qc]
  norm_num
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  have hd : ∀ x, HasDerivAt F (basis x / 2) x := by
    intro x
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 26 x).add_const (150226993/24694651765340776914596616 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 26 x).add
      ((hasDerivAt_id x).const_mul (150226993/24694651765340776914596616 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 26, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 26, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
    intro u
    rw [basis, mono_eq, Finset.mul_sum, Finset.sum_div]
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 50) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 24 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 51 * basis u / 2 = (19807040628566084398385987584/64249161716620373460843064181220845545337380321779613660047 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 50` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 50) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-51 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 51 * basis u / 2 = (19807040628566084398385987584/64249161716620373460843064181220845545337380321779613660047 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 51]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp51
