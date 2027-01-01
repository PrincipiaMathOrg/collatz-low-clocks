import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-54 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-54 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B54(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2970 B = 0`;
* `basis_abs_le`: the sharp bound `|B54(u)| ≤ B54(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B54/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B54(u)/2 du = 0` for every `p ≤ 53` and every real `c`;
* `moment_top`: the `p = 54` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp54

noncomputable def coeff : ℕ → ℝ
  | 0 => (-19336360099/246879315226615296059297265 : ℝ)
  | 1 => (174027240891/1496238274100698763995741 : ℝ)
  | 2 => (-2262354131583/78749382847405198105039 : ℝ)
  | 3 => (3770590219305/1334735302498393188221 : ℝ)
  | 4 => (-3231934473690/21880906598334314561 : ℝ)
  | 5 => (104068290052818/21880906598334314561 : ℝ)
  | 6 => (-2254812951144390/21880906598334314561 : ℝ)
  | 7 => (520341450264090/326580695497527083 : ℝ)
  | 8 => (-5983926678037035/326580695497527083 : ℝ)
  | 9 => (743102005769305/4599728105598973 : ℝ)
  | 10 => (-70399137388671/63009974049301 : ℝ)
  | 11 => (4274233341455025/693109714542311 : ℝ)
  | 12 => (-1734471500880300/63009974049301 : ℝ)
  | 13 => (80052530809860/797594608219 : ℝ)
  | 14 => (-240157592429580/797594608219 : ℝ)
  | 15 => (208136580105636/278677634197 : ℝ)
  | 16 => (-13268706981734295/8639006660107 : ℝ)
  | 17 => (780512175396135/297896781383 : ℝ)
  | 18 => (-12389082149145/3347154847 : ℝ)
  | 19 => (274234007571615/63595942093 : ℝ)
  | 20 => (-8437969463742/2051482003 : ℝ)
  | 21 => (343006888770/107972737 : ℝ)
  | 22 => (-23930713170/12244331 : ℝ)
  | 23 => (1040465790/1113121 : ℝ)
  | 24 => (-3689595/11021 : ℝ)
  | 25 => (316251/3745 : ℝ)
  | 26 => (-1431/107 : ℝ)
  | 27 => (1 : ℝ)
  | _ => 0

/-- The degree-54 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 28 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-19336360099/493758630453230592118594530 : ℝ)
  | 1 => (58009080297/2992476548201397527991482 : ℝ)
  | 2 => (-2262354131583/787493828474051981050390 : ℝ)
  | 3 => (538655745615/2669470604996786376442 : ℝ)
  | 4 => (-179551915205/21880906598334314561 : ℝ)
  | 5 => (52034145026409/240689972581677460171 : ℝ)
  | 6 => (-86723575044015/21880906598334314561 : ℝ)
  | 7 => (17344715008803/326580695497527083 : ℝ)
  | 8 => (-351995686943355/653161390995054166 : ℝ)
  | 9 => (39110631882595/9199456211197946 : ℝ)
  | 10 => (-3352339875651/126019948098602 : ℝ)
  | 11 => (185836232237175/1386219429084622 : ℝ)
  | 12 => (-34689430017606/63009974049301 : ℝ)
  | 13 => (4447362822770/2392783824657 : ℝ)
  | 14 => (-120078796214790/23130243638351 : ℝ)
  | 15 => (104068290052818/8639006660107 : ℝ)
  | 16 => (-4422902327244765/190058146522354 : ℝ)
  | 17 => (22300347868461/595793562766 : ℝ)
  | 18 => (-334840058085/6694309694 : ℝ)
  | 19 => (7031641219785/127191884186 : ℝ)
  | 20 => (-102902066631/2051482003 : ℝ)
  | 21 => (3988452195/107972737 : ℝ)
  | 22 => (-265896813/12244331 : ℝ)
  | 23 => (11068785/1113121 : ℝ)
  | 24 => (-527085/154294 : ℝ)
  | 25 => (6201/7490 : ℝ)
  | 26 => (-27/214 : ℝ)
  | 27 => (1/110 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-19336360099/987517260906461184237189060 : ℝ)
  | 1 => (58009080297/11969906192805590111965928 : ℝ)
  | 2 => (-754118043861/1574987656948103962100780 : ℝ)
  | 3 => (538655745615/21355764839974291011536 : ℝ)
  | 4 => (-35910383041/43761813196668629122 : ℝ)
  | 5 => (17344715008803/962759890326709840684 : ℝ)
  | 6 => (-12389082149145/43761813196668629122 : ℝ)
  | 7 => (17344715008803/5225291127960433328 : ℝ)
  | 8 => (-39110631882595/1306322781990108332 : ℝ)
  | 9 => (7822126376519/36797824844791784 : ℝ)
  | 10 => (-3352339875651/2772438858169244 : ℝ)
  | 11 => (61945410745725/11089755432676976 : ℝ)
  | 12 => (-1334208846831/63009974049301 : ℝ)
  | 13 => (317668773055/4785567649314 : ℝ)
  | 14 => (-4002626540493/23130243638351 : ℝ)
  | 15 => (52034145026409/138224106561712 : ℝ)
  | 16 => (-260170725132045/380116293044708 : ℝ)
  | 17 => (2477816429829/2383174251064 : ℝ)
  | 18 => (-334840058085/254383768372 : ℝ)
  | 19 => (1406328243957/1017535073488 : ℝ)
  | 20 => (-4900098411/4102964006 : ℝ)
  | 21 => (3988452195/4750800428 : ℝ)
  | 22 => (-11560731/24488662 : ℝ)
  | 23 => (3689595/17809936 : ℝ)
  | 24 => (-105417/1542940 : ℝ)
  | 25 => (477/29960 : ℝ)
  | 26 => (-1/428 : ℝ)
  | 27 => (1/6160 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (52119569/3950069043625844736948756240 : ℝ)
  | 1 => (-677554397/34649728452858287166217160 : ℝ)
  | 2 => (3387771985/704740239719151603380688 : ℝ)
  | 3 => (-677554397/1444139835490064761026 : ℝ)
  | 4 => (46751253393/1925519780653419681368 : ℝ)
  | 5 => (-202588764703/262570879180011774732 : ℝ)
  | 6 => (1418121352921/86217303611347149912 : ℝ)
  | 7 => (-1792131380065/7184775300945595826 : ℝ)
  | 8 => (6810099244247/2428656439756257744 : ℝ)
  | 9 => (-400594073191/16634633149015464 : ℝ)
  | 10 => (1792131380065/11089755432676976 : ℝ)
  | 11 => (-1792131380065/2079329143626933 : ℝ)
  | 12 => (389593778275/105282488284908 : ℝ)
  | 13 => (-226563766443/17547081380818 : ℝ)
  | 14 => (15583751131/422821238092 : ℝ)
  | 15 => (-264923769227/3065453976167 : ℝ)
  | 16 => (794771307681/4766348502128 : ℝ)
  | 17 => (-77918755655/294549626536 : ℝ)
  | 18 => (202588764703/589099253072 : ℝ)
  | 19 => (-16426116057/45132604066 : ℝ)
  | 20 => (2948277241/9501600856 : ℝ)
  | 21 => (-10272743/48977324 : ℝ)
  | 22 => (10750545/97954648 : ℝ)
  | 23 => (-10387/242462 : ℝ)
  | 24 => (221/18832 : ℝ)
  | 25 => (-663/329560 : ℝ)
  | 26 => (1/6160 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 28 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 28 t + (0 : ℝ) * t + (52119569/3950069043625844736948756240 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 27 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (1125899906842624/1553611530721090058101157688645 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (1125899906842624/1553611530721090058101157688645 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 28
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 28

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 28 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 28 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2970 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (1125899906842624/1553611530721090058101157688645 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2970)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (1125899906842624/1553611530721090058101157688645 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (1125899906842624/1553611530721090058101157688645 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(1125899906842624/1553611530721090058101157688645 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (52119569/3950069043625844736948756240 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 28 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 28 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (52119569/3950069043625844736948756240 : ℝ))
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
      = ∑ j ∈ Finset.range 28, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 28, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 53) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 26 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 54 * basis u / 2 = (1267650600228229401496703205376/263094257934458612755360436167354888609148223826327865051026725 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 53` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 53) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-54 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 54 * basis u / 2 = (1267650600228229401496703205376/263094257934458612755360436167354888609148223826327865051026725 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 54]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp54
