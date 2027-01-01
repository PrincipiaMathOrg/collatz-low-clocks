import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-64 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-64 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B64(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4160 B = 0`;
* `basis_abs_le`: the sharp bound `|B64(u)| ≤ B64(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B64/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B64(u)/2 du = 0` for every `p ≤ 63` and every real `c`;
* `moment_top`: the `p = 64` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp64

noncomputable def coeff : ℕ → ℝ
  | 0 => (1076700625791/14071741911296502306089857301375 : ℝ)
  | 1 => (-34454420025312/216488337096869266247536266175 : ℝ)
  | 2 => (178014503464112/3231169210401033824590093525 : ℝ)
  | 3 => (-1068087020784672/140485617843523209764786675 : ℝ)
  | 4 => (1106232985812696/1978670673852439574151925 : ℝ)
  | 5 => (-10324841200918496/406576165860090323455875 : ℝ)
  | 6 => (46461785404133232/59631170992813247440195 : ℝ)
  | 7 => (-92923570808266464/5421015544801204312745 : ℝ)
  | 8 => (3871815450344436/13724089986838491931 : ℝ)
  | 9 => (-836312137274398176/233309529776254362827 : ℝ)
  | 10 => (506188925192398896/14054790950376768845 : ℝ)
  | 11 => (-48208469065942752/165350481769138457 : ℝ)
  | 12 => (319119105012599304/165350481769138457 : ℝ)
  | 13 => (-1276476420050397216/120761587808921345 : ℝ)
  | 14 => (449130592239954576/9289352908378565 : ℝ)
  | 15 => (-8641892085168781152/46446764541892825 : ℝ)
  | 16 => (5627683757075637726/9289352908378565 : ℝ)
  | 17 => (-1765547845357062816/1053431773115095 : ℝ)
  | 18 => (378331681147942032/95766524828645 : ℝ)
  | 19 => (-278770712424799392/35082786323365 : ℝ)
  | 20 => (23230892702066616/1703047879775 : ℝ)
  | 21 => (-278770712424799392/13964992614155 : ℝ)
  | 22 => (3241519911916272/130513949665 : ℝ)
  | 23 => (-720337758203616/27539640755 : ℝ)
  | 24 => (17242127191044/744314615 : ℝ)
  | 25 => (-2815041174048/164671375 : ℝ)
  | 26 => (3284214703056/316455425 : ℝ)
  | 27 => (-123932630304/24342725 : ℝ)
  | 28 => (30983157576/15751175 : ℝ)
  | 29 => (-74974368/130175 : ℝ)
  | 30 => (1906128/15875 : ℝ)
  | 31 => (-2016/127 : ℝ)
  | 32 => (1 : ℝ)
  | _ => 0

/-- The degree-64 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 33 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (1076700625791/28143483822593004612179714602750 : ℝ)
  | 1 => (-5742403337552/216488337096869266247536266175 : ℝ)
  | 2 => (89007251732056/16155846052005169122950467625 : ℝ)
  | 3 => (-76291930056048/140485617843523209764786675 : ℝ)
  | 4 => (184372164302116/5936012021557318722455775 : ℝ)
  | 5 => (-5162420600459248/4472337824460993558014625 : ℝ)
  | 6 => (23230892702066616/775205222906572216722535 : ℝ)
  | 7 => (-15487261801377744/27105077724006021563725 : ℝ)
  | 8 => (1935907725172218/233309529776254362827 : ℝ)
  | 9 => (-22008214138799952/233309529776254362827 : ℝ)
  | 10 => (12052117266485688/14054790950376768845 : ℝ)
  | 11 => (-1048010197085712/165350481769138457 : ℝ)
  | 12 => (159559552506299652/4133762044228461425 : ℝ)
  | 13 => (-23638452223155504/120761587808921345 : ℝ)
  | 14 => (7743630900688872/9289352908378565 : ℝ)
  | 15 => (-139385356212399696/46446764541892825 : ℝ)
  | 16 => (937947292845939621/102182881992164215 : ℝ)
  | 17 => (-126110560382647344/5267158865575475 : ℝ)
  | 18 => (189165840573971016/3543361418659865 : ℝ)
  | 19 => (-46461785404133232/456076222203745 : ℝ)
  | 20 => (11615446351033308/69824963070775 : ℝ)
  | 21 => (-3241519911916272/13964992614155 : ℝ)
  | 22 => (180084439550904/652569748325 : ℝ)
  | 23 => (-7663167640464/27539640755 : ℝ)
  | 24 => (175940073378/744314615 : ℝ)
  | 25 => (-469173529008/2799413375 : ℝ)
  | 26 => (30983157576/316455425 : ℝ)
  | 27 => (-61966315152/1338849875 : ℝ)
  | 28 => (271782084/15751175 : ℝ)
  | 29 => (-635376/130175 : ℝ)
  | 30 => (15624/15875 : ℝ)
  | 31 => (-16/127 : ℝ)
  | 32 => (1/130 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (1076700625791/56286967645186009224359429205500 : ℝ)
  | 1 => (-1435600834388/216488337096869266247536266175 : ℝ)
  | 2 => (44503625866028/48467538156015507368851402875 : ℝ)
  | 3 => (-9536491257006/140485617843523209764786675 : ℝ)
  | 4 => (92186082151058/29680060107786593612278875 : ℝ)
  | 5 => (-1290605150114812/13417013473382980674043875 : ℝ)
  | 6 => (1659349478719044/775205222906572216722535 : ℝ)
  | 7 => (-967953862586109/27105077724006021563725 : ℝ)
  | 8 => (322651287528703/699928589328763088481 : ℝ)
  | 9 => (-5502053534699988/1166547648881271814135 : ℝ)
  | 10 => (6026058633242844/154602700454144457295 : ℝ)
  | 11 => (-43667091545238/165350481769138457 : ℝ)
  | 12 => (79779776253149826/53738906574969998525 : ℝ)
  | 13 => (-844230436541268/120761587808921345 : ℝ)
  | 14 => (1290605150114812/46446764541892825 : ℝ)
  | 15 => (-8711584763274981/92893529083785650 : ℝ)
  | 16 => (55173370167408213/204365763984328430 : ℝ)
  | 17 => (-3503071121740204/5267158865575475 : ℝ)
  | 18 => (4978048436157132/3543361418659865 : ℝ)
  | 19 => (-5807723175516654/2280381111018725 : ℝ)
  | 20 => (276558246453174/69824963070775 : ℝ)
  | 21 => (-810379977979068/153614918755705 : ℝ)
  | 22 => (90042219775452/15009104211475 : ℝ)
  | 23 => (-159649325843/27539640755 : ℝ)
  | 24 => (87970036689/18607865375 : ℝ)
  | 25 => (-117293382252/36392373875 : ℝ)
  | 26 => (1721286532/949366275 : ℝ)
  | 27 => (-1106541342/1338849875 : ℝ)
  | 28 => (4685898/15751175 : ℝ)
  | 29 => (-52948/650875 : ℝ)
  | 30 => (252/15875 : ℝ)
  | 31 => (-1/508 : ℝ)
  | 32 => (1/8580 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-51271458371/5572409796873414913211583491344500 : ℝ)
  | 1 => (1589415209501/83170295475722610644949007333500 : ℝ)
  | 2 => (-1589415209501/241073320219485827956373934300 : ℝ)
  | 3 => (46093041075529/50930983144961794638670549500 : ℝ)
  | 4 => (-46093041075529/697684700615914995050281500 : ℝ)
  | 5 => (46093041075529/15504104458131444334450700 : ℝ)
  | 6 => (-322651287528703/3577870259568794846411700 : ℝ)
  | 7 => (46093041075529/23550538417414852153596 : ℝ)
  | 8 => (-1244512109039283/39250897362358086922660 : ℝ)
  | 9 => (3180419834211501/8039340423615511779340 : ℝ)
  | 10 => (-167390517590079/42991125259975998820 : ℝ)
  | 11 => (14562975030336873/472902377859735987020 : ℝ)
  | 12 => (-211057609135317/1062701972718507836 : ℝ)
  | 13 => (28070662014997161/26567549317962695900 : ℝ)
  | 14 => (-124312931780701713/26567549317962695900 : ℝ)
  | 15 => (461529620289271877/26567549317962695900 : ℝ)
  | 16 => (-14888052267395867/273892261009924700 : ℝ)
  | 17 => (7881910023915459/54778452201984940 : ℝ)
  | 18 => (-875767780435051/2711804564454700 : ℝ)
  | 19 => (46093041075529/74934106710100 : ℝ)
  | 20 => (-967953862586109/974143387231300 : ℝ)
  | 21 => (46093041075529/33933626912900 : ℝ)
  | 22 => (-1071931187803/684898891820 : ℝ)
  | 23 => (3215793563409/2128739798900 : ℝ)
  | 24 => (-22807046549/18838405300 : ℝ)
  | 25 => (3258149507/4095305500 : ℝ)
  | 26 => (-29323345563/69620193500 : ℝ)
  | 27 => (430321633/2457183300 : ℝ)
  | 28 => (-61474519/1116901500 : ℝ)
  | 29 => (111569/9080500 : ℝ)
  | 30 => (-1891/1089660 : ℝ)
  | 31 => (1/8580 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 33 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 33 t + (0 : ℝ) * t + (-51271458371/5572409796873414913211583491344500 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 32 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (9223372036854775808/11975573020964041433067793888190275875 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (9223372036854775808/11975573020964041433067793888190275875 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 33
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 33

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 33 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 33 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4160 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (9223372036854775808/11975573020964041433067793888190275875 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4160)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (9223372036854775808/11975573020964041433067793888190275875 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (9223372036854775808/11975573020964041433067793888190275875 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(9223372036854775808/11975573020964041433067793888190275875 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-51271458371/5572409796873414913211583491344500 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 33 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 33 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-51271458371/5572409796873414913211583491344500 : ℝ))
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
      = ∑ j ∈ Finset.range 33, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 33, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 63) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 31 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 64 * basis u / 2 = (85070591730234615865843651857942052864/18500451044276994464330162035252361352210226745904283125601254249210305015625 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 63` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 63) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-64 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 64 * basis u / 2 = (85070591730234615865843651857942052864/18500451044276994464330162035252361352210226745904283125601254249210305015625 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 64]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp64
