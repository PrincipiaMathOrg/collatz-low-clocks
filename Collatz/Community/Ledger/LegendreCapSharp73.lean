import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-73 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-73 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B73(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 5402 B = 0`;
* `basis_abs_le`: the sharp bound `|B73(u)| ≤ B73(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B73/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B73(u)/2 du = 0` for every `p ≤ 72` and every real `c`;
* `moment_top`: the `p = 73` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp73

noncomputable def coeff : ℕ → ℝ
  | 0 => (10664478028687/970645212592228351607130726663375 : ℝ)
  | 1 => (-42657912114748/4313978722632126007142803229615 : ℝ)
  | 2 => (1045118846811326/392179883875647818831163929965 : ℝ)
  | 3 => (-5076291541655012/14892906982619537423968250505 : ℝ)
  | 4 => (11421655968723777/451300211594531437089946985 : ℝ)
  | 5 => (-365492990999160864/299054357080713602890928725 : ℝ)
  | 6 => (32102467709426295888/777541328409855367516414685 : ℝ)
  | 7 => (-27516400893793967904/26811769945167426466083265 : ℝ)
  | 8 => (5867467837647243156/301255842080532881641385 : ℝ)
  | 9 => (-127780410686539962064/440296999963855750091255 : ℝ)
  | 10 => (7639443124616710589112/2201484999819278750456275 : ℝ)
  | 11 => (-8635892227827585883344/254908789452758592158095 : ℝ)
  | 12 => (719657685652298823612/2627925664461428785135 : ℝ)
  | 13 => (-442866268093722352992/238902333132857162285 : ℝ)
  | 14 => (25088483167870970736/2365369634978783785 : ℝ)
  | 15 => (-539537272427332704/10438524426208225 : ℝ)
  | 16 => (4956998690426119218/22964753737658095 : ℝ)
  | 17 => (-166621804720205688/214623866707085 : ℝ)
  | 18 => (175878571649106004/72853973102405 : ℝ)
  | 19 => (-166621804720205688/25597341900845 : ℝ)
  | 20 => (708142670060874174/46437655660825 : ℝ)
  | 21 => (-12409357265828652192/399363838683095 : ℝ)
  | 22 => (18614035898742978288/337923248116465 : ℝ)
  | 23 => (-1348303643795904427296/15882392661473855 : ℝ)
  | 24 => (14904717150805065948/131259443483255 : ℝ)
  | 25 => (-10520976812332987728/80036246026375 : ℝ)
  | 26 => (83984575425009336/640289968211 : ℝ)
  | 27 => (-1696658089394128/15124959879 : ℝ)
  | 28 => (181784795292228/2227707269 : ℝ)
  | 29 => (-24648785802336/493156571 : ℝ)
  | 30 => (3299974055504/129778045 : ℝ)
  | 31 => (-273730566816/25955609 : ℝ)
  | 32 => (8554080213/2462941 : ℝ)
  | 33 => (-170230452/194909 : ℝ)
  | 34 => (653058/4147 : ℝ)
  | 35 => (-2628/145 : ℝ)
  | 36 => (1 : ℝ)
  | _ => 0

/-- The degree-73 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 37 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (10664478028687/3882580850368913406428522906653500 : ℝ)
  | 1 => (-10664478028687/8627957445264252014285606459230 : ℝ)
  | 2 => (522559423405663/2353079303253886912986983579790 : ℝ)
  | 3 => (-1269072885413753/59571627930478149695873002020 : ℝ)
  | 4 => (11421655968723777/9026004231890628741798939700 : ℝ)
  | 5 => (-15228874624965036/299054357080713602890928725 : ℝ)
  | 6 => (1146516703908081996/777541328409855367516414685 : ℝ)
  | 7 => (-859887527931061497/26811769945167426466083265 : ℝ)
  | 8 => (162985217712423421/301255842080532881641385 : ℝ)
  | 9 => (-15972551335817495258/2201484999819278750456275 : ℝ)
  | 10 => (1909860781154177647278/24216334998012066255019025 : ℝ)
  | 11 => (-179914421413074705903/254908789452758592158095 : ℝ)
  | 12 => (13839570877928823531/2627925664461428785135 : ℝ)
  | 13 => (-7908326215959327732/238902333132857162285 : ℝ)
  | 14 => (2090706930655914228/11826848174893918925 : ℝ)
  | 15 => (-16860539763354147/20877048852416450 : ℝ)
  | 16 => (145794079130179977/45929507475316190 : ℝ)
  | 17 => (-2314191732225079/214623866707085 : ℝ)
  | 18 => (2314191732225079/72853973102405 : ℝ)
  | 19 => (-20827725590025711/255973419008450 : ℝ)
  | 20 => (16860539763354147/92875311321650 : ℝ)
  | 21 => (-1551169658228581524/4393002225514045 : ℝ)
  | 22 => (202326477160249764/337923248116465 : ℝ)
  | 23 => (-14044829622874004451/15882392661473855 : ℝ)
  | 24 => (3726179287701266487/3281486087081375 : ℝ)
  | 25 => (-101163238580124882/80036246026375 : ℝ)
  | 26 => (2332904872916926/1920869904633 : ℝ)
  | 27 => (-15148732941019/15124959879 : ℝ)
  | 28 => (45446198823057/64603510801 : ℝ)
  | 29 => (-1027032741764/2465782855 : ℝ)
  | 30 => (26612693996/129778045 : ℝ)
  | 31 => (-8554080213/103822436 : ℝ)
  | 32 => (2851360071/108369404 : ℝ)
  | 33 => (-2503389/389818 : ℝ)
  | 34 => (46647/41470 : ℝ)
  | 35 => (-73/580 : ℝ)
  | 36 => (1/148 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (10664478028687/11647742551106740219285568719960500 : ℝ)
  | 1 => (-10664478028687/43139787226321260071428032296150 : ℝ)
  | 2 => (74651346200809/2353079303253886912986983579790 : ℝ)
  | 3 => (-1269072885413753/536144651374303347262857018180 : ℝ)
  | 4 => (11421655968723777/99286046550796916159788336700 : ℝ)
  | 5 => (-15228874624965036/3887706642049276837582073425 : ℝ)
  | 6 => (382172234636027332/3887706642049276837582073425 : ℝ)
  | 7 => (-50581619290062441/26811769945167426466083265 : ℝ)
  | 8 => (162985217712423421/5723860999530124751186315 : ℝ)
  | 9 => (-2281793047973927894/6604454999457836251368825 : ℝ)
  | 10 => (83037425267572941186/24216334998012066255019025 : ℝ)
  | 11 => (-179914421413074705903/6372719736318964803952375 : ℝ)
  | 12 => (1537730097547647059/7883776993384286355405 : ℝ)
  | 13 => (-272700903998597508/238902333132857162285 : ℝ)
  | 14 => (67442159053416588/11826848174893918925 : ℝ)
  | 15 => (-5620179921118049/229647537376580950 : ℝ)
  | 16 => (20827725590025711/229647537376580950 : ℝ)
  | 17 => (-2314191732225079/7941083068162145 : ℝ)
  | 18 => (2314191732225079/2841304950993795 : ℝ)
  | 19 => (-20827725590025711/10494910179346450 : ℝ)
  | 20 => (16860539763354147/3993638386830950 : ℝ)
  | 21 => (-517056552742860508/65895033382710675 : ℝ)
  | 22 => (202326477160249764/15882392661473855 : ℝ)
  | 23 => (-286629175977020499/15882392661473855 : ℝ)
  | 24 => (73062338974534637/3281486087081375 : ℝ)
  | 25 => (-1908740350568394/80036246026375 : ℝ)
  | 26 => (212082261174266/9604349523165 : ℝ)
  | 27 => (-15148732941019/862122713103 : ℝ)
  | 28 => (770274556323/64603510801 : ℝ)
  | 29 => (-16836602324/2465782855 : ℝ)
  | 30 => (3801813428/1168002405 : ℝ)
  | 31 => (-8554080213/6748458340 : ℝ)
  | 32 => (42557613/108369404 : ℝ)
  | 33 => (-36281/389818 : ℝ)
  | 34 => (657/41470 : ℝ)
  | 35 => (-1/580 : ℝ)
  | 36 => (1/11100 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-146088740119/143655491463649796037855347546179500 : ℝ)
  | 1 => (7158348265831/7835754079835443420246655320700700 : ℝ)
  | 2 => (-121691920519127/495933802521230596218142741816500 : ℝ)
  | 3 => (52153680222483/1669810782899766317232803844500 : ℝ)
  | 4 => (-34769120148322/15088651652708731782224131125 : ℝ)
  | 5 => (18323326318165694/165975168179796049604465442375 : ℝ)
  | 6 => (-18323326318165694/4960177439855973896225404025 : ℝ)
  | 7 => (75910923318115018/835984961773478746554843375 : ℝ)
  | 8 => (-109401036546695173/64306535521036826658064875 : ℝ)
  | 9 => (10174296398842651089/407274724966566568834410875 : ℝ)
  | 10 => (-6298373961188307817/21435511840345608886021625 : ℝ)
  | 11 => (273842346138622079/97233249585072865049995 : ℝ)
  | 12 => (-4929162230495197422/220984658147892875113625 : ℝ)
  | 13 => (968980609413585818/6563900737066125003375 : ℝ)
  | 14 => (-4773303494648206/5793381056545564875 : ℝ)
  | 15 => (7544899072185874/1931127018848521625 : ℝ)
  | 16 => (-3772449536092937/238232492044864350 : ℝ)
  | 17 => (602323875510637/10928095965360750 : ℝ)
  | 18 => (-602323875510637/3642698655120250 : ℝ)
  | 19 => (538921362298991/1257214580085750 : ℝ)
  | 20 => (-24790382665753586/25772898891757875 : ℝ)
  | 21 => (10624449713894394/5683254627413275 : ℝ)
  | 22 => (-2950055537224676734/937737013523190375 : ℝ)
  | 23 => (1667422694953078154/364244955666032625 : ℝ)
  | 24 => (-17014517295439573/2961341102975875 : ℝ)
  | 25 => (11009393544107959/1776804661785525 : ℝ)
  | 26 => (-15978800499431/2798117577615 : ℝ)
  | 27 => (1452618227221/325362509025 : ℝ)
  | 28 => (-415033779206/141569946675 : ℝ)
  | 29 => (344689070866/216080444925 : ℝ)
  | 30 => (-16951921518/24008938325 : ℝ)
  | 31 => (26039818/105148635 : ℝ)
  | 32 => (-13019909/196680900 : ℝ)
  | 33 => (194327/15343900 : ℝ)
  | 34 => (-497/321900 : ℝ)
  | 35 => (1/11100 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 37 t + (-146088740119/143655491463649796037855347546179500 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 37 t + (-146088740119/143655491463649796037855347546179500 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 36 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 37
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 37

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 37 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 37 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (5402 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 5402)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(1180591620717411303424/735037276626965745031176198099230737181625 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 37 x).add_const (-146088740119/143655491463649796037855347546179500 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 37 x).add
      ((hasDerivAt_id x).const_mul (-146088740119/143655491463649796037855347546179500 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 37, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 37, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 72) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 35 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 73 * basis u / 2 = (1393796574908163946345982392040522594123776/79421130310584424781453377271754294699318447486542759519878949733390983934490933171875 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 72` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 72) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-73 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 73 * basis u / 2 = (1393796574908163946345982392040522594123776/79421130310584424781453377271754294699318447486542759519878949733390983934490933171875 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 73]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp73
