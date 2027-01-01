import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-72 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-72 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B72(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 5256 B = 0`;
* `basis_abs_le`: the sharp bound `|B72(u)| ≤ B72(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B72/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B72(u)/2 du = 0` for every `p ≤ 71` and every real `c`;
* `moment_top`: the `p = 72` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp72

noncomputable def coeff : ℕ → ℝ
  | 0 => (146088740119/488669658753328756326348572733975 : ℝ)
  | 1 => (-584354960476/743789434936573449507379867175 : ℝ)
  | 2 => (10226211808330/29751577397462937980295194687 : ℝ)
  | 3 => (-486767682076508/8114066562944437630989598551 : ℝ)
  | 4 => (17384560074161/3112415252376078876482393 : ℝ)
  | 5 => (-5006753301358368/15562076261880394382411965 : ℝ)
  | 6 => (25868225390351568/2062443841935955882006405 : ℝ)
  | 7 => (-1884684992725614240/5362353989033485293216653 : ℝ)
  | 8 => (39625501972056039396/5362353989033485293216653 : ℝ)
  | 9 => (-7251725851095222896/60251168416106576328277 : ℝ)
  | 10 => (685288092928498563672/440296999963855750091255 : ℝ)
  | 11 => (-78906028985767120331376/4843266999602413251003805 : ℝ)
  | 12 => (7147285234218036261900/50981757890551718431619 : ℝ)
  | 13 => (-527799524988408831648/525585132892285757027 : ℝ)
  | 14 => (289033073207938169712/47780466626571432457 : ℝ)
  | 15 => (-6644438464550302752/215033603179889435 : ℝ)
  | 16 => (281316951120073302/2087704885241645 : ℝ)
  | 17 => (-2316727832753544840/4592950747531619 : ℝ)
  | 18 => (69869569559233892/42924773341417 : ℝ)
  | 19 => (-66192223792958424/14570794620481 : ℝ)
  | 20 => (281316951120073302/25597341900845 : ℝ)
  | 21 => (-214336724662912992/9287531132165 : ℝ)
  | 22 => (36973085004352491120/878600445102809 : ℝ)
  | 23 => (-4501071217921172832/67584649623293 : ℝ)
  | 24 => (290131548921835598796/3176478532294771 : ℝ)
  | 25 => (-71052624225755656848/656297217416275 : ℝ)
  | 26 => (1768277978469032184/16007249205275 : ℝ)
  | 27 => (-185354085793399600/1920869904633 : ℝ)
  | 28 => (361079387909220/5041653293 : ℝ)
  | 29 => (-99608107009440/2227707269 : ℝ)
  | 30 => (393930366704/17005399 : ℝ)
  | 31 => (-8749378848/895021 : ℝ)
  | 32 => (2929479525/895021 : ℝ)
  | 33 => (-781194540/934219 : ℝ)
  | 34 => (1028790/6721 : ℝ)
  | 35 => (-2556/143 : ℝ)
  | 36 => (1 : ℝ)
  | _ => 0

/-- The degree-72 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 37 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (146088740119/977339317506657512652697145467950 : ℝ)
  | 1 => (-292177480238/2231368304809720348522139601525 : ℝ)
  | 2 => (1022621180833/29751577397462937980295194687 : ℝ)
  | 3 => (-34769120148322/8114066562944437630989598551 : ℝ)
  | 4 => (17384560074161/56023474542769419776683074 : ℝ)
  | 5 => (-2503376650679184/171182838880684338206531615 : ℝ)
  | 6 => (12934112695175784/26811769945167426466083265 : ℝ)
  | 7 => (-62822833090853808/5362353989033485293216653 : ℝ)
  | 8 => (1165455940354589394/5362353989033485293216653 : ℝ)
  | 9 => (-3625862925547611448/1144772199906024950237263 : ℝ)
  | 10 => (16316383164964251516/440296999963855750091255 : ℝ)
  | 11 => (-1715348456212328702856/4843266999602413251003805 : ℝ)
  | 12 => (142945704684360725238/50981757890551718431619 : ℝ)
  | 13 => (-9774065277563126512/525585132892285757027 : ℝ)
  | 14 => (4983328848412727064/47780466626571432457 : ℝ)
  | 15 => (-107168362331456496/215033603179889435 : ℝ)
  | 16 => (46886158520012217/22964753737658095 : ℝ)
  | 17 => (-33096111896479212/4592950747531619 : ℝ)
  | 18 => (34934784779616946/1588216613632429 : ℝ)
  | 19 => (-11032037298826404/189420330066253 : ℝ)
  | 20 => (140658475560036651/1049491017934645 : ℝ)
  | 21 => (-107168362331456496/399363838683095 : ℝ)
  | 22 => (410812055603916568/878600445102809 : ℝ)
  | 23 => (-2250535608960586416/3176478532294771 : ℝ)
  | 24 => (2960526009406485702/3176478532294771 : ℝ)
  | 25 => (-696594355154467224/656297217416275 : ℝ)
  | 26 => (16681867721405964/16007249205275 : ℝ)
  | 27 => (-1685037143576360/1920869904633 : ℝ)
  | 28 => (60179897984870/95791412567 : ℝ)
  | 29 => (-844136500080/2227707269 : ℝ)
  | 30 => (3228937432/17005399 : ℝ)
  | 31 => (-208318544/2685063 : ℝ)
  | 32 => (585895905/23270546 : ℝ)
  | 33 => (-5829810/934219 : ℝ)
  | 34 => (7455/6721 : ℝ)
  | 35 => (-18/143 : ℝ)
  | 36 => (1/146 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (146088740119/1954678635013315025305394290935900 : ℝ)
  | 1 => (-146088740119/4462736609619440697044279203050 : ℝ)
  | 2 => (1022621180833/178509464384777627881771168122 : ℝ)
  | 3 => (-17384560074161/32456266251777750523958394204 : ℝ)
  | 4 => (17384560074161/560234745427694197766830740 : ℝ)
  | 5 => (-208614720889932/171182838880684338206531615 : ℝ)
  | 6 => (923865192512556/26811769945167426466083265 : ℝ)
  | 7 => (-3926427068178363/5362353989033485293216653 : ℝ)
  | 8 => (64747552241921633/5362353989033485293216653 : ℝ)
  | 9 => (-906465731386902862/5723860999530124751186315 : ℝ)
  | 10 => (8158191582482125758/4843266999602413251003805 : ℝ)
  | 11 => (-71472852342180362619/4843266999602413251003805 : ℝ)
  | 12 => (5497911718629258663/50981757890551718431619 : ℝ)
  | 13 => (-349073759912968804/525585132892285757027 : ℝ)
  | 14 => (830554808068787844/238902333132857162285 : ℝ)
  | 15 => (-6698022645716031/430067206359778870 : ℝ)
  | 16 => (2758009324706601/45929507475316190 : ℝ)
  | 17 => (-919336441568867/4592950747531619 : ℝ)
  | 18 => (919336441568867/1588216613632429 : ℝ)
  | 19 => (-2758009324706601/1894203300662530 : ℝ)
  | 20 => (6698022645716031/2098982035869290 : ℝ)
  | 21 => (-26792090582864124/4393002225514045 : ℝ)
  | 22 => (8930696860954708/878600445102809 : ℝ)
  | 23 => (-46886158520012217/3176478532294771 : ℝ)
  | 24 => (1480263004703242851/79411963307369275 : ℝ)
  | 25 => (-13396045291432062/656297217416275 : ℝ)
  | 26 => (926770428966998/48021747615825 : ℝ)
  | 27 => (-30089948992435/1920869904633 : ℝ)
  | 28 => (1037584448015/95791412567 : ℝ)
  | 29 => (-14068941668/2227707269 : ℝ)
  | 30 => (52079636/17005399 : ℝ)
  | 31 => (-13019909/10740252 : ℝ)
  | 32 => (195298635/511952012 : ℝ)
  | 33 => (-171465/1868438 : ℝ)
  | 34 => (213/13442 : ℝ)
  | 35 => (-1/572 : ℝ)
  | 36 => (1/10804 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-2057587889/72323109495492655936299588764628300 : ℝ)
  | 1 => (72015576115/964308126606568745817327850195044 : ℝ)
  | 2 => (-8569853557685/262993125438155112495634868235012 : ℝ)
  | 3 => (1713970711537/302638809480040405633641965748 : ℝ)
  | 4 => (-4407353258238/8406633596667789045378943493 : ℝ)
  | 5 => (15180883445042/506423710642637894299936355 : ℝ)
  | 6 => (-1290375092828570/1114132163413803367459859981 : ℝ)
  | 7 => (465088051315211730/14483718124379443776978179753 : ℝ)
  | 8 => (-108520545306882737/162738405891903862662676177 : ℝ)
  | 9 => (134054791261443381/12518338914761835589436629 : ℝ)
  | 10 => (-162072242635085047629/1189242196902374380996479755 : ℝ)
  | 11 => (192943145994148866225/137701728062380191483802919 : ℝ)
  | 12 => (-16777664869056423150/1419605443942063829729927 : ℝ)
  | 13 => (10686081931983629514/129055040358369439066357 : ℝ)
  | 14 => (-56540116042241426/116161152437776272787 : ℝ)
  | 15 => (13647614217092758/5638890895037683145 : ℝ)
  | 16 => (-23112895045076445/2255556358015073258 : ℝ)
  | 17 => (8610686389342205/231879625590334634 : ℝ)
  | 18 => (-246019611124063/2127336014590226 : ℝ)
  | 19 => (660368429859327/2127336014590226 : ℝ)
  | 20 => (-440245619906218/611844428975065 : ℝ)
  | 21 => (7232606612745010/5017124317595533 : ℝ)
  | 22 => (-455654216602935630/182546138632514393 : ℝ)
  | 23 => (681059973994919246/182546138632514393 : ℝ)
  | 24 => (-340529986997459623/70906351369654351 : ℝ)
  | 25 => (229336521855431991/43235580103447775 : ℝ)
  | 26 => (-8647681819586425/1729423204137911 : ℝ)
  | 27 => (163163807916725/40852516633179 : ℝ)
  | 28 => (-847604196970/316686175451 : ℝ)
  | 29 => (204594116510/137794748097 : ℝ)
  | 30 => (-4854775646/7252355163 : ℝ)
  | 31 => (577643850/2417451721 : ℝ)
  | 32 => (-4584475/70582532 : ℝ)
  | 33 => (916895/72613684 : ℝ)
  | 34 => (-2415/1544972 : ℝ)
  | 35 => (1/10804 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 37 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 37 t + (0 : ℝ) * t + (-2057587889/72323109495492655936299588764628300 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 36 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 37
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 37

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 37 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 37 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (5256 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 5256)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(1180591620717411303424/370053249612196547498454223870647198719025 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-2057587889/72323109495492655936299588764628300 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 37 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 37 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-2057587889/72323109495492655936299588764628300 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 37, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 71) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 35 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 72 * basis u / 2 = (1393796574908163946345982392040522594123776/19856214094539263413575653177629774170896927358939074148788877463253134102130057840625 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 71` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 71) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-72 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 72 * basis u / 2 = (1393796574908163946345982392040522594123776/19856214094539263413575653177629774170896927358939074148788877463253134102130057840625 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 72]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp72
