import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-71 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-71 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B71(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 5112 B = 0`;
* `basis_abs_le`: the sharp bound `|B71(u)| ≤ B71(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B71/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B71(u)/2 du = 0` for every `p ≤ 70` and every real `c`;
* `moment_top`: the `p = 71` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp71

noncomputable def coeff : ℕ → ℝ
  | 0 => (-1899153621547/44424514432120796029668052066725 : ℝ)
  | 1 => (13294075350829/365132995332499693394531934795 : ℝ)
  | 2 => (-225999280964093/24342199688833312892968795653 : ℝ)
  | 3 => (2485992090605023/2212927244439392081178981423 : ℝ)
  | 4 => (-19887936724840184/252105635442462388995073833 : ℝ)
  | 5 => (56047821679095064/15562076261880394382411965 : ℝ)
  | 6 => (-4311370898391928/37498978944290106945571 : ℝ)
  | 7 => (303643693272460072/112496936832870320836713 : ℝ)
  | 8 => (-1812931462773805724/37498978944290106945571 : ℝ)
  | 9 => (5438794388321417172/8005399999342831819841 : ℝ)
  | 10 => (-306385417208773167356/40026999996714159099205 : ℝ)
  | 11 => (6194313869655631426980/88059399992771150018251 : ℝ)
  | 12 => (-2477725547862252570792/4634705262777428948329 : ℝ)
  | 13 => (1461222758995687413544/430024199639142892113 : ℝ)
  | 14 => (-79179558369224441128/4343678784233766587 : ℝ)
  | 15 => (17879255115631325416/215033603179889435 : ℝ)
  | 16 => (-406346707173439214/1252622931144987 : ℝ)
  | 17 => (454152202135020298/417540977048329 : ℝ)
  | 18 => (-454152202135020298/144383328512039 : ℝ)
  | 19 => (31257439013341478/3973853078313 : ℝ)
  | 20 => (-125029756053365912/7339098027515 : ℝ)
  | 21 => (17861393721909416/558550823333 : ℝ)
  | 22 => (-2875684389227415976/55296531509967 : ℝ)
  | 23 => (21130028773018839128/288770775663161 : ℝ)
  | 24 => (-25657892081522876084/288770775663161 : ℝ)
  | 25 => (182623820109662823892/1968891652248825 : ℝ)
  | 26 => (-265056342684561428/3201449841055 : ℝ)
  | 27 => (120480155765709740/1920869904633 : ℝ)
  | 28 => (-34422901647345640/862122713103 : ℝ)
  | 29 => (140830106096680/6683121807 : ℝ)
  | 30 => (-461738052776/51016197 : ℝ)
  | 31 => (74473879480/24165567 : ℝ)
  | 32 => (-716094995/895021 : ℝ)
  | 33 => (971635/6533 : ℝ)
  | 34 => (-2485/141 : ℝ)
  | 35 => (1 : ℝ)
  | _ => 0

/-- The degree-71 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 36 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-1899153621547/177698057728483184118672208266900 : ℝ)
  | 1 => (13294075350829/2921063962659997547156255478360 : ℝ)
  | 2 => (-225999280964093/292106396265999754715625547836 : ℝ)
  | 3 => (2485992090605023/35406835911030273298863702768 : ℝ)
  | 4 => (-4971984181210046/1260528177212311944975369165 : ℝ)
  | 5 => (7005977709886883/46686228785641183147235895 : ℝ)
  | 6 => (-153977532085426/37498978944290106945571 : ℝ)
  | 7 => (37955461659057509/449987747331481283346852 : ℝ)
  | 8 => (-453232865693451431/337490810498610962510139 : ℝ)
  | 9 => (1359698597080354293/80053999993428318198410 : ℝ)
  | 10 => (-76596354302193291839/440296999963855750091255 : ℝ)
  | 11 => (516192822471302618915/352237599971084600073004 : ℝ)
  | 12 => (-47648568228120241746/4634705262777428948329 : ℝ)
  | 13 => (26093263553494418099/430024199639142892113 : ℝ)
  | 14 => (-19794889592306110282/65155181763506498805 : ℝ)
  | 15 => (2234906889453915677/1720268825439115480 : ℝ)
  | 16 => (-11951373740395271/2505245862289974 : ℝ)
  | 17 => (227076101067510149/15031475173739844 : ℝ)
  | 18 => (-11951373740395271/288766657024078 : ℝ)
  | 19 => (15628719506670739/158954123132520 : ℝ)
  | 20 => (-4465348430477354/22017294082545 : ℝ)
  | 21 => (2232674215238677/6144059056663 : ℝ)
  | 22 => (-31257439013341478/55296531509967 : ℝ)
  | 23 => (2641253596627354891/3465249307957932 : ℝ)
  | 24 => (-6414473020380719021/7219269391579025 : ℝ)
  | 25 => (3511996540570438921/3937783304497650 : ℝ)
  | 26 => (-66264085671140357/86439145708485 : ℝ)
  | 27 => (4302862705918205/7683479618532 : ℝ)
  | 28 => (-296749152132290/862122713103 : ℝ)
  | 29 => (3520752652417/20049365421 : ℝ)
  | 30 => (-3723693974/51016197 : ℝ)
  | 31 => (9309234935/386649072 : ℝ)
  | 32 => (-65099545/10740252 : ℝ)
  | 33 => (57155/52264 : ℝ)
  | 34 => (-71/564 : ℝ)
  | 35 => (1/144 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-1899153621547/533094173185449552356016624800700 : ℝ)
  | 1 => (13294075350829/14605319813299987735781277391800 : ℝ)
  | 2 => (-32285611566299/292106396265999754715625547836 : ℝ)
  | 3 => (2485992090605023/318661523199272459689773324912 : ℝ)
  | 4 => (-451998561928186/1260528177212311944975369165 : ℝ)
  | 5 => (538921362298991/46686228785641183147235895 : ℝ)
  | 6 => (-153977532085426/562484684164351604183565 : ℝ)
  | 7 => (2232674215238677/449987747331481283346852 : ℝ)
  | 8 => (-453232865693451431/6412325399473608287692641 : ℝ)
  | 9 => (64747552241921633/80053999993428318198410 : ℝ)
  | 10 => (-3330276274008403993/440296999963855750091255 : ℝ)
  | 11 => (103238564494260523783/1761187999855423000365020 : ℝ)
  | 12 => (-15882856076040080582/41712347364996860534961 : ℝ)
  | 13 => (899767708741186831/430024199639142892113 : ℝ)
  | 14 => (-638544825558261622/65155181763506498805 : ℝ)
  | 15 => (203173353586719607/5160806476317346440 : ℝ)
  | 16 => (-1707339105770753/12526229311449870 : ℝ)
  | 17 => (227076101067510149/556164581428374228 : ℝ)
  | 18 => (-919336441568867/866299971072234 : ℝ)
  | 19 => (15628719506670739/6517119048433320 : ℝ)
  | 20 => (-4465348430477354/946743645549435 : ℝ)
  | 21 => (2232674215238677/276482657549835 : ℝ)
  | 22 => (-31257439013341478/2598936980968449 : ℝ)
  | 23 => (53903134625048059/3465249307957932 : ℝ)
  | 24 => (-377321942375336413/21657808174737075 : ℝ)
  | 25 => (66264085671140357/3937783304497650 : ℝ)
  | 26 => (-6024007788285487/432195728542425 : ℝ)
  | 27 => (4302862705918205/437958338256324 : ℝ)
  | 28 => (-5029646646310/862122713103 : ℝ)
  | 29 => (57717256597/20049365421 : ℝ)
  | 30 => (-531956282/459145773 : ℝ)
  | 31 => (143218999/386649072 : ℝ)
  | 32 => (-971635/10740252 : ℝ)
  | 33 => (2485/156792 : ℝ)
  | 34 => (-1/564 : ℝ)
  | 35 => (1/10512 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (26748642557/6397130078225394628272199497608400 : ℝ)
  | 1 => (-454726923469/127942601564507892565443989952168 : ℝ)
  | 2 => (35013973107113/38770485322578149262255754530960 : ℝ)
  | 3 => (-10003992316318/92018556936498771983201949045 : ℝ)
  | 4 => (155061880902929/20448568208110838218489322010 : ℝ)
  | 5 => (-14096534627539/41061381943997667105400245 : ℝ)
  | 6 => (534583967028979/49273658332797200526480294 : ℝ)
  | 7 => (-31005870087680782/123184145831993001316200735 : ℝ)
  | 8 => (2735812066560069/615151789423186024050940 : ℝ)
  | 9 => (-1078821891580187209/17531825998560801685451790 : ℝ)
  | 10 => (4777639805569400497/7012730399424320674180716 : ℝ)
  | 11 => (-2077234698073652390/338333484182752313228017 : ℝ)
  | 12 => (4777639805569400497/104639221912191437080830 : ℝ)
  | 13 => (-4042618297020261959/14268984806207923238295 : ℝ)
  | 14 => (139400630931733171/94184718192791572530 : ℝ)
  | 15 => (-8993589092369882/1371622109603760765 : ℝ)
  | 16 => (54370334058417923/2194595375366017224 : ℝ)
  | 17 => (-456893563516117/5697288098042620 : ℝ)
  | 18 => (7767190579773989/34810952966021880 : ℝ)
  | 19 => (-62892231415174/117604570831155 : ℝ)
  | 20 => (31446115707587/28447123327890 : ℝ)
  | 21 => (-723260661274501/366967890929781 : ℝ)
  | 22 => (122231051755390669/40366468002275910 : ℝ)
  | 23 => (-1264825665990564314/316203999351161295 : ℝ)
  | 24 => (1561672505967941653/344949817473994140 : ℝ)
  | 25 => (-91863088586349509/21033525455731350 : ℝ)
  | 26 => (666640700916905/186964670717612 : ℝ)
  | 27 => (-24241480033342/9937098640503 : ℝ)
  | 28 => (12120740016671/8781622054398 : ℝ)
  | 29 => (-7084009361/11172547143 : ℝ)
  | 30 => (812919107/3528172782 : ℝ)
  | 31 => (-37461710/588028797 : ℝ)
  | 32 => (288167/22891632 : ℝ)
  | 33 => (-391/247032 : ℝ)
  | 34 => (1/10512 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 36 t + (26748642557/6397130078225394628272199497608400 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 36 t + (26748642557/6397130078225394628272199497608400 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 35 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (147573952589676412928/23290064660907475017385230872977795723575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-147573952589676412928/23290064660907475017385230872977795723575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 36
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 36

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 36 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 36 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (5112 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (147573952589676412928/23290064660907475017385230872977795723575 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 5112)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (147573952589676412928/23290064660907475017385230872977795723575 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (147573952589676412928/23290064660907475017385230872977795723575 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(147573952589676412928/23290064660907475017385230872977795723575 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 36 x).add_const (26748642557/6397130078225394628272199497608400 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 36 x).add
      ((hasDerivAt_id x).const_mul (26748642557/6397130078225394628272199497608400 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 36, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 36, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 70) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 34 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 71 * basis u / 2 = (21778071482940061661655974875633165533184/77567077003022924354937444291681297701598799907116711167200341187533342766941629375 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 70` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 70) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-71 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 71 * basis u / 2 = (21778071482940061661655974875633165533184/77567077003022924354937444291681297701598799907116711167200341187533342766941629375 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 71]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp71
