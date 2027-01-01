import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-70 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-70 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B70(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4970 B = 0`;
* `basis_abs_le`: the sharp bound `|B70(u)| ≤ B70(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B70/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B70(u)/2 du = 0` for every `p ≤ 69` and every real `c`;
* `moment_top`: the `p = 70` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp70

noncomputable def coeff : ℕ → ℝ
  | 0 => (-1257186200179/1051380174893525506035477232245825 : ℝ)
  | 1 => (8800303401253/2961634295474719735311203471115 : ℝ)
  | 2 => (-149605157821301/121710998444166564464843978265 : ℝ)
  | 3 => (149605157821301/737642414813130693726327141 : ℝ)
  | 4 => (-13165253888274488/737642414813130693726327141 : ℝ)
  | 5 => (408122870536509128/420176059070770648325123055 : ℝ)
  | 6 => (-111306237419047944/3112415252376078876482393 : ℝ)
  | 7 => (35471218518158136/37498978944290106945571 : ℝ)
  | 8 => (-703512500610136364/37498978944290106945571 : ℝ)
  | 9 => (10800986038779152412/37498978944290106945571 : ℝ)
  | 10 => (-140412818504128981356/40026999996714159099205 : ℝ)
  | 11 => (3042277734256127929380/88059399992771150018251 : ℝ)
  | 12 => (-24602767763984338907160/88059399992771150018251 : ℝ)
  | 13 => (8705594747255996844072/4634705262777428948329 : ℝ)
  | 14 => (-138184043607238045144/13031036352701299761 : ℝ)
  | 15 => (1100707381836965118216/21718393921168832935 : ℝ)
  | 16 => (-8876672434169073534/43006720635977887 : ℝ)
  | 17 => (300635964793604986/417540977048329 : ℝ)
  | 18 => (-901907894380814958/417540977048329 : ℝ)
  | 19 => (806970221288097594/144383328512039 : ℝ)
  | 20 => (-82766176542368984/6623088463855 : ℝ)
  | 21 => (35471218518158136/1467819605503 : ℝ)
  | 22 => (-248298529627106952/6144059056663 : ℝ)
  | 23 => (1075960295050796792/18432177169989 : ℝ)
  | 24 => (-446409058584905052/6144059056663 : ℝ)
  | 25 => (1084136285134769412/13963770583325 : ℝ)
  | 26 => (-197858960032137404/2792754116665 : ℝ)
  | 27 => (3733187925134668/68115954065 : ℝ)
  | 28 => (-484829600666840/13623190813 : ℝ)
  | 29 => (117027834643720/6114345483 : ℝ)
  | 30 => (-396704524216/47398027 : ℝ)
  | 31 => (1048927880/361817 : ℝ)
  | 32 => (-131115985/171387 : ℝ)
  | 33 => (2750685/19043 : ℝ)
  | 34 => (-2415/139 : ℝ)
  | 35 => (1 : ℝ)
  | _ => 0

/-- The degree-70 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 36 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-1257186200179/2102760349787051012070954464491650 : ℝ)
  | 1 => (8800303401253/17769805772848318411867220826690 : ℝ)
  | 2 => (-149605157821301/1217109984441665644648439782650 : ℝ)
  | 3 => (21372165403043/1475284829626261387452654282 : ℝ)
  | 4 => (-6582626944137244/6638781733318176243536944269 : ℝ)
  | 5 => (18551039569841324/420176059070770648325123055 : ℝ)
  | 6 => (-4281009131501844/3112415252376078876482393 : ℝ)
  | 7 => (5911869753026356/187494894721450534727855 : ℝ)
  | 8 => (-20691544135592246/37498978944290106945571 : ℝ)
  | 9 => (5400493019389576206/712480599941512031965849 : ℝ)
  | 10 => (-3343162345336404318/40026999996714159099205 : ℝ)
  | 11 => (66136472483828868030/88059399992771150018251 : ℝ)
  | 12 => (-2460276776398433890716/440296999963855750091255 : ℝ)
  | 13 => (483644152625333158004/13904115788332286844987 : ℝ)
  | 14 => (-2382483510469621468/13031036352701299761 : ℝ)
  | 15 => (17753344868338147068/21718393921168832935 : ℝ)
  | 16 => (-134495036881349599/43006720635977887 : ℝ)
  | 17 => (21473997485257499/2087704885241645 : ℝ)
  | 18 => (-450953947190407479/15449016150788173 : ℝ)
  | 19 => (10345772067796123/144383328512039 : ℝ)
  | 20 => (-41383088271184492/271546627018055 : ℝ)
  | 21 => (17735609259079068/63116243036629 : ℝ)
  | 22 => (-41383088271184492/92160885849945 : ℝ)
  | 23 => (11446386117561668/18432177169989 : ℝ)
  | 24 => (-4555194475356174/6144059056663 : ℝ)
  | 25 => (10628787109164406/13963770583325 : ℝ)
  | 26 => (-1866593962567334/2792754116665 : ℝ)
  | 27 => (169690360233394/340579770325 : ℝ)
  | 28 => (-242414800333420/776521876341 : ℝ)
  | 29 => (991761310540/6114345483 : ℝ)
  | 30 => (-3251676428/47398027 : ℝ)
  | 31 => (74923420/3256353 : ℝ)
  | 32 => (-2017169/342774 : ℝ)
  | 33 => (41055/38086 : ℝ)
  | 34 => (-35/278 : ℝ)
  | 35 => (1/142 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-1257186200179/4205520699574102024141908928983300 : ℝ)
  | 1 => (8800303401253/71079223091393273647468883306760 : ℝ)
  | 2 => (-149605157821301/7302659906649993867890638695900 : ℝ)
  | 3 => (21372165403043/11802278637010091099621234256 : ℝ)
  | 4 => (-3291313472068622/33193908666590881217684721345 : ℝ)
  | 5 => (4637759892460331/1260528177212311944975369165 : ℝ)
  | 6 => (-305786366535846/3112415252376078876482393 : ℝ)
  | 7 => (1477967438256589/749979578885802138911420 : ℝ)
  | 8 => (-10345772067796123/337490810498610962510139 : ℝ)
  | 9 => (2700246509694788103/7124805999415120319658490 : ℝ)
  | 10 => (-1671581172668202159/440296999963855750091255 : ℝ)
  | 11 => (11022745413971478005/352237599971084600073004 : ℝ)
  | 12 => (-94626029861478226566/440296999963855750091255 : ℝ)
  | 13 => (17273005450904755643/13904115788332286844987 : ℝ)
  | 14 => (-1191241755234810734/195465545290519496415 : ℝ)
  | 15 => (4438336217084536767/173747151369350663480 : ℝ)
  | 16 => (-7911472757726447/86013441271955774 : ℝ)
  | 17 => (21473997485257499/75157375868699220 : ℝ)
  | 18 => (-23734418273179341/30898032301576346 : ℝ)
  | 19 => (10345772067796123/5775333140481560 : ℝ)
  | 20 => (-2955934876513178/814639881054165 : ℝ)
  | 21 => (4433902314769767/694278673402919 : ℝ)
  | 22 => (-899632353721402/92160885849945 : ℝ)
  | 23 => (2861596529390417/221186126039868 : ℝ)
  | 24 => (-2277597237678087/153601476416575 : ℝ)
  | 25 => (408799504198631/27927541166650 : ℝ)
  | 26 => (-933296981283667/75404361149955 : ℝ)
  | 27 => (12120740016671/1362319081300 : ℝ)
  | 28 => (-4179565522990/776521876341 : ℝ)
  | 29 => (49588065527/18343036449 : ℝ)
  | 30 => (-52446394/47398027 : ℝ)
  | 31 => (18730855/52101648 : ℝ)
  | 32 => (-183379/2056644 : ℝ)
  | 33 => (2415/152344 : ℝ)
  | 34 => (-1/556 : ℝ)
  | 35 => (1/10224 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (54660269573/454196235554003018607326164330196400 : ℝ)
  | 1 => (-929224582741/3110933120232897387721412084453400 : ℝ)
  | 2 => (929224582741/7541656049049448212657968689584 : ℝ)
  | 3 => (-143100585742114/7070302545983857699366845646485 : ℝ)
  | 4 => (316865582714681/178995001164148296186502421430 : ℝ)
  | 5 => (-316865582714681/3314722243780524003453748545 : ℝ)
  | 6 => (835372899884159/239618475454013783382198690 : ℝ)
  | 7 => (-2184821430466262/23961847545401378338219869 : ℝ)
  | 8 => (95039732225282397/53248550100891951862710820 : ℝ)
  | 9 => (-24225814096640611/897447473610538514540070 : ℝ)
  | 10 => (2204549082794295601/6820600799440092710504532 : ℝ)
  | 11 => (-19526006161892332466/6252217399486751651295821 : ℝ)
  | 12 => (48815015404730831165/1974384441943184731988154 : ℝ)
  | 13 => (-751000236995858941/4626017905208961415155 : ℝ)
  | 14 => (8261002606954448351/9252035810417922830310 : ℝ)
  | 15 => (-569724317720996438/137406472431949348965 : ℝ)
  | 16 => (174592936075789231/10672347373355289240 : ℝ)
  | 17 => (-6535564452034891/118581637481725436 : ℝ)
  | 18 => (15872085097799021/99741564236965320 : ℝ)
  | 19 => (-1670745799768318/4232153528403345 : ℝ)
  | 20 => (64259453837243/76255018529790 : ℝ)
  | 21 => (-64259453837243/41501625129045 : ℝ)
  | 22 => (19213576697335657/7852107474415314 : ℝ)
  | 23 => (-21719695396988134/6543422895346095 : ℝ)
  | 24 => (27496210130229659/7138279522195740 : ℝ)
  | 25 => (-67898804607301811/17845698805489350 : ℝ)
  | 26 => (307234409987791/96724654772300 : ℝ)
  | 27 => (-57968756601470/26115656788521 : ℝ)
  | 28 => (526988696377/411270185646 : ℝ)
  | 29 => (-18172024013/30287339253 : ℝ)
  | 30 => (308000407/1387206378 : ℝ)
  | 31 => (-2280278/36505431 : ℝ)
  | 32 => (814385/64898544 : ℝ)
  | 33 => (-1139/710568 : ℝ)
  | 34 => (1/10224 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 36 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 36 t + (0 : ℝ) * t + (54660269573/454196235554003018607326164330196400 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 35 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (147573952589676412928/11727621212230005150598236822563287208325 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (147573952589676412928/11727621212230005150598236822563287208325 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 36
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 36

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 36 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 36 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4970 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (147573952589676412928/11727621212230005150598236822563287208325 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4970)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (147573952589676412928/11727621212230005150598236822563287208325 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (147573952589676412928/11727621212230005150598236822563287208325 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(147573952589676412928/11727621212230005150598236822563287208325 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (54660269573/454196235554003018607326164330196400 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 36 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 36 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (54660269573/454196235554003018607326164330196400 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 36, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 69) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 34 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 70 * basis u / 2 = (21778071482940061661655974875633165533184/19392731000954151746924547769397679993739004628863529286011849423516122644852093125 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 69` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 69) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-70 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 70 * basis u / 2 = (21778071482940061661655974875633165533184/19392731000954151746924547769397679993739004628863529286011849423516122644852093125 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 70]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp70
