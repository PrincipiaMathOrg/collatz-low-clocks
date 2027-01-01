import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-60 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-60 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B60(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3660 B = 0`;
* `basis_abs_le`: the sharp bound `|B60(u)| ≤ B60(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B60/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B60(u)/2 du = 0` for every `p ≤ 59` and every real `c`;
* `moment_top`: the `p = 60` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp60

noncomputable def coeff : ℕ → ℝ
  | 0 => (54153226523/44239864333868459648064891387 : ℝ)
  | 1 => (-541532265230/241747892534800325945709789 : ℝ)
  | 2 => (54965524920845/80582630844933441981903263 : ℝ)
  | 3 => (-1539034697783660/18595991733446178918900753 : ℝ)
  | 4 => (494689724287605/92517371808189944870153 : ℝ)
  | 5 => (-857462188765182/4022494426443041081311 : ℝ)
  | 6 => (324796283623175/56654851076662550441 : ℝ)
  | 7 => (-85660558318200/776093850365240417 : ℝ)
  | 8 => (1231370525824125/776093850365240417 : ℝ)
  | 9 => (-695313890248689250/39580786368627261267 : ℝ)
  | 10 => (25616827535478025/167007537420368191 : ℝ)
  | 11 => (-179650478820235500/167007537420368191 : ℝ)
  | 12 => (12367243107190125/2012139005064677 : ℝ)
  | 13 => (-44522075185884450/1538694533284753 : ℝ)
  | 14 => (174201452909849475/1538694533284753 : ℝ)
  | 15 => (-6407409762201360/17288702621177 : ℝ)
  | 16 => (42048626564446425/41226906250499 : ℝ)
  | 17 => (-3148025518193850/1329900201629 : ℝ)
  | 18 => (6171129388840325/1329900201629 : ℝ)
  | 19 => (-3897555403478100/507281520209 : ℝ)
  | 20 => (5441586967163655/507281520209 : ℝ)
  | 21 => (-63200777783550/5022589309 : ℝ)
  | 22 => (601275898575/48763003 : ℝ)
  | 23 => (-11223816773400/1121549069 : ℝ)
  | 24 => (69651345225/10481767 : ℝ)
  | 25 => (-341149446/96163 : ℝ)
  | 26 => (852873615/574379 : ℝ)
  | 27 => (-7151980/15249 : ℝ)
  | 28 => (162545/1547 : ℝ)
  | 29 => (-1770/119 : ℝ)
  | 30 => (1 : ℝ)
  | _ => 0

/-- The degree-60 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 31 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (54153226523/88479728667736919296129782774 : ℝ)
  | 1 => (-270766132615/725243677604400977837129367 : ℝ)
  | 2 => (10993104984169/161165261689866883963806526 : ℝ)
  | 3 => (-109931049841690/18595991733446178918900753 : ℝ)
  | 4 => (54965524920845/185034743616379889740306 : ℝ)
  | 5 => (-38975554034781/4022494426443041081311 : ℝ)
  | 6 => (24984329509475/113309702153325100882 : ℝ)
  | 7 => (-2855351943940/776093850365240417 : ℝ)
  | 8 => (1231370525824125/26387190912418174178 : ℝ)
  | 9 => (-18297733953912875/39580786368627261267 : ℝ)
  | 10 => (3659546790782575/1002045224522209146 : ℝ)
  | 11 => (-3905445191744250/167007537420368191 : ℝ)
  | 12 => (494689724287605/4024278010129354 : ℝ)
  | 13 => (-824482873812675/1538694533284753 : ℝ)
  | 14 => (6006946652063775/3077389066569506 : ℝ)
  | 15 => (-3203704881100680/535949781256487 : ℝ)
  | 16 => (1274200804983225/82453812500998 : ℝ)
  | 17 => (-44971793117055/1329900201629 : ℝ)
  | 18 => (6171129388840325/98412614920546 : ℝ)
  | 19 => (-49968659018950/507281520209 : ℝ)
  | 20 => (132721633345455/1014563040418 : ℝ)
  | 21 => (-734892764925/5022589309 : ℝ)
  | 22 => (13361686635/97526006 : ℝ)
  | 23 => (-119402306100/1121549069 : ℝ)
  | 24 => (1421456025/20963534 : ℝ)
  | 25 => (-56858241/1634771 : ℝ)
  | 26 => (16091955/1148758 : ℝ)
  | 27 => (-65018/15249 : ℝ)
  | 28 => (8555/9282 : ℝ)
  | 29 => (-15/119 : ℝ)
  | 30 => (1/122 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (54153226523/176959457335473838592259565548 : ℝ)
  | 1 => (-270766132615/2900974710417603911348517468 : ℝ)
  | 2 => (10993104984169/966991570139201303782839156 : ℝ)
  | 3 => (-54965524920845/74383966933784715675603012 : ℝ)
  | 4 => (10993104984169/370069487232759779480612 : ℝ)
  | 5 => (-12991851344927/16089977705772164325244 : ℝ)
  | 6 => (3569189929925/226619404306650201764 : ℝ)
  | 7 => (-713837985985/3104375401460961668 : ℝ)
  | 8 => (410456841941375/158323145474509045068 : ℝ)
  | 9 => (-3659546790782575/158323145474509045068 : ℝ)
  | 10 => (332686071889325/2004090449044418292 : ℝ)
  | 11 => (-650907531957375/668030149681472764 : ℝ)
  | 12 => (494689724287605/104631228263363204 : ℝ)
  | 13 => (-117783267687525/6154778133139012 : ℝ)
  | 14 => (400463110137585/6154778133139012 : ℝ)
  | 15 => (-400463110137585/2143799125025948 : ℝ)
  | 16 => (74952988528425/164907625001996 : ℝ)
  | 17 => (-4996865901895/5319600806516 : ℝ)
  | 18 => (324796283623175/196825229841092 : ℝ)
  | 19 => (-4996865901895/2029126080836 : ℝ)
  | 20 => (6320077778355/2029126080836 : ℝ)
  | 21 => (-66808433175/20090357236 : ℝ)
  | 22 => (13361686635/4486196276 : ℝ)
  | 23 => (-9950192175/4486196276 : ℝ)
  | 24 => (56858241/41927068 : ℝ)
  | 25 => (-56858241/85008092 : ℝ)
  | 26 => (1787995/6892548 : ℝ)
  | 27 => (-32509/426972 : ℝ)
  | 28 => (295/18564 : ℝ)
  | 29 => (-1/476 : ℝ)
  | 30 => (1/7564 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-917851297/5485743177399688996360046531988 : ℝ)
  | 1 => (186323813291/609527019711076555151116281332 : ℝ)
  | 2 => (-6521333465185/70330040735893448671282647846 : ℝ)
  | 3 => (3912800079111/349900700178574371498918646 : ℝ)
  | 4 => (-21799886155047/30426147841615162739036404 : ℝ)
  | 5 => (12111047863915/428537293543875531535724 : ℝ)
  | 6 => (-1101004351265/1467593471040669628547 : ℝ)
  | 7 => (20870686878375/1467593471040669628547 : ℝ)
  | 8 => (-1178498119065575/5870373884162678514188 : ℝ)
  | 9 => (8249486833459025/3789735039142994990172 : ℝ)
  | 10 => (-11722954973862825/631622506523832498362 : ℝ)
  | 11 => (964225733780925/7609909717154608414 : ℝ)
  | 12 => (-628842869857125/895283496135836284 : ℝ)
  | 13 => (37202344180747515/11638685449765871692 : ℝ)
  | 14 => (-393675599796270/32692936656645707 : ℝ)
  | 15 => (95025144778410/2514841281280439 : ℝ)
  | 16 => (-997764020173305/10059365125121756 : ℝ)
  | 17 => (2196503680773675/10059365125121756 : ℝ)
  | 18 => (-20919082674035/51852397552174 : ℝ)
  | 19 => (1198993738527585/1918538709430438 : ℝ)
  | 20 => (-30743429193015/37990865533276 : ℝ)
  | 21 => (321359887035/368843354692 : ℝ)
  | 22 => (-71337818475/92210838673 : ℝ)
  | 23 => (11096993985/19821021397 : ℝ)
  | 24 => (-236106255/727376932 : ℝ)
  | 25 => (2891097/19658836 : ℝ)
  | 26 => (-963699/19223906 : ℝ)
  | 27 => (30305/2507466 : ℝ)
  | 28 => (-1653/900116 : ℝ)
  | 29 => (1/7564 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 31 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 31 t + (0 : ℝ) * t + (-917851297/5485743177399688996360046531988 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 30 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (72057594037927936/6038431802522707662743321220085791 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (72057594037927936/6038431802522707662743321220085791 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 31
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 31

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 31 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 31 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3660 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (72057594037927936/6038431802522707662743321220085791 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3660)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (72057594037927936/6038431802522707662743321220085791 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (72057594037927936/6038431802522707662743321220085791 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(72057594037927936/6038431802522707662743321220085791 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-917851297/5485743177399688996360046531988 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 31 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 31 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-917851297/5485743177399688996360046531988 : ℝ))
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
      = ∑ j ∈ Finset.range 31, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 31, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 59) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 29 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 60 * basis u / 2 = (5192296858534827628530496329220096/4411981694679833998590783482652691395620377706017224665930865411577401 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 59` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 59) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-60 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 60 * basis u / 2 = (5192296858534827628530496329220096/4411981694679833998590783482652691395620377706017224665930865411577401 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 60]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp60
