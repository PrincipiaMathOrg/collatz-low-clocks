import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-65 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-65 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B65(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4290 B = 0`;
* `basis_abs_le`: the sharp bound `|B65(u)| ≤ B65(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B65/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B65(u)/2 du = 0` for every `p ≤ 64` and every real `c`;
* `moment_top`: the `p = 65` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp65

noncomputable def coeff : ℕ → ℝ
  | 0 => (108504714227/43297667419373853249507253235 : ℝ)
  | 1 => (-3472150855264/1938701526240620294754056115 : ℝ)
  | 2 => (53818338256592/140485617843523209764786675 : ℝ)
  | 3 => (-15376668073312/395734134770487914830385 : ℝ)
  | 4 => (111480843531512/48789139903210838814705 : ℝ)
  | 5 => (-3121463618882336/35778702595687948464117 : ℝ)
  | 6 => (2521182153712656/1084203108960240862549 : ℝ)
  | 7 => (-3121463618882336/68620449934192459655 : ℝ)
  | 8 => (158024095705918260/233309529776254362827 : ℝ)
  | 9 => (-22178820449953440/2810958190075353769 : ℝ)
  | 10 => (12145544532117360/165350481769138457 : ℝ)
  | 11 => (-91883684721235680/165350481769138457 : ℝ)
  | 12 => (32159289652432488/9289352908378565 : ℝ)
  | 13 => (-33350374454374432/1857870581675713 : ℝ)
  | 14 => (145148058278028624/1857870581675713 : ℝ)
  | 15 => (-533770278828879456/1857870581675713 : ℝ)
  | 16 => (189043640418561474/210686354623019 : ℝ)
  | 17 => (-228758690926662624/95766524828645 : ℝ)
  | 18 => (38126448487777104/7016557264673 : ℝ)
  | 19 => (-720337758203616/68121915191 : ℝ)
  | 20 => (49163051997396792/2792998522831 : ℝ)
  | 21 => (-28093172569941024/1122419967119 : ℝ)
  | 22 => (1560731809441168/51487154455 : ℝ)
  | 23 => (-199242358652064/6401105689 : ℝ)
  | 24 => (1524813969276/56646953 : ℝ)
  | 25 => (-4066170584736/209347435 : ℝ)
  | 26 => (2416686290928/209347435 : ℝ)
  | 27 => (-3759289785888/677300525 : ℝ)
  | 28 => (2355444728/1119505 : ℝ)
  | 29 => (-16519776/27305 : ℝ)
  | 30 => (677040/5461 : ℝ)
  | 31 => (-2080/129 : ℝ)
  | 32 => (1 : ℝ)
  | _ => 0

/-- The degree-65 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 33 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (108504714227/173190669677495412998029012940 : ℝ)
  | 1 => (-434018856908/1938701526240620294754056115 : ℝ)
  | 2 => (13454584564148/421456853530569629294360025 : ℝ)
  | 3 => (-961041754582/395734134770487914830385 : ℝ)
  | 4 => (27870210882878/243945699516054194073525 : ℝ)
  | 5 => (-390182952360292/107336107787063845392351 : ℝ)
  | 6 => (90042219775452/1084203108960240862549 : ℝ)
  | 7 => (-97545738090073/68620449934192459655 : ℝ)
  | 8 => (4389558214053285/233309529776254362827 : ℝ)
  | 9 => (-554470511248836/2810958190075353769 : ℝ)
  | 10 => (3036386133029340/1818855299460523027 : ℝ)
  | 11 => (-1914243431692410/165350481769138457 : ℝ)
  | 12 => (618447877931394/9289352908378565 : ℝ)
  | 13 => (-595542400970972/1857870581675713 : ℝ)
  | 14 => (12095671523169052/9289352908378565 : ℝ)
  | 15 => (-16680321213402483/3715741163351426 : ℝ)
  | 16 => (5560107071134161/421372709246038 : ℝ)
  | 17 => (-3177204040648092/95766524828645 : ℝ)
  | 18 => (501663795891804/7016557264673 : ℝ)
  | 19 => (-45021109887726/340609575955 : ℝ)
  | 20 => (585274428540438/2792998522831 : ℝ)
  | 21 => (-3511646571242628/12346619638309 : ℝ)
  | 22 => (390182952360292/1184204552465 : ℝ)
  | 23 => (-2075441235959/6401105689 : ℝ)
  | 24 => (381203492319/1416173825 : ℝ)
  | 25 => (-39097794084/209347435 : ℝ)
  | 26 => (22376724916/209347435 : ℝ)
  | 27 => (-33565087374/677300525 : ℝ)
  | 28 => (20305558/1119505 : ℝ)
  | 29 => (-688324/136525 : ℝ)
  | 30 => (5460/5461 : ℝ)
  | 31 => (-65/516 : ℝ)
  | 32 => (1/132 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (108504714227/519572009032486238994087038820 : ℝ)
  | 1 => (-434018856908/9693507631203101473770280575 : ℝ)
  | 2 => (1922083509164/421456853530569629294360025 : ℝ)
  | 3 => (-961041754582/3561607212934391233473465 : ℝ)
  | 4 => (27870210882878/2683402694676596134808775 : ℝ)
  | 5 => (-30014073258484/107336107787063845392351 : ℝ)
  | 6 => (30014073258484/5421015544801204312745 : ℝ)
  | 7 => (-97545738090073/1166547648881271814135 : ℝ)
  | 8 => (231029379687015/233309529776254362827 : ℝ)
  | 9 => (-26403357678516/2810958190075353769 : ℝ)
  | 10 => (132016788392580/1818855299460523027 : ℝ)
  | 11 => (-382848686338482/826752408845692285 : ℝ)
  | 12 => (22905476960422/9289352908378565 : ℝ)
  | 13 => (-20535944861068/1857870581675713 : ℝ)
  | 14 => (390182952360292/9289352908378565 : ℝ)
  | 15 => (-5560107071134161/40873152796865686 : ℝ)
  | 16 => (794301010162023/2106863546230190 : ℝ)
  | 17 => (-3177204040648092/3543361418659865 : ℝ)
  | 18 => (12863174253636/7016557264673 : ℝ)
  | 19 => (-45021109887726/13964992614155 : ℝ)
  | 20 => (585274428540438/120098936481733 : ℝ)
  | 21 => (-390182952360292/61733098191545 : ℝ)
  | 22 => (8301764943836/1184204552465 : ℝ)
  | 23 => (-42355943591/6401105689 : ℝ)
  | 24 => (127067830773/24074955025 : ℝ)
  | 25 => (-737694228/209347435 : ℝ)
  | 26 => (22376724916/11514108925 : ℝ)
  | 27 => (-588861182/677300525 : ℝ)
  | 28 => (344162/1119505 : ℝ)
  | 29 => (-11284/136525 : ℝ)
  | 30 => (260/16383 : ℝ)
  | 31 => (-1/516 : ℝ)
  | 32 => (1/8844 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-8346516479/28576460496786743144674787135100 : ℝ)
  | 1 => (258742010849/1242454804208119267159773353700 : ℝ)
  | 2 => (-258742010849/5833121146516991864599874900 : ℝ)
  | 3 => (1071931187803/239717307391109254709583900 : ℝ)
  | 4 => (-7503518314621/28766076886933110565150068 : ℝ)
  | 5 => (157573884607041/15981153826073950313972260 : ℝ)
  | 6 => (-52524628202347/202293086405999371062940 : ℝ)
  | 7 => (202594994494767/40458617281199874212588 : ℝ)
  | 8 => (-607784983484301/8286704744342142911012 : ℝ)
  | 9 => (408744287138565/487453220255420171236 : ℝ)
  | 10 => (-338673837914811/44313929114129106476 : ℝ)
  | 11 => (309223938965697/5477002474780001924 : ℝ)
  | 12 => (-9379792815292809/27385012373900009620 : ℝ)
  | 13 => (47219640753909953/27385012373900009620 : ℝ)
  | 14 => (-39776150585805921/5477002474780001924 : ℝ)
  | 15 => (7270909246867749/282319715194845460 : ℝ)
  | 16 => (-21812727740603247/282319715194845460 : ℝ)
  | 17 => (549900699342939/2795244704899460 : ℝ)
  | 18 => (-427700543933397/1004117029915340 : ℝ)
  | 19 => (157573884607041/200823405983068 : ℝ)
  | 20 => (-472721653821123/384755123612420 : ℝ)
  | 21 => (22510554943863/13798557393940 : ℝ)
  | 22 => (-7503518314621/4102273819820 : ℝ)
  | 23 => (1436843932587/834976087220 : ℝ)
  | 24 => (-9774448521/7260661628 : ℝ)
  | 25 => (2668424446233/3085781191900 : ℝ)
  | 26 => (-81330788637/181516540700 : ℝ)
  | 27 => (3012251431/16501503700 : ℝ)
  | 28 => (-22648507/402475700 : ℝ)
  | 29 => (198555/16099028 : ℝ)
  | 30 => (-217/126764 : ℝ)
  | 31 => (1/8844 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 33 t + (-8346516479/28576460496786743144674787135100 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 33 t + (-8346516479/28576460496786743144674787135100 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 32 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (9223372036854775808/23766906456990174536396083255023778275 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-9223372036854775808/23766906456990174536396083255023778275 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 33
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 33

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 33 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 33 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4290 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (9223372036854775808/23766906456990174536396083255023778275 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4290)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (9223372036854775808/23766906456990174536396083255023778275 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (9223372036854775808/23766906456990174536396083255023778275 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(9223372036854775808/23766906456990174536396083255023778275 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 33 x).add_const (-8346516479/28576460496786743144674787135100 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 33 x).add
      ((hasDerivAt_id x).const_mul (-8346516479/28576460496786743144674787135100 : ℝ))).add_const (0 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 33, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 64) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 31 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 65 * basis u / 2 = (85070591730234615865843651857942052864/73997425372127083894133824434018853133964644208055971725333868770983418806875 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 64` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 64) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-65 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 65 * basis u / 2 = (85070591730234615865843651857942052864/73997425372127083894133824434018853133964644208055971725333868770983418806875 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 65]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp65
