import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-61 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-61 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B61(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3782 B = 0`;
* `basis_abs_le`: the sharp bound `|B61(u)| ≤ B61(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B61/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B61(u)/2 du = 0` for every `p ≤ 60` and every real `c`;
* `moment_top`: the `p = 61` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp61

noncomputable def coeff : ℕ → ℝ
  | 0 => (300304256173/7977680453648410756208423037 : ℝ)
  | 1 => (-21021297932110/886408939294267861800935893 : ℝ)
  | 2 => (304808820015595/68185303022635989369302761 : ℝ)
  | 3 => (-1219235280062380/3053073269670268180715049 : ℝ)
  | 4 => (914426460046785/44247438690873451894421 : ℝ)
  | 5 => (-4755017592243282/6855236980276168603361 : ℝ)
  | 6 => (1524044100077975/93907355894194090457 : ℝ)
  | 7 => (-26126470287051000/93907355894194090457 : ℝ)
  | 8 => (525795214526901375/145129550018299957979 : ℝ)
  | 9 => (-18448954895680750/501022612261104573 : ℝ)
  | 10 => (49812178218338025/167007537420368191 : ℝ)
  | 11 => (-43314937581163500/22133529055711447 : ℝ)
  | 12 => (13716396900701775/1301972297394791 : ℝ)
  | 13 => (-795551020240702950/16925639866132283 : ℝ)
  | 14 => (33311249615990025/190175728832947 : ℝ)
  | 15 => (-248723997132725520/453495968755489 : ℝ)
  | 16 => (233178747311930175/160917924397109 : ℝ)
  | 17 => (-521223082226667450/160917924397109 : ℝ)
  | 18 => (376438892719259825/61381063945289 : ℝ)
  | 19 => (-54865587602807100/5580096722299 : ℝ)
  | 20 => (66909253174155/5022589309 : ℝ)
  | 21 => (-740966258850/48763003 : ℝ)
  | 22 => (7780145717925/536393033 : ℝ)
  | 23 => (-1324280122200/115299437 : ℝ)
  | 24 => (7882619775/1057793 : ℝ)
  | 25 => (-1891828746/486013 : ℝ)
  | 26 => (89237205/55913 : ℝ)
  | 27 => (-39660980/80223 : ℝ)
  | 28 => (1565565/14399 : ℝ)
  | 29 => (-1830/121 : ℝ)
  | 30 => (1 : ℝ)
  | _ => 0

/-- The degree-61 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 31 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (300304256173/31910721814593643024833692148 : ℝ)
  | 1 => (-10510648966055/3545635757177071447203743572 : ℝ)
  | 2 => (304808820015595/818223636271631872431633132 : ℝ)
  | 3 => (-304808820015595/12212293078681072722860196 : ℝ)
  | 4 => (182885292009357/176989754763493807577684 : ℝ)
  | 5 => (-792502932040547/27420947921104674413444 : ℝ)
  | 6 => (217720585725425/375629423576776361828 : ℝ)
  | 7 => (-3265808785881375/375629423576776361828 : ℝ)
  | 8 => (175265071508967125/1741554600219599495748 : ℝ)
  | 9 => (-1844895489568075/2004090449044418292 : ℝ)
  | 10 => (49812178218338025/7348331646496200404 : ℝ)
  | 11 => (-3609578131763625/88534116222845788 : ℝ)
  | 12 => (13716396900701775/67702559464529132 : ℝ)
  | 13 => (-56825072874335925/67702559464529132 : ℝ)
  | 14 => (2220749974399335/760702915331788 : ℝ)
  | 15 => (-15545249820795345/1813983875021956 : ℝ)
  | 16 => (13716396900701775/643671697588436 : ℝ)
  | 17 => (-28956837901481525/643671697588436 : ℝ)
  | 18 => (19812573301013675/245524255781156 : ℝ)
  | 19 => (-2743279380140355/22320386889196 : ℝ)
  | 20 => (3186154913055/20090357236 : ℝ)
  | 21 => (-370483129425/2145572132 : ℝ)
  | 22 => (7780145717925/49348159036 : ℝ)
  | 23 => (-55178338425/461197748 : ℝ)
  | 24 => (315304791/4231172 : ℝ)
  | 25 => (-945914373/25272676 : ℝ)
  | 26 => (9915245/670956 : ℝ)
  | 27 => (-9915245/2246244 : ℝ)
  | 28 => (53985/57596 : ℝ)
  | 29 => (-61/484 : ℝ)
  | 30 => (1/124 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (300304256173/95732165443780929074501076444 : ℝ)
  | 1 => (-2102129793211/3545635757177071447203743572 : ℝ)
  | 2 => (43544117145085/818223636271631872431633132 : ℝ)
  | 3 => (-304808820015595/109910637708129654505741764 : ℝ)
  | 4 => (182885292009357/1946887302398431883354524 : ℝ)
  | 5 => (-60961764003119/27420947921104674413444 : ℝ)
  | 6 => (43544117145085/1126888270730329085484 : ℝ)
  | 7 => (-3265808785881375/6385700200805198151076 : ℝ)
  | 8 => (9224477447840375/1741554600219599495748 : ℝ)
  | 9 => (-263556498509725/6012271347133254876 : ℝ)
  | 10 => (2165746879058175/7348331646496200404 : ℝ)
  | 11 => (-144383125270545/88534116222845788 : ℝ)
  | 12 => (1524044100077975/203107678393587396 : ℝ)
  | 13 => (-1959485271528825/67702559464529132 : ℝ)
  | 14 => (2220749974399335/23581790375285428 : ℝ)
  | 15 => (-5181749940265115/19953822625241516 : ℝ)
  | 16 => (391897054305765/643671697588436 : ℝ)
  | 17 => (-28956837901481525/23815852810772132 : ℝ)
  | 18 => (1524044100077975/736572767343468 : ℝ)
  | 19 => (-66909253174155/22320386889196 : ℝ)
  | 20 => (74096625885/20090357236 : ℝ)
  | 21 => (-24698875295/6436716396 : ℝ)
  | 22 => (165535015275/49348159036 : ℝ)
  | 23 => (-7882619775/3228384236 : ℝ)
  | 24 => (105101597/71929924 : ℝ)
  | 25 => (-17847441/25272676 : ℝ)
  | 26 => (1983049/7380516 : ℝ)
  | 27 => (-521855/6738732 : ℝ)
  | 28 => (915/57596 : ℝ)
  | 29 => (-1/484 : ℝ)
  | 30 => (1/7812 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-4923020593/989232376252402933769844456588 : ℝ)
  | 1 => (713837985985/228284394519785292408425643828 : ℝ)
  | 2 => (-999373180379/1703614884476009644838997342 : ℝ)
  | 3 => (142767597197/2743341198834154017454102 : ℝ)
  | 4 => (-1855978763561/695494951817109469213716 : ℝ)
  | 5 => (9279893817805/104800609177920604950012 : ℝ)
  | 6 => (-17845949649625/8733384098160050412501 : ℝ)
  | 7 => (82091368388275/2381832026770922839773 : ℝ)
  | 8 => (-82091368388275/186380411761130901156 : ℝ)
  | 9 => (90732565060725/20708934640125655684 : ℝ)
  | 10 => (-4320598336225/124752618314009974 : ℝ)
  | 11 => (17845949649625/80722282438477042 : ℝ)
  | 12 => (-186311714342085/161444564876954084 : ℝ)
  | 13 => (351922127090605/70745371125856284 : ℝ)
  | 14 => (-24270491523490/1360487906266467 : ℝ)
  | 15 => (24270491523490/453495968755489 : ℝ)
  | 16 => (-8069938431560425/59861467875724548 : ℝ)
  | 17 => (176317982538295/617128534801284 : ℝ)
  | 18 => (-176317982538295/345965996782538 : ℝ)
  | 19 => (713837985985/934201611474 : ℝ)
  | 20 => (-17410682585/18139837116 : ℝ)
  | 21 => (6073493925/6046612372 : ℝ)
  | 22 => (-404899595/466210767 : ℝ)
  | 23 => (60304195/98374749 : ℝ)
  | 24 => (-8614885/24815252 : ℝ)
  | 25 => (1722977/11199804 : ℝ)
  | 26 => (-162545/3165162 : ℝ)
  | 27 => (32509/2678214 : ℝ)
  | 28 => (-1711/945252 : ℝ)
  | 29 => (1/7812 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 31 t + (-4923020593/989232376252402933769844456588 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 31 t + (-4923020593/989232376252402933769844456588 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 30 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (72057594037927936/11977872919758157822818719141481651 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-72057594037927936/11977872919758157822818719141481651 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 31
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 31

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 31 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 31 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3782 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (72057594037927936/11977872919758157822818719141481651 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3782)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (72057594037927936/11977872919758157822818719141481651 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (72057594037927936/11977872919758157822818719141481651 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(72057594037927936/11977872919758157822818719141481651 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 31 x).add_const (-4923020593/989232376252402933769844456588 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 31 x).add
      ((hasDerivAt_id x).const_mul (-4923020593/989232376252402933769844456588 : ℝ))).add_const (0 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 31, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 60) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 29 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 61 * basis u / 2 = (5192296858534827628530496329220096/17646741080870725450423711521719969374097845041293833567065055071353523 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 60` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 60) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-61 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 61 * basis u / 2 = (5192296858534827628530496329220096/17646741080870725450423711521719969374097845041293833567065055071353523 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 61]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp61
