import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-52 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-52 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B52(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2756 B = 0`;
* `basis_abs_le`: the sharp bound `|B52(u)| ≤ B52(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B52/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B52(u)/2 du = 0` for every `p ≤ 51` and every real `c`;
* `moment_top`: the `p = 52` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp52

noncomputable def coeff : ℕ → ℝ
  | 0 => (2553858881/8152401063558012891677729 : ℝ)
  | 1 => (-66400330906/153818887991660620597693 : ℝ)
  | 2 => (4150020681625/41950605815907441981189 : ℝ)
  | 3 => (-6640033090600/735975540629955122477 : ℝ)
  | 4 => (5454312895850/12474161705592459703 : ℝ)
  | 5 => (-23998976741740/1840450087710362907 : ℝ)
  | 6 => (53452266379330/204494454190040323 : ℝ)
  | 7 => (-763603805419000/204494454190040323 : ℝ)
  | 8 => (362711807574025/9156468098061507 : ℝ)
  | 9 => (-981455479317950/3052156032687169 : ℝ)
  | 10 => (87814437623185/42988113136439 : ℝ)
  | 11 => (-200718714567280/19432982650719 : ℝ)
  | 12 => (272715644792500/6477660883573 : ℝ)
  | 13 => (-82234255968200/588878262143 : ℝ)
  | 14 => (76360380541900/201262190859 : ℝ)
  | 15 => (-183264913300560/216170501293 : ℝ)
  | 16 => (125994627894135/80738380001 : ℝ)
  | 17 => (-190900951354750/80738380001 : ℝ)
  | 18 => (8181469343775/2784082069 : ℝ)
  | 19 => (-1768966344600/594354599 : ℝ)
  | 20 => (1444655848090/594354599 : ℝ)
  | 21 => (-30201864420/19172729 : ℝ)
  | 22 => (8779611750/11100001 : ℝ)
  | 23 => (-101792600/343299 : ℝ)
  | 24 => (812175/10403 : ℝ)
  | 25 => (-1326/103 : ℝ)
  | 26 => (1 : ℝ)
  | _ => 0

/-- The degree-52 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 27 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (2553858881/16304802127116025783355458 : ℝ)
  | 1 => (-33200165453/461456663974981861793079 : ℝ)
  | 2 => (830004136325/83901211631814883962378 : ℝ)
  | 3 => (-474288077900/735975540629955122477 : ℝ)
  | 4 => (2727156447925/112267455350332137327 : ℝ)
  | 5 => (-1090862579170/1840450087710362907 : ℝ)
  | 6 => (2055856399205/204494454190040323 : ℝ)
  | 7 => (-76360380541900/613483362570120969 : ℝ)
  | 8 => (21335988680825/18312936196123014 : ℝ)
  | 9 => (-25827775771525/3052156032687169 : ℝ)
  | 10 => (12544919660455/257928678818634 : ℝ)
  | 11 => (-4363450316680/19432982650719 : ℝ)
  | 12 => (5454312895850/6477660883573 : ℝ)
  | 13 => (-41117127984100/15899713077861 : ℝ)
  | 14 => (38180190270950/5836603534911 : ℝ)
  | 15 => (-91632456650280/6701285540083 : ℝ)
  | 16 => (3818019027095/161476760002 : ℝ)
  | 17 => (-2727156447925/80738380001 : ℝ)
  | 18 => (221120793075/5568164138 : ℝ)
  | 19 => (-22679055700/594354599 : ℝ)
  | 20 => (17617754245/594354599 : ℝ)
  | 21 => (-351184470/19172729 : ℝ)
  | 22 => (292653725/33300003 : ℝ)
  | 23 => (-1082900/343299 : ℝ)
  | 24 => (16575/20806 : ℝ)
  | 25 => (-13/103 : ℝ)
  | 26 => (1/106 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (2553858881/32609604254232051566710916 : ℝ)
  | 1 => (-33200165453/1845826655899927447172316 : ℝ)
  | 2 => (830004136325/503407269790889303774268 : ℝ)
  | 3 => (-118572019475/1471951081259910244954 : ℝ)
  | 4 => (545431289585/224534910700664274654 : ℝ)
  | 5 => (-545431289585/11042700526262177442 : ℝ)
  | 6 => (293693771315/408988908380080646 : ℝ)
  | 7 => (-19090095135475/2453933450280483876 : ℝ)
  | 8 => (21335988680825/329632851530214252 : ℝ)
  | 9 => (-5165555154305/12208624130748676 : ℝ)
  | 10 => (12544919660455/5674430934009948 : ℝ)
  | 11 => (-545431289585/58298947952157 : ℝ)
  | 12 => (209781265225/6477660883573 : ℝ)
  | 13 => (-1468468856575/15899713077861 : ℝ)
  | 14 => (3818019027095/17509810604733 : ℝ)
  | 15 => (-11454057081285/26805142160332 : ℝ)
  | 16 => (224589354535/322953520004 : ℝ)
  | 17 => (-2727156447925/2906581680036 : ℝ)
  | 18 => (221120793075/211590237244 : ℝ)
  | 19 => (-1133952785/1188709198 : ℝ)
  | 20 => (2516822035/3566127594 : ℝ)
  | 21 => (-175592235/421800038 : ℝ)
  | 22 => (12724075/66600006 : ℝ)
  | 23 => (-270725/4119588 : ℝ)
  | 24 => (663/41612 : ℝ)
  | 25 => (-1/412 : ℝ)
  | 26 => (1/5724 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-150226993/2641377944592796176903584196 : ℝ)
  | 1 => (18778374125/240125267690254197900325836 : ℝ)
  | 2 => (-18778374125/1053180998641465780264587 : ℝ)
  | 3 => (86380520975/53551576202108429504979 : ℝ)
  | 4 => (-135740818675/1755789383675686213278 : ℝ)
  | 5 => (1330260023015/585263127891895404426 : ℝ)
  | 6 => (-39303137043625/877894691837843106639 : ℝ)
  | 7 => (8206149492625/13102905848326016517 : ℝ)
  | 8 => (-37748287666075/5823513710367118452 : ℝ)
  | 9 => (37748287666075/738191878778930508 : ℝ)
  | 10 => (-794700792970/2528054379379899 : ℝ)
  | 11 => (14191085588750/9269532724392963 : ℝ)
  | 12 => (-15116591170625/2528054379379899 : ℝ)
  | 13 => (604663646825/32000688346581 : ℝ)
  | 14 => (-172761041950/3555632038509 : ℝ)
  | 15 => (380074292290/3726987799401 : ℝ)
  | 16 => (-80765787111625/462146487125724 : ℝ)
  | 17 => (431902604875/1770676195884 : ℝ)
  | 18 => (-12340074425/44764285851 : ℝ)
  | 19 => (212449389425/850521431169 : ℝ)
  | 20 => (-3268452145/18290783466 : ℝ)
  | 21 => (284708375/2888018442 : ℝ)
  | 22 => (-6621125/163753623 : ℝ)
  | 23 => (57575/4962231 : ℝ)
  | 24 => (-1225/589572 : ℝ)
  | 25 => (1/5724 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 27 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 27 t + (0 : ℝ) * t + (-150226993/2641377944592796176903584196 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 26 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (562949953421312/197883231015743646919693516017 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (562949953421312/197883231015743646919693516017 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 27
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 27

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 27 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 27 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2756 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (562949953421312/197883231015743646919693516017 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2756)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (562949953421312/197883231015743646919693516017 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (562949953421312/197883231015743646919693516017 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(562949953421312/197883231015743646919693516017 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-150226993/2641377944592796176903584196 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 27 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 27 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-150226993/2641377944592796176903584196 : ℝ))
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
      = ∑ j ∈ Finset.range 27, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 27, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 51) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 25 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 52 * basis u / 2 = (316912650057057350374175801344/4111566177309167686266377154555641683862862533609742732150345 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 51` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 51) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-52 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 52 * basis u / 2 = (316912650057057350374175801344/4111566177309167686266377154555641683862862533609742732150345 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 52]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp52
