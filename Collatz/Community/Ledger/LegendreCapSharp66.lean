import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-66 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-66 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B66(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4422 B = 0`;
* `basis_abs_le`: the sharp bound `|B66(u)| ≤ B66(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B66/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B66(u)/2 du = 0` for every `p ≤ 65` and every real `c`;
* `moment_top`: the `p = 66` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp66

noncomputable def coeff : ℕ → ℝ
  | 0 => (-108504714227/5671994431937974775685450173785 : ℝ)
  | 1 => (325514142681/7696057573864280564023677305 : ℝ)
  | 2 => (-5208226282896/334611198863664372348855535 : ℝ)
  | 3 => (53818338256592/23564168934060871292172925 : ℝ)
  | 4 => (-11532501054984/64559366942632524088145 : ℝ)
  | 5 => (111480843531512/12911873388526504817629 : ℝ)
  | 6 => (-10925122666088176/38735620165579514452887 : ℝ)
  | 7 => (1080506637305424/163441435297803858451 : ℝ)
  | 8 => (-94814457423550956/817207176489019292255 : ℝ)
  | 9 => (52674698568639420/33475956627261031249 : ℝ)
  | 10 => (-33268230674930160/1969173919250648897 : ℝ)
  | 11 => (3169987122882630960/21660913111757137867 : ℝ)
  | 12 => (-22970921180308920/22125549654501673 : ℝ)
  | 13 => (675345082701082248/110627748272508365 : ℝ)
  | 14 => (-664625319483604752/22125549654501673 : ℝ)
  | 15 => (2757813107282543856/22125549654501673 : ℝ)
  | 16 => (-100081927280414898/228098450046409 : ℝ)
  | 17 => (300245781841244694/228098450046409 : ℝ)
  | 18 => (-38126448487777104/11292002477545 : ℝ)
  | 19 => (6019965550701648/811270080911 : ℝ)
  | 20 => (-11345319691706952/811270080911 : ℝ)
  | 21 => (7023293142485256/310860498293 : ℝ)
  | 22 => (-42139758854911536/1348963446721 : ℝ)
  | 23 => (14046586284970512/381156747845 : ℝ)
  | 24 => (-24905294831508/674613713 : ℝ)
  | 25 => (4574441907828/146655155 : ℝ)
  | 26 => (-54893302893936/2493137635 : ℝ)
  | 27 => (1879644892944/146655155 : ℝ)
  | 28 => (-4430591533368/733275775 : ℝ)
  | 29 => (8041000968/3576955 : ℝ)
  | 30 => (-454293840/715391 : ℝ)
  | 31 => (720720/5633 : ℝ)
  | 32 => (-2145/131 : ℝ)
  | 33 => (1 : ℝ)
  | _ => 0

/-- The degree-66 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 34 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-108504714227/11343988863875949551370900347570 : ℝ)
  | 1 => (108504714227/15392115147728561128047354610 : ℝ)
  | 2 => (-2604113141448/1673055994318321861744277675 : ℝ)
  | 3 => (3844167018328/23564168934060871292172925 : ℝ)
  | 4 => (-1922083509164/193678100827897572264435 : ℝ)
  | 5 => (55740421765756/142030607273791552993919 : ℝ)
  | 6 => (-420197025618776/38735620165579514452887 : ℝ)
  | 7 => (180084439550904/817207176489019292255 : ℝ)
  | 8 => (-47407228711775478/13892522000313327968335 : ℝ)
  | 9 => (1386176278122090/33475956627261031249 : ℝ)
  | 10 => (-792100730355480/1969173919250648897 : ℝ)
  | 11 => (68912763540926760/21660913111757137867 : ℝ)
  | 12 => (-2297092118030892/110627748272508365 : ℝ)
  | 13 => (12506390420390412/110627748272508365 : ℝ)
  | 14 => (-11459057232475944/22125549654501673 : ℝ)
  | 15 => (44480856569073288/22125549654501673 : ℝ)
  | 16 => (-16680321213402483/2509082950510499 : ℝ)
  | 17 => (21446127274374621/1140492250232045 : ℝ)
  | 18 => (-19063224243888552/417804091669165 : ℝ)
  | 19 => (77179045521816/811270080911 : ℝ)
  | 20 => (-5672659845853476/33262073317351 : ℝ)
  | 21 => (3511646571242628/13367001426599 : ℝ)
  | 22 => (-2341097714161752/6744817233605 : ℝ)
  | 23 => (149431768989048/381156747845 : ℝ)
  | 24 => (-254135661546/674613713 : ℝ)
  | 25 => (762406984638/2493137635 : ℝ)
  | 26 => (-517861348056/2493137635 : ℝ)
  | 27 => (939822446472/8066033525 : ℝ)
  | 28 => (-38864838012/733275775 : ℝ)
  | 29 => (68144076/3576955 : ℝ)
  | 30 => (-3723720/715391 : ℝ)
  | 31 => (5720/5633 : ℝ)
  | 32 => (-33/262 : ℝ)
  | 33 => (1/134 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-108504714227/22687977727751899102741800695140 : ℝ)
  | 1 => (108504714227/61568460590914244512189418440 : ℝ)
  | 2 => (-434018856908/1673055994318321861744277675 : ℝ)
  | 3 => (480520877291/23564168934060871292172925 : ℝ)
  | 4 => (-961041754582/968390504139487861322175 : ℝ)
  | 5 => (13935105441439/426091821821374658981757 : ℝ)
  | 6 => (-30014073258484/38735620165579514452887 : ℝ)
  | 7 => (22510554943863/1634414352978038584510 : ℝ)
  | 8 => (-2633734928431971/13892522000313327968335 : ℝ)
  | 9 => (138617627812209/66951913254522062498 : ℝ)
  | 10 => (-396050365177740/21660913111757137867 : ℝ)
  | 11 => (2871365147538615/21660913111757137867 : ℝ)
  | 12 => (-88349696847342/110627748272508365 : ℝ)
  | 13 => (446656800728229/110627748272508365 : ℝ)
  | 14 => (-1909842872079324/110627748272508365 : ℝ)
  | 15 => (5560107071134161/88502198618006692 : ℝ)
  | 16 => (-16680321213402483/85308820317356966 : ℝ)
  | 17 => (2382903030486069/4561969000928180 : ℝ)
  | 18 => (-501663795891804/417804091669165 : ℝ)
  | 19 => (9647380690227/4056350404555 : ℝ)
  | 20 => (-135063329663178/33262073317351 : ℝ)
  | 21 => (877911642810657/147037015692589 : ℝ)
  | 22 => (-1170548857080876/155130796372915 : ℝ)
  | 23 => (6226323707877/762313495690 : ℝ)
  | 24 => (-127067830773/16865342825 : ℝ)
  | 25 => (29323345563/4986275270 : ℝ)
  | 26 => (-9590024964/2493137635 : ℝ)
  | 27 => (16782543687/8066033525 : ℝ)
  | 28 => (-670083414/733275775 : ℝ)
  | 29 => (5678673/17884775 : ℝ)
  | 30 => (-60060/715391 : ℝ)
  | 31 => (715/45064 : ℝ)
  | 32 => (-1/524 : ℝ)
  | 33 => (1/9112 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (8346516479/3856956213717822847466106118173800 : ℝ)
  | 1 => (-100158197748/20961718552814254605794054990075 : ℝ)
  | 2 => (517484021698/295235472574848656419634577325 : ℝ)
  | 3 => (-1034968043396/4044321542121214471501843525 : ℝ)
  | 4 => (3215793563409/161772861684848578860073741 : ℝ)
  | 5 => (-210098512809388/220599356842975334809191465 : ℝ)
  | 6 => (315147769214082/10238788714230922712662895 : ℝ)
  | 7 => (-7293419801811612/10238788714230922712662895 : ℝ)
  | 8 => (607784983484301/49343560068582760061026 : ℝ)
  | 9 => (-4051899889895340/24671780034291380030513 : ℝ)
  | 10 => (42672903577266186/24671780034291380030513 : ℝ)
  | 11 => (-4064086054977732/277211011621251461017 : ℝ)
  | 12 => (28139378445878427/277211011621251461017 : ℝ)
  | 13 => (-805219137066674988/1386055058106257305085 : ℝ)
  | 14 => (769005577992247806/277211011621251461017 : ℝ)
  | 15 => (-159104602343223684/14289227403157291805 : ℝ)
  | 16 => (11547914686201719/305651923062188060 : ℝ)
  | 17 => (-15397219581602292/141477499041161305 : ℝ)
  | 18 => (366600466228626/1373567951855935 : ℝ)
  | 19 => (-5672659845853476/10164402843733919 : ℝ)
  | 20 => (472721653821123/474972095501585 : ℝ)
  | 21 => (-270126659326356/178659228583165 : ℝ)
  | 22 => (405189988989534/207630995380435 : ℝ)
  | 23 => (-90042219775452/42261176050885 : ℝ)
  | 24 => (1436843932587/734976974798 : ℝ)
  | 25 => (-13723325723484/9187212184975 : ℝ)
  | 26 => (8621063595522/9187212184975 : ℝ)
  | 27 => (-397617188892/835201107725 : ℝ)
  | 28 => (3872894697/20370758725 : ℝ)
  | 29 => (-46858980/814830349 : ℝ)
  | 30 => (79422/6415987 : ℝ)
  | 31 => (-252/149209 : ℝ)
  | 32 => (1/9112 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 34 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 34 t + (0 : ℝ) * t + (8346516479/3856956213717822847466106118173800 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 33 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (18446744073709551616/94347416541385238311148088072973180425 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (18446744073709551616/94347416541385238311148088072973180425 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 34
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 34

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 34 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 34 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4422 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (18446744073709551616/94347416541385238311148088072973180425 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4422)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (18446744073709551616/94347416541385238311148088072973180425 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (18446744073709551616/94347416541385238311148088072973180425 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(18446744073709551616/94347416541385238311148088072973180425 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (8346516479/3856956213717822847466106118173800 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 34 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 34 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (8346516479/3856956213717822847466106118173800 : ℝ))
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
      = ∑ j ∈ Finset.range 34, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 34, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 65) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 32 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 66 * basis u / 2 = (340282366920938463463374607431768211456/1183890856068475833505503786146841577734679518858548388769965101558167223023125 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 65` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 65) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-66 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 66 * basis u / 2 = (340282366920938463463374607431768211456/1183890856068475833505503786146841577734679518858548388769965101558167223023125 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 66]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp66
