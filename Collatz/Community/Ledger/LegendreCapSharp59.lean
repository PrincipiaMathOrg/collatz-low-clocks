import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-59 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-59 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B59(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3540 B = 0`;
* `basis_abs_le`: the sharp bound `|B59(u)| ≤ B59(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B59/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B59(u)/2 du = 0` for every `p ≤ 58` and every real `c`;
* `moment_top`: the `p = 59` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp59

noncomputable def coeff : ℕ → ℝ
  | 0 => (-6444233956237/44239864333868459648064891387 : ℝ)
  | 1 => (186882784730873/2175731032813202933511388101 : ℝ)
  | 2 => (-18314512903625554/1208739462674001629728548945 : ℝ)
  | 3 => (7849076958696666/6198663911148726306300251 : ℝ)
  | 4 => (-17006333410509443/277552115424569834610459 : ℝ)
  | 5 => (7730151550231565/4022494426443041081311 : ℝ)
  | 6 => (-2378508169302020/56654851076662550441 : ℝ)
  | 7 => (1563019654112756/2328281551095721251 : ℝ)
  | 8 => (-6321035365897175/776093850365240417 : ℝ)
  | 9 => (179317792748346175/2328281551095721251 : ℝ)
  | 10 => (-51233655070956050/88415755104900807 : ℝ)
  | 11 => (34628280700132350/9823972789433423 : ℝ)
  | 12 => (-2077696842007941/118361117944981 : ℝ)
  | 13 => (111195256914869435/1538694533284753 : ℝ)
  | 14 => (-381240880850980920/1538694533284753 : ℝ)
  | 15 => (381240880850980920/535949781256487 : ℝ)
  | 16 => (-70760618036735095/41226906250499 : ℝ)
  | 17 => (4638090930138939/1329900201629 : ℝ)
  | 18 => (-293745758908799470/49206307460273 : ℝ)
  | 19 => (13081794931161110/1521844560627 : ℝ)
  | 20 => (-5264624789369715/507281520209 : ℝ)
  | 21 => (52471343415645/5022589309 : ℝ)
  | 22 => (-424010855884/48763003 : ℝ)
  | 23 => (6630808065420/1121549069 : ℝ)
  | 24 => (-33830653395/10481767 : ℝ)
  | 25 => (132669229/96163 : ℝ)
  | 26 => (-15019158/33787 : ℝ)
  | 27 => (455126/4485 : ℝ)
  | 28 => (-1711/117 : ℝ)
  | 29 => (1 : ℝ)
  | _ => 0

/-- The degree-59 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 30 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-6444233956237/176959457335473838592259565548 : ℝ)
  | 1 => (186882784730873/17405848262505623468091104808 : ℝ)
  | 2 => (-9157256451812777/7252436776044009778371293670 : ℝ)
  | 3 => (3924538479348333/49589311289189810450402008 : ℝ)
  | 4 => (-17006333410509443/5551042308491396692209180 : ℝ)
  | 5 => (7730151550231565/96539866234632985951464 : ℝ)
  | 6 => (-84946720332215/56654851076662550441 : ℝ)
  | 7 => (390754913528189/18626252408765770008 : ℝ)
  | 8 => (-6321035365897175/27939378613148655012 : ℝ)
  | 9 => (35863558549669235/18626252408765770008 : ℝ)
  | 10 => (-2328802503225275/176831510209801614 : ℝ)
  | 11 => (5771380116688725/78591782315467384 : ℝ)
  | 12 => (-2077696842007941/6154778133139012 : ℝ)
  | 13 => (15885036702124205/12309556266278024 : ℝ)
  | 14 => (-6354014680849682/1538694533284753 : ℝ)
  | 15 => (47655110106372615/4287598250051896 : ℝ)
  | 16 => (-4162389296278535/164907625001996 : ℝ)
  | 17 => (1546030310046313/31917604839096 : ℝ)
  | 18 => (-7730151550231565/98412614920546 : ℝ)
  | 19 => (1308179493116111/12174756485016 : ℝ)
  | 20 => (-250696418541415/2029126080836 : ℝ)
  | 21 => (4770122128695/40180714472 : ℝ)
  | 22 => (-106002713971/1121549069 : ℝ)
  | 23 => (552567338785/8972392552 : ℝ)
  | 24 => (-6766130679/209635340 : ℝ)
  | 25 => (132669229/10000952 : ℝ)
  | 26 => (-2503193/608166 : ℝ)
  | 27 => (32509/35880 : ℝ)
  | 28 => (-59/468 : ℝ)
  | 29 => (1/120 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-6444233956237/530878372006421515776778696644 : ℝ)
  | 1 => (186882784730873/87029241312528117340455524040 : ℝ)
  | 2 => (-1308179493116111/7252436776044009778371293670 : ℝ)
  | 3 => (1308179493116111/148767933867569431351206024 : ℝ)
  | 4 => (-1546030310046313/5551042308491396692209180 : ℝ)
  | 5 => (594627042325505/96539866234632985951464 : ℝ)
  | 6 => (-16989344066443/169964553229987651323 : ℝ)
  | 7 => (22985583148717/18626252408765770008 : ℝ)
  | 8 => (-332686071889325/27939378613148655012 : ℝ)
  | 9 => (5123365507095605/55878757226297310024 : ℝ)
  | 10 => (-101252282748925/176831510209801614 : ℝ)
  | 11 => (230855204667549/78591782315467384 : ℝ)
  | 12 => (-76951734889183/6154778133139012 : ℝ)
  | 13 => (547759886280145/12309556266278024 : ℝ)
  | 14 => (-6354014680849682/47699530531827343 : ℝ)
  | 15 => (1444094245647655/4287598250051896 : ℝ)
  | 16 => (-118925408465101/164907625001996 : ℝ)
  | 17 => (1546030310046313/1180951379046552 : ℝ)
  | 18 => (-594627042325505/295237844761638 : ℝ)
  | 19 => (31906816905271/12174756485016 : ℝ)
  | 20 => (-5830149268405/2029126080836 : ℝ)
  | 21 => (106002713971/40180714472 : ℝ)
  | 22 => (-2255376893/1121549069 : ℝ)
  | 23 => (11276884465/8972392552 : ℝ)
  | 24 => (-132669229/209635340 : ℝ)
  | 25 => (2503193/10000952 : ℝ)
  | 26 => (-227563/3040830 : ℝ)
  | 27 => (1711/107640 : ℝ)
  | 28 => (-1/468 : ℝ)
  | 29 => (1/7320 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (109224304343/5308783720064215157767786966440 : ℝ)
  | 1 => (-5351990912807/442398643338684596480648913870 : ℝ)
  | 2 => (16055972738421/7562369971601446093686306220 : ℝ)
  | 3 => (-9939411695213/56435596802995866370793330 : ℝ)
  | 4 => (49697058476065/5888931840312612143039304 : ℝ)
  | 5 => (-903582881383/3455945915676415576901 : ℝ)
  | 6 => (1598646636293/284050349233677992622 : ℝ)
  | 7 => (-12560794999445/142025174616838996311 : ℝ)
  | 8 => (398251088511815/378733798978237323496 : ℝ)
  | 9 => (-104802918029425/10786722122797898454 : ℝ)
  | 10 => (170679037933635/2397049360621755212 : ℝ)
  | 11 => (-6071586329655/14440056389287682 : ℝ)
  | 12 => (116979229951353/57760225557150728 : ℝ)
  | 13 => (-753866148575386/93860366530369933 : ℝ)
  | 14 => (27852197607465/1054610859891797 : ℝ)
  | 15 => (-181967691035438/2514841281280439 : ℝ)
  | 16 => (107526362884577/648991298394952 : ℝ)
  | 17 => (-51504224238831/162247824598738 : ℝ)
  | 18 => (188848822209047/371330072792988 : ℝ)
  | 19 => (-42051357172055/61888345465498 : ℝ)
  | 20 => (1846157144139/2451023582792 : ℝ)
  | 21 => (-2044470813/2974543183 : ℝ)
  | 22 => (3035729389/5949086366 : ℝ)
  | 23 => (-193769961/639387787 : ℝ)
  | 24 => (6590815/46927544 : ℝ)
  | 25 => (-77539/1585390 : ℝ)
  | 26 => (4389/364780 : ℝ)
  | 27 => (-133/71370 : ℝ)
  | 28 => (1/7320 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 30 t + (109224304343/5308783720064215157767786966440 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 30 t + (109224304343/5308783720064215157767786966440 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 29 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (18014398509481984/761146865864206848244956456313335 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-18014398509481984/761146865864206848244956456313335 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 30
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 30

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 30 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 30 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3540 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (18014398509481984/761146865864206848244956456313335 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3540)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (18014398509481984/761146865864206848244956456313335 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (18014398509481984/761146865864206848244956456313335 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(18014398509481984/761146865864206848244956456313335 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 30 x).add_const (109224304343/5308783720064215157767786966440 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 30 x).add
      ((hasDerivAt_id x).const_mul (109224304343/5308783720064215157767786966440 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 30, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 30, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 58) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 28 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 59 * basis u / 2 = (324518553658426726783156020576256/68942001618373682178132251100552508091852558084163869007184159844775 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 58` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 58) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-59 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 59 * basis u / 2 = (324518553658426726783156020576256/68942001618373682178132251100552508091852558084163869007184159844775 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 59]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp59
