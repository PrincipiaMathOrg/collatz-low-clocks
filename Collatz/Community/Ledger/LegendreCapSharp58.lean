import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-58 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-58 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B58(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3422 B = 0`;
* `basis_abs_le`: the sharp bound `|B58(u)| ≤ B58(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B58/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B58(u)/2 du = 0` for every `p ≤ 57` and every real `c`;
* `moment_top`: the `p = 58` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp58

noncomputable def coeff : ℕ → ℝ
  | 0 => (-109224304343/22308991416224265976374603349 : ℝ)
  | 1 => (3167504825947/378118498580072304684315311 : ℝ)
  | 2 => (-44345067563258/18595991733446178918900753 : ℝ)
  | 3 => (8381217769455762/30993319555743631531501255 : ℝ)
  | 4 => (-101173271645573127/6198663911148726306300251 : ℝ)
  | 5 => (56207373136429515/92517371808189944870153 : ℝ)
  | 6 => (-61317134330650380/4022494426443041081311 : ℝ)
  | 7 => (15497737248406140/56654851076662550441 : ℝ)
  | 8 => (-2841251828874459/776093850365240417 : ℝ)
  | 9 => (29248180591354725/776093850365240417 : ℝ)
  | 10 => (-237064200582559350/776093850365240417 : ℝ)
  | 11 => (19498787060903150/9823972789433423 : ℝ)
  | 12 => (-103004462082597075/9823972789433423 : ℝ)
  | 13 => (5387925708935847/118361117944981 : ℝ)
  | 14 => (-19385129534795640/118361117944981 : ℝ)
  | 15 => (58155388604386920/118361117944981 : ℝ)
  | 16 => (-50885965028838555/41226906250499 : ℝ)
  | 17 => (107304985078638165/41226906250499 : ℝ)
  | 18 => (-6131713433065038/1329900201629 : ℝ)
  | 19 => (337244238818577090/49206307460273 : ℝ)
  | 20 => (-4323644087417655/507281520209 : ℝ)
  | 21 => (4474293707188305/507281520209 : ℝ)
  | 22 => (-37837578919140/5022589309 : ℝ)
  | 23 => (5885845609644/1121549069 : ℝ)
  | 24 => (-3287307388365/1121549069 : ℝ)
  | 25 => (13417581177/10481767 : ℝ)
  | 26 => (-40475358/96163 : ℝ)
  | 27 => (254562/2599 : ℝ)
  | 28 => (-1653/115 : ℝ)
  | 29 => (1 : ℝ)
  | _ => 0

/-- The degree-58 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 30 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-109224304343/44617982832448531952749206698 : ℝ)
  | 1 => (3167504825947/2268710991480433828105891866 : ℝ)
  | 2 => (-22172533781629/92979958667230894594503765 : ℝ)
  | 3 => (598658412103983/30993319555743631531501255 : ℝ)
  | 4 => (-11241474627285903/12397327822297452612600502 : ℝ)
  | 5 => (5109761194220865/185034743616379889740306 : ℝ)
  | 6 => (-2358351320409630/4022494426443041081311 : ℝ)
  | 7 => (516591241613538/56654851076662550441 : ℝ)
  | 8 => (-167132460522027/1552187700730480834 : ℝ)
  | 9 => (1539377925860775/1552187700730480834 : ℝ)
  | 10 => (-5644385728156175/776093850365240417 : ℝ)
  | 11 => (423886675237025/9823972789433423 : ℝ)
  | 12 => (-4120178483303883/19647945578866846 : ℝ)
  | 13 => (199552804034661/236722235889962 : ℝ)
  | 14 => (-334226371289580/118361117944981 : ℝ)
  | 15 => (29077694302193460/3669194656294411 : ℝ)
  | 16 => (-1541998940267835/82453812500998 : ℝ)
  | 17 => (3065856716532519/82453812500998 : ℝ)
  | 18 => (-3065856716532519/49206307460273 : ℝ)
  | 19 => (4323644087417655/49206307460273 : ℝ)
  | 20 => (-105454733839455/1014563040418 : ℝ)
  | 21 => (104053342027635/1014563040418 : ℝ)
  | 22 => (-420417543546/5022589309 : ℝ)
  | 23 => (62615378826/1121549069 : ℝ)
  | 24 => (-67087905885/2243098138 : ℝ)
  | 25 => (263089827/20963534 : ℝ)
  | 26 => (-381843/96163 : ℝ)
  | 27 => (11571/12995 : ℝ)
  | 28 => (-29/230 : ℝ)
  | 29 => (1/118 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-109224304343/89235965664897063905498413396 : ℝ)
  | 1 => (3167504825947/9074843965921735312423567464 : ℝ)
  | 2 => (-22172533781629/557879752003385367567022590 : ℝ)
  | 3 => (598658412103983/247946556445949052252010040 : ℝ)
  | 4 => (-11241474627285903/123973278222974526126005020 : ℝ)
  | 5 => (1703253731406955/740138974465519558961224 : ℝ)
  | 6 => (-168453665743545/4022494426443041081311 : ℝ)
  | 7 => (258295620806769/453238808613300403528 : ℝ)
  | 8 => (-55710820174009/9313126204382885004 : ℝ)
  | 9 => (307875585172155/6208750802921923336 : ℝ)
  | 10 => (-513125975286925/1552187700730480834 : ℝ)
  | 11 => (423886675237025/235775346946402152 : ℝ)
  | 12 => (-316936806407991/39295891157733692 : ℝ)
  | 13 => (28507543433523/946888943559848 : ℝ)
  | 14 => (-11140879042986/118361117944981 : ℝ)
  | 15 => (7269423575548365/29353557250355288 : ℝ)
  | 16 => (-90705820015755/164907625001996 : ℝ)
  | 17 => (340650746281391/329815250003992 : ℝ)
  | 18 => (-161360879817501/98412614920546 : ℝ)
  | 19 => (864728817483531/393650459682184 : ℝ)
  | 20 => (-5021653992355/2029126080836 : ℝ)
  | 21 => (9459394729785/4058252161672 : ℝ)
  | 22 => (-210208771773/115519554107 : ℝ)
  | 23 => (10435896471/8972392552 : ℝ)
  | 24 => (-13417581177/22430981380 : ℝ)
  | 25 => (20237679/83854136 : ℝ)
  | 26 => (-42427/576978 : ℝ)
  | 27 => (1653/103960 : ℝ)
  | 28 => (-1/460 : ℝ)
  | 29 => (1/7080 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (5748647597/8031236909840735751494857205640 : ℝ)
  | 1 => (-40240533179/32914905368199736686454332810 : ℝ)
  | 2 => (2535153590277/7314423415155497041434296180 : ℝ)
  | 3 => (-142813652252271/3657211707577748520717148090 : ℝ)
  | 4 => (102009751608765/43668199493465653978712216 : ℝ)
  | 5 => (-20401950321753/237327171160139423797349 : ℝ)
  | 6 => (14219541133343/6685272427046180952038 : ℝ)
  | 7 => (-1718845631503/45789537171549184603 : ℝ)
  | 8 => (180478791307815/366316297372393476824 : ℝ)
  | 9 => (-1362437934382525/274737223029295107618 : ℝ)
  | 10 => (272487586876505/6955372734918863484 : ℝ)
  | 11 => (-286642786194765/1159228789153143914 : ℝ)
  | 12 => (70622135729145/55866447670031032 : ℝ)
  | 13 => (-36940809458322/6983305958753879 : ℝ)
  | 14 => (127533746939445/6983305958753879 : ℝ)
  | 15 => (-4104534384258/78464111896111 : ℝ)
  | 16 => (2427832088288607/19459099750235528 : ℝ)
  | 17 => (-38949177886983/156928223792222 : ℝ)
  | 18 => (129212352037769/313856447584444 : ℝ)
  | 19 => (-34003250536255/59859219384662 : ℝ)
  | 20 => (155368698604119/239436877538648 : ℝ)
  | 21 => (-180451450179/296332769231 : ℝ)
  | 22 => (2670528861/5754034354 : ℝ)
  | 23 => (-18693702027/66171395071 : ℝ)
  | 24 => (662897235/4947394024 : ℝ)
  | 25 => (-2705703/56736170 : ℝ)
  | 26 => (36729/3066820 : ℝ)
  | 27 => (-77/40710 : ℝ)
  | 28 => (1/7080 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 30 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 30 t + (0 : ℝ) * t + (5748647597/8031236909840735751494857205640 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 29 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (18014398509481984/383826197316138496123525050619545 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (18014398509481984/383826197316138496123525050619545 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 30
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 30

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 30 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 30 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3422 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (18014398509481984/383826197316138496123525050619545 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3422)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (18014398509481984/383826197316138496123525050619545 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (18014398509481984/383826197316138496123525050619545 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(18014398509481984/383826197316138496123525050619545 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (5748647597/8031236909840735751494857205640 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 30 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 30 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (5748647597/8031236909840735751494857205640 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 30, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 57) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 28 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 58 * basis u / 2 = (324518553658426726783156020576256/17236738320301572050713091006322149010108364195286535086835312821925 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 57` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 57) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-58 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 58 * basis u / 2 = (324518553658426726783156020576256/17236738320301572050713091006322149010108364195286535086835312821925 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 58]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp58
