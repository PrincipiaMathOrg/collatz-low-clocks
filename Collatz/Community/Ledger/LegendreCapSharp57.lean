import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-57 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-57 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B57(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3306 B = 0`;
* `basis_abs_le`: the sharp bound `|B57(u)| ≤ B57(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B57/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B57(u)/2 du = 0` for every `p ≤ 56` and every real `c`;
* `moment_top`: the `p = 57` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp57

noncomputable def coeff : ℕ → ℝ
  | 0 => (546121521715/969956148531489825059765363 : ℝ)
  | 1 => (-15291402608020/49319804162618126697954171 : ℝ)
  | 2 => (13762262347218/269507126571683752447837 : ℝ)
  | 3 => (-1073456463083004/269507126571683752447837 : ℝ)
  | 4 => (48454632014163375/269507126571683752447837 : ℝ)
  | 5 => (-21143839424362200/4022494426443041081311 : ℝ)
  | 6 => (430195809826446300/4022494426443041081311 : ℝ)
  | 7 => (-90136264916017320/56654851076662550441 : ℝ)
  | 8 => (13918099729679145/776093850365240417 : ℝ)
  | 9 => (-122088594119992500/776093850365240417 : ℝ)
  | 10 => (850550539035947750/776093850365240417 : ℝ)
  | 11 => (-60513477085561500/9823972789433423 : ℝ)
  | 12 => (277756859822727285/9823972789433423 : ℝ)
  | 13 => (-12661281359440560/118361117944981 : ℝ)
  | 14 => (1153080980949051000/3432472420404449 : ℝ)
  | 15 => (-3228626746657342800/3669194656294411 : ℝ)
  | 16 => (79492703989669425/41226906250499 : ℝ)
  | 17 => (-145892492028099180/41226906250499 : ℝ)
  | 18 => (267469568718181830/49206307460273 : ℝ)
  | 19 => (-342909703484848500/49206307460273 : ℝ)
  | 20 => (3763643087028825/507281520209 : ℝ)
  | 21 => (-3301002574669800/507281520209 : ℝ)
  | 22 => (23340422245140/5022589309 : ℝ)
  | 23 => (-129549059640/48763003 : ℝ)
  | 24 => (57834401625/48763003 : ℝ)
  | 25 => (-181441260/455729 : ℝ)
  | 26 => (395010/4181 : ℝ)
  | 27 => (-1596/113 : ℝ)
  | 28 => (1 : ℝ)
  | _ => 0

/-- The degree-57 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 29 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (546121521715/3879824594125959300239061452 : ℝ)
  | 1 => (-3822850652005/98639608325236253395908342 : ℝ)
  | 2 => (2293710391203/539014253143367504895674 : ℝ)
  | 3 => (-268364115770751/1078028506286735009791348 : ℝ)
  | 4 => (9690926402832675/1078028506286735009791348 : ℝ)
  | 5 => (-880993309348425/4022494426443041081311 : ℝ)
  | 6 => (15364136065230225/4022494426443041081311 : ℝ)
  | 7 => (-11267033114502165/226619404306650201764 : ℝ)
  | 8 => (1546455525519905/3104375401460961668 : ℝ)
  | 9 => (-6104429705999625/1552187700730480834 : ℝ)
  | 10 => (38661388137997625/1552187700730480834 : ℝ)
  | 11 => (-5042789757130125/39295891157733692 : ℝ)
  | 12 => (21365912294055945/39295891157733692 : ℝ)
  | 13 => (-226094309990010/118361117944981 : ℝ)
  | 14 => (19218016349150850/3432472420404449 : ℝ)
  | 15 => (-201789171666083925/14676778625177644 : ℝ)
  | 16 => (4676041411157025/164907625001996 : ℝ)
  | 17 => (-4052569223002755/82453812500998 : ℝ)
  | 18 => (7038672861004785/98412614920546 : ℝ)
  | 19 => (-17145485174242425/196825229841092 : ℝ)
  | 20 => (179221099382325/2029126080836 : ℝ)
  | 21 => (-37511392893975/507281520209 : ℝ)
  | 22 => (253700241795/5022589309 : ℝ)
  | 23 => (-5397877485/195052012 : ℝ)
  | 24 => (2313376065/195052012 : ℝ)
  | 25 => (-3489255/911458 : ℝ)
  | 26 => (7315/8362 : ℝ)
  | 27 => (-57/452 : ℝ)
  | 28 => (1/116 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (546121521715/11639473782377877900717184356 : ℝ)
  | 1 => (-764570130401/98639608325236253395908342 : ℝ)
  | 2 => (327672913029/539014253143367504895674 : ℝ)
  | 3 => (-29818235085639/1078028506286735009791348 : ℝ)
  | 4 => (880993309348425/1078028506286735009791348 : ℝ)
  | 5 => (-67768716103725/4022494426443041081311 : ℝ)
  | 6 => (1024275737682015/4022494426443041081311 : ℝ)
  | 7 => (-662766653794245/226619404306650201764 : ℝ)
  | 8 => (81392396079995/3104375401460961668 : ℝ)
  | 9 => (-290687128857125/1552187700730480834 : ℝ)
  | 10 => (1680929919043375/1552187700730480834 : ℝ)
  | 11 => (-201711590285205/39295891157733692 : ℝ)
  | 12 => (791330084965035/39295891157733692 : ℝ)
  | 13 => (-226094309990010/3432472420404449 : ℝ)
  | 14 => (19218016349150850/106406645032537919 : ℝ)
  | 15 => (-6114823383820725/14676778625177644 : ℝ)
  | 16 => (133601183175915/164907625001996 : ℝ)
  | 17 => (-4052569223002755/3050791062536926 : ℝ)
  | 18 => (180478791307815/98412614920546 : ℝ)
  | 19 => (-418182565225425/196825229841092 : ℝ)
  | 20 => (4167932543775/2029126080836 : ℝ)
  | 21 => (-833586508755/507281520209 : ℝ)
  | 22 => (5397877485/5022589309 : ℝ)
  | 23 => (-110160765/195052012 : ℝ)
  | 24 => (45360315/195052012 : ℝ)
  | 25 => (-65835/911458 : ℝ)
  | 26 => (133/8362 : ℝ)
  | 27 => (-1/452 : ℝ)
  | 28 => (1/6844 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-28743237985/337544739688958459120798346324 : ℝ)
  | 1 => (86229713955/1844506774256603601752996428 : ℝ)
  | 2 => (-14124427145829/1844506774256603601752996428 : ℝ)
  | 3 => (1092961624379625/1844506774256603601752996428 : ℝ)
  | 4 => (-364320541459875/13764975927288086580246242 : ℝ)
  | 5 => (10512303623578575/13764975927288086580246242 : ℝ)
  | 6 => (-2965008714342675/193872900384339247609102 : ℝ)
  | 7 => (593001742868535/2655793155949852706974 : ℝ)
  | 8 => (-13080920798570625/5311586311899705413948 : ℝ)
  | 9 => (111914544609993125/5311586311899705413948 : ℝ)
  | 10 => (-9592675252285125/67235269770882347012 : ℝ)
  | 11 => (52209936056903625/67235269770882347012 : ℝ)
  | 12 => (-696132480758715/202515872803862491 : ℝ)
  | 13 => (2528686361730375/202515872803862491 : ℝ)
  | 14 => (-7586059085191125/202515872803862491 : ℝ)
  | 15 => (6574584540498975/70539236594603789 : ℝ)
  | 16 => (-54389744835036975/282156946378415156 : ℝ)
  | 17 => (3016574083287765/9101836979948876 : ℝ)
  | 18 => (-159208076617965375/336767968258108412 : ℝ)
  | 19 => (1933701335440875/3471834724310396 : ℝ)
  | 20 => (-933836254676325/1735917362155198 : ℝ)
  | 21 => (7239040733925/17187300615398 : ℝ)
  | 22 => (-43872974145/166866996266 : ℝ)
  | 23 => (21307411125/166866996266 : ℝ)
  | 24 => (-144948375/3119009276 : ℝ)
  | 25 => (341055/28614764 : ℝ)
  | 26 => (-1485/773372 : ℝ)
  | 27 => (1/6844 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 29 t + (-28743237985/337544739688958459120798346324 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 29 t + (-28743237985/337544739688958459120798346324 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 28 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (9007199254740992/96790954105808838152888925808407 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-9007199254740992/96790954105808838152888925808407 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 29
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 29

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 29 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 29 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3306 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (9007199254740992/96790954105808838152888925808407 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3306)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (9007199254740992/96790954105808838152888925808407 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (9007199254740992/96790954105808838152888925808407 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(9007199254740992/96790954105808838152888925808407 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 29 x).add_const (-28743237985/337544739688958459120798346324 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 29 x).add
      ((hasDerivAt_id x).const_mul (-28743237985/337544739688958459120798346324 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 29, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 29, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 56) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 27 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 57 * basis u / 2 = (81129638414606681695789005144064/1077376211621971170170918583152502959308891437252766704424265929635 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 56` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 56) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-57 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 57 * basis u / 2 = (81129638414606681695789005144064/1077376211621971170170918583152502959308891437252766704424265929635 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 57]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp57
