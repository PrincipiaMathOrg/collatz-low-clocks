import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-55 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-55 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B55(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3080 B = 0`;
* `basis_abs_le`: the sharp bound `|B55(u)| ≤ B55(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B55/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B55(u)/2 du = 0` for every `p ≤ 54` and every real `c`;
* `moment_top`: the `p = 55` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp55

noncomputable def coeff : ℕ → ℝ
  | 0 => (-1063499805445/489269915630928495826607307 : ℝ)
  | 1 => (9571498249005/8583682730367166593449251 : ℝ)
  | 2 => (-24885895447413/145486147972324857516089 : ℝ)
  | 3 => (29626066008825/2385018819218440287149 : ℝ)
  | 4 => (-1244294772370650/2385018819218440287149 : ℝ)
  | 5 => (33822194267165850/2385018819218440287149 : ℝ)
  | 6 => (-9539593254841650/35597295809230452047 : ℝ)
  | 7 => (131646386916814770/35597295809230452047 : ℝ)
  | 8 => (-19359762781884525/501370363510288057 : ℝ)
  | 9 => (2151084753542725/6868087171373809 : ℝ)
  | 10 => (-13828401987060375/6868087171373809 : ℝ)
  | 11 => (71546949411312375/6868087171373809 : ℝ)
  | 12 => (-3815837301936660/86937812295871 : ℝ)
  | 13 => (13208667583626900/86937812295871 : ℝ)
  | 14 => (-13208667583626900/30375862127473 : ℝ)
  | 15 => (973038511993848300/941651725951663 : ℝ)
  | 16 => (-66343534908671475/32470749170747 : ℝ)
  | 17 => (1226519132765355/364839878323 : ℝ)
  | 18 => (-1675874490715425/364839878323 : ℝ)
  | 19 => (1160220801264525/223611538327 : ℝ)
  | 20 => (-56596136647050/11769028333 : ℝ)
  | 21 => (438729741450/121330189 : ℝ)
  | 22 => (-263237844870/121330189 : ℝ)
  | 23 => (1217566350/1201289 : ℝ)
  | 24 => (-28989675/81641 : ℝ)
  | 25 => (1023165/11663 : ℝ)
  | 26 => (-1485/109 : ℝ)
  | 27 => (1 : ℝ)
  | _ => 0

/-- The degree-55 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 28 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-1063499805445/1957079662523713983306429228 : ℝ)
  | 1 => (9571498249005/68669461842937332747594008 : ℝ)
  | 2 => (-8295298482471/581944591889299430064356 : ℝ)
  | 3 => (29626066008825/38160301107495044594384 : ℝ)
  | 4 => (-124429477237065/4770037638436880574298 : ℝ)
  | 5 => (5637032377860975/9540075276873761148596 : ℝ)
  | 6 => (-681399518202975/71194591618460904094 : ℝ)
  | 7 => (65823193458407385/569556732947687232752 : ℝ)
  | 8 => (-2151084753542725/2005481454041152228 : ℝ)
  | 9 => (430216950708545/54944697370990472 : ℝ)
  | 10 => (-1257127453369125/27472348685495236 : ℝ)
  | 11 => (23848983137104125/109889394741980944 : ℝ)
  | 12 => (-73381486575705/86937812295871 : ℝ)
  | 13 => (471738127986675/173875624591742 : ℝ)
  | 14 => (-220144459727115/30375862127473 : ℝ)
  | 15 => (243259627998462075/15066427615226608 : ℝ)
  | 16 => (-3902560876980675/129882996682988 : ℝ)
  | 17 => (136279903640595/2918719026584 : ℝ)
  | 18 => (-1675874490715425/27727830752548 : ℝ)
  | 19 => (232044160252905/3577784613232 : ℝ)
  | 20 => (-1347527063025/23538056666 : ℝ)
  | 21 => (19942260975/485320756 : ℝ)
  | 22 => (-5722561845/242660378 : ℝ)
  | 23 => (202927725/19220624 : ℝ)
  | 24 => (-1159587/326564 : ℝ)
  | 25 => (78705/93304 : ℝ)
  | 26 => (-55/436 : ℝ)
  | 27 => (1/112 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-1063499805445/5871238987571141949919287684 : ℝ)
  | 1 => (1914299649801/68669461842937332747594008 : ℝ)
  | 2 => (-1185042640353/581944591889299430064356 : ℝ)
  | 3 => (9875355336275/114480903322485133783152 : ℝ)
  | 4 => (-11311770657915/4770037638436880574298 : ℝ)
  | 5 => (433617875220075/9540075276873761148596 : ℝ)
  | 6 => (-45426634546865/71194591618460904094 : ℝ)
  | 7 => (3871952556376905/569556732947687232752 : ℝ)
  | 8 => (-2151084753542725/38104147626781892332 : ℝ)
  | 9 => (61459564386935/164834092112971416 : ℝ)
  | 10 => (-54657715363875/27472348685495236 : ℝ)
  | 11 => (953959325484165/109889394741980944 : ℝ)
  | 12 => (-24460495525235/782440310662839 : ℝ)
  | 13 => (471738127986675/5042393113160518 : ℝ)
  | 14 => (-220144459727115/941651725951663 : ℝ)
  | 15 => (7371503878741275/15066427615226608 : ℝ)
  | 16 => (-111501739342305/129882996682988 : ℝ)
  | 17 => (3683240638935/2918719026584 : ℝ)
  | 18 => (-42971140787575/27727830752548 : ℝ)
  | 19 => (5659613664705/3577784613232 : ℝ)
  | 20 => (-31337838675/23538056666 : ℝ)
  | 21 => (443161355/485320756 : ℝ)
  | 22 => (-121756635/242660378 : ℝ)
  | 23 => (28989675/134544368 : ℝ)
  | 24 => (-22737/326564 : ℝ)
  | 25 => (1485/93304 : ℝ)
  | 26 => (-1/436 : ℝ)
  | 27 => (1/6384 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (2762337157/7828318650094855933225716912 : ℝ)
  | 1 => (-35910383041/199025050426140405082009752 : ℝ)
  | 2 => (179551915205/6525411489381652625639664 : ℝ)
  | 3 => (-179551915205/90630715130300730911662 : ℝ)
  | 4 => (268430113231475/3262705744690826312819832 : ℝ)
  | 5 => (-53686022646295/24348550333513629200148 : ℝ)
  | 6 => (664880742004115/16232366889009086133432 : ℝ)
  | 7 => (-94982963143445/171468664320518515494 : ℝ)
  | 8 => (5587233126085/989004552677828496 : ℝ)
  | 9 => (-139680828152125/3131847750146456904 : ℝ)
  | 10 => (5224062972889475/18791086500878741424 : ℝ)
  | 11 => (-20648470248575/14866365902593941 : ℝ)
  | 12 => (37167246447435/6607273734486196 : ℝ)
  | 13 => (-2223681411385/119408561466618 : ℝ)
  | 14 => (351023994225775/6925696565063844 : ℝ)
  | 15 => (-70204798845155/616944234244193 : ℝ)
  | 16 => (70204798845155/332733969030576 : ℝ)
  | 17 => (-53686022646295/166366984515288 : ℝ)
  | 18 => (1450973585035/3577784613232 : ℝ)
  | 19 => (-558066763475/1341669229962 : ℝ)
  | 20 => (19055938265/55326566184 : ℝ)
  | 21 => (-2089189245/9221094364 : ℝ)
  | 22 => (63308765/547787784 : ℝ)
  | 23 => (-58565/1329582 : ℝ)
  | 24 => (292825/24818864 : ℝ)
  | 25 => (-689/347928 : ℝ)
  | 26 => (1/6384 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 28 t + (2762337157/7828318650094855933225716912 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 28 t + (2762337157/7828318650094855933225716912 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 27 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (1125899906842624/3078975579065433024236839782951 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-1125899906842624/3078975579065433024236839782951 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 28
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 28

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 28 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 28 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3080 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (1125899906842624/3078975579065433024236839782951 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3080)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (1125899906842624/3078975579065433024236839782951 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (1125899906842624/3078975579065433024236839782951 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(1125899906842624/3078975579065433024236839782951 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 28 x).add_const (2762337157/7828318650094855933225716912 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 28 x).add
      ((hasDerivAt_id x).const_mul (2762337157/7828318650094855933225716912 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 28, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 28, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 54) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 26 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 55 * basis u / 2 = (1267650600228229401496703205376/1052290058429426365529621790806223734638705573578426723719792511 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 54` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 54) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-55 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 55 * basis u / 2 = (1267650600228229401496703205376/1052290058429426365529621790806223734638705573578426723719792511 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 55]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp55
