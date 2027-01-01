import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-67 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-67 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B67(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4556 B = 0`;
* `basis_abs_le`: the sharp bound `|B67(u)| ≤ B67(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B67/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B67(u)/2 du = 0` for every `p ≤ 66` and every real `c`;
* `moment_top`: the `p = 67` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp67

noncomputable def coeff : ℕ → ℝ
  | 0 => (-54660269573/84656633312507086204260450355 : ℝ)
  | 1 => (163980808719/334611198863664372348855535 : ℝ)
  | 2 => (-2623692939504/23564168934060871292172925 : ℝ)
  | 3 => (3873070529744/322796834713162620440725 : ℝ)
  | 4 => (-9682676324360/12911873388526504817629 : ℝ)
  | 5 => (393116658769016/12911873388526504817629 : ℝ)
  | 6 => (-423356401751248/490324305893411575353 : ℝ)
  | 7 => (14696515089364752/817207176489019292255 : ℝ)
  | 8 => (-47763674040435444/167379783136305156245 : ℝ)
  | 9 => (132676872334542900/37414304465762329043 : ℝ)
  | 10 => (-1319187187783455120/37414304465762329043 : ℝ)
  | 11 => (1319187187783455120/4624239877790849657 : ℝ)
  | 12 => (-4001534469609813864/2101927217177658935 : ℝ)
  | 13 => (22264948202700759192/2101927217177658935 : ℝ)
  | 14 => (-1096795477965554640/22125549654501673 : ℝ)
  | 15 => (44815299099667824/228098450046409 : ℝ)
  | 16 => (-151251634461378906/228098450046409 : ℝ)
  | 17 => (21607376351625558/11292002477545 : ℝ)
  | 18 => (-19206556757000496/4056350404555 : ℝ)
  | 19 => (8164730605202640/811270080911 : ℝ)
  | 20 => (-5715311423641848/310860498293 : ℝ)
  | 21 => (3538049928921144/122633040611 : ℝ)
  | 22 => (-7076099857842288/182292357665 : ℝ)
  | 23 => (150555316124304/3373068565 : ℝ)
  | 24 => (-8961625959780/205317217 : ℝ)
  | 25 => (629106142376556/17451963445 : ℝ)
  | 26 => (-3652285296816/146655155 : ℝ)
  | 27 => (10415776587216/733275775 : ℝ)
  | 28 => (-2231952125832/339810725 : ℝ)
  | 29 => (32611807800/13592429 : ℝ)
  | 30 => (-71282640/107027 : ℝ)
  | 31 => (2299440/17423 : ℝ)
  | 32 => (-2211/133 : ℝ)
  | 33 => (1 : ℝ)
  | _ => 0

/-- The degree-67 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 34 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-54660269573/338626533250028344817041801420 : ℝ)
  | 1 => (163980808719/2676889590909314978790844280 : ℝ)
  | 2 => (-218641078292/23564168934060871292172925 : ℝ)
  | 3 => (242066908109/322796834713162620440725 : ℝ)
  | 4 => (-484133816218/12911873388526504817629 : ℝ)
  | 5 => (49139582346127/38735620165579514452887 : ℝ)
  | 6 => (-15119871491116/490324305893411575353 : ℝ)
  | 7 => (918532193085297/1634414352978038584510 : ℝ)
  | 8 => (-1326768723345429/167379783136305156245 : ℝ)
  | 9 => (6633843616727145/74828608931524658086 : ℝ)
  | 10 => (-329796796945863780/411557349123385619473 : ℝ)
  | 11 => (27483066412155315/4624239877790849657 : ℝ)
  | 12 => (-76952585954034882/2101927217177658935 : ℝ)
  | 13 => (397588360762513557/2101927217177658935 : ℝ)
  | 14 => (-18279924632759244/22125549654501673 : ℝ)
  | 15 => (2800956193729239/912393800185636 : ℝ)
  | 16 => (-75625817230689453/7755347301577906 : ℝ)
  | 17 => (1200409797312531/45168009910180 : ℝ)
  | 18 => (-252717852065796/4056350404555 : ℝ)
  | 19 => (102059132565033/811270080911 : ℝ)
  | 20 => (-68039421710022/310860498293 : ℝ)
  | 21 => (442256241115143/1348963446721 : ℝ)
  | 22 => (-1769024964460572/4192724226295 : ℝ)
  | 23 => (3136569085923/6746137130 : ℝ)
  | 24 => (-448081297989/1026586085 : ℝ)
  | 25 => (12098195045703/34903926890 : ℝ)
  | 26 => (-33817456452/146655155 : ℝ)
  | 27 => (92998005243/733275775 : ℝ)
  | 28 => (-19240966602/339810725 : ℝ)
  | 29 => (271765065/13592429 : ℝ)
  | 30 => (-574860/107027 : ℝ)
  | 31 => (143715/139384 : ℝ)
  | 32 => (-67/532 : ℝ)
  | 33 => (1/136 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-54660269573/1015879599750085034451125404260 : ℝ)
  | 1 => (163980808719/13384447954546574893954221400 : ℝ)
  | 2 => (-31234439756/23564168934060871292172925 : ℝ)
  | 3 => (242066908109/2905171512418463583966525 : ℝ)
  | 4 => (-484133816218/142030607273791552993919 : ℝ)
  | 5 => (3779967872779/38735620165579514452887 : ℝ)
  | 6 => (-15119871491116/7354864588401173630295 : ℝ)
  | 7 => (918532193085297/27785044000626655936670 : ℝ)
  | 8 => (-1326768723345429/3180215879589797968655 : ℝ)
  | 9 => (315897315082245/74828608931524658086 : ℝ)
  | 10 => (-329796796945863780/9465819029837869247879 : ℝ)
  | 11 => (5496613282431063/23121199388954248285 : ℝ)
  | 12 => (-2850095776075366/2101927217177658935 : ℝ)
  | 13 => (13709943474569433/2101927217177658935 : ℝ)
  | 14 => (-589674988153524/22125549654501673 : ℝ)
  | 15 => (933652064576413/10036331802041996 : ℝ)
  | 16 => (-10803688175812779/38776736507889530 : ℝ)
  | 17 => (1200409797312531/1671216366676660 : ℝ)
  | 18 => (-6479944924764/4056350404555 : ℝ)
  | 19 => (102059132565033/33262073317351 : ℝ)
  | 20 => (-68039421710022/13367001426599 : ℝ)
  | 21 => (49139582346127/6744817233605 : ℝ)
  | 22 => (-37638829031076/4192724226295 : ℝ)
  | 23 => (448081297989/47222959910 : ℝ)
  | 24 => (-149360432663/17451963445 : ℝ)
  | 25 => (228267831051/34903926890 : ℝ)
  | 26 => (-33817456452/8066033525 : ℝ)
  | 27 => (30999335081/13932239725 : ℝ)
  | 28 => (-326118078/339810725 : ℝ)
  | 29 => (4455165/13592429 : ℝ)
  | 30 => (-191620/2247567 : ℝ)
  | 31 => (2211/139384 : ℝ)
  | 32 => (-1/532 : ℝ)
  | 33 => (1/9384 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (815824919/11513302130500963723779421248280 : ℝ)
  | 1 => (-3263299676/60809694351237484456581450255 : ℝ)
  | 2 => (50581144978/4165047558303937291546674675 : ℝ)
  | 3 => (-72258778540/55533967444052497220622329 : ℝ)
  | 4 => (3667133010905/45436882454224770453236451 : ℝ)
  | 5 => (-20535944861068/6326654518942689556779759 : ℝ)
  | 6 => (63977366682558/702961613215854395197751 : ℝ)
  | 7 => (-79210073035548/42347085133485204529985 : ℝ)
  | 8 => (495062956472175/16938834053394081811994 : ℝ)
  | 9 => (-57427302950772300/160918923507243777213943 : ℝ)
  | 10 => (273463347384630/78612077922444444169 : ℝ)
  | 11 => (-49770329224002660/1808077792216222215887 : ℝ)
  | 12 => (1620024216241286583/9040388961081111079435 : ℝ)
  | 13 => (-92309072150500660/95161989064011695573 : ℝ)
  | 14 => (4319882686846090/981051433649605109 : ℝ)
  | 15 => (-1504991387675412/89186493968145919 : ℝ)
  | 16 => (125415948972951/2285501301455108 : ℝ)
  | 17 => (-71666256555972/471523326756515 : ℝ)
  | 18 => (1254159489729510/3489272617998211 : ℝ)
  | 19 => (-23695320993540/32610024467273 : ℝ)
  | 20 => (15401958645801/12266155992277 : ℝ)
  | 21 => (-26403357678516/14255262369403 : ℝ)
  | 22 => (1466853204362/630763821655 : ℝ)
  | 23 => (-312096426460/126152764331 : ℝ)
  | 24 => (3912351631695/1766138700634 : ℝ)
  | 25 => (-1043293768452/630763821655 : ℝ)
  | 26 => (58297257018/57342165605 : ℝ)
  | 27 => (-3533167092/6992947025 : ℝ)
  | 28 => (1051537825/5314639739 : ℝ)
  | 29 => (-2458300/41847557 : ℝ)
  | 30 => (12090/973199 : ℝ)
  | 31 => (-260/156009 : ℝ)
  | 32 => (1/9384 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 34 t + (815824919/11513302130500963723779421248280 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 34 t + (815824919/11513302130500963723779421248280 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 33 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (18446744073709551616/187286662686630398438547697219484074575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-18446744073709551616/187286662686630398438547697219484074575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 34
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 34

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 34 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 34 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4556 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (18446744073709551616/187286662686630398438547697219484074575 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4556)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (18446744073709551616/187286662686630398438547697219484074575 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (18446744073709551616/187286662686630398438547697219484074575 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(18446744073709551616/187286662686630398438547697219484074575 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 34 x).add_const (815824919/11513302130500963723779421248280 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 34 x).add
      ((hasDerivAt_id x).const_mul (815824919/11513302130500963723779421248280 : ℝ))).add_const (0 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 34, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 66) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 32 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 67 * basis u / 2 = (340282366920938463463374607431768211456/4735299692739916148494390839890073630703089944554519117924865983175961793134375 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 66` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 66) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-67 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 67 * basis u / 2 = (340282366920938463463374607431768211456/4735299692739916148494390839890073630703089944554519117924865983175961793134375 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 67]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp67
