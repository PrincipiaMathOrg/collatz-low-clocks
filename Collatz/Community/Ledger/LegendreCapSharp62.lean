import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-62 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-62 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B62(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3906 B = 0`;
* `basis_abs_le`: the sharp bound `|B62(u)| ≤ B62(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B62/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B62(u)/2 du = 0` for every `p ≤ 61` and every real `c`;
* `moment_top`: the `p = 62` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp62

noncomputable def coeff : ℕ → ℝ
  | 0 => (-7324494053/23933041360945232268625269111 : ℝ)
  | 1 => (1589415209501/2659226817882803585402807679 : ℝ)
  | 2 => (-39735380237525/204555909067907968107908283 : ℝ)
  | 3 => (230465205377645/9159219809010804542145147 : ℝ)
  | 4 => (-230465205377645/132742316072620355683263 : ℝ)
  | 5 => (46093041075529/623203361843288054851 : ℝ)
  | 6 => (-599209533981877/281722067682582271371 : ℝ)
  | 7 => (4115450096029375/93907355894194090457 : ℝ)
  | 8 => (-5761630134441125/8537032354017644587 : ℝ)
  | 9 => (132517493092145875/16533746204616450909 : ℝ)
  | 10 => (-12554288819255925/167007537420368191 : ℝ)
  | 11 => (12554288819255925/22133529055711447 : ℝ)
  | 12 => (-4548655369295625/1301972297394791 : ℝ)
  | 13 => (300757093017826725/16925639866132283 : ℝ)
  | 14 => (-14321766334182225/190175728832947 : ℝ)
  | 15 => (3917908491419965/14628902217919 : ℝ)
  | 16 => (-11753725474259895/14628902217919 : ℝ)
  | 17 => (328412917663144125/160917924397109 : ℝ)
  | 18 => (-21894194510876275/4976843022591 : ℝ)
  | 19 => (44940715048640775/5580096722299 : ℝ)
  | 20 => (-691395616132935/55248482399 : ℝ)
  | 21 => (32923600768235/1999283123 : ℝ)
  | 22 => (-401974195426125/21992114353 : ℝ)
  | 23 => (80394839085225/4727276917 : ℝ)
  | 24 => (-570176163725/43369513 : ℝ)
  | 25 => (9774448521/1172149 : ℝ)
  | 26 => (-9774448521/2292433 : ℝ)
  | 27 => (1536862975/897039 : ℝ)
  | 28 => (-307372595/590359 : ℝ)
  | 29 => (557845/4961 : ℝ)
  | 30 => (-1891/123 : ℝ)
  | 31 => (1 : ℝ)
  | _ => 0

/-- The degree-62 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 32 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-7324494053/47866082721890464537250538222 : ℝ)
  | 1 => (1589415209501/15955360907296821512416846074 : ℝ)
  | 2 => (-7947076047505/409111818135815936215816566 : ℝ)
  | 3 => (32923600768235/18318439618021609084290294 : ℝ)
  | 4 => (-230465205377645/2389361689307166402298734 : ℝ)
  | 5 => (46093041075529/13710473960552337206722 : ℝ)
  | 6 => (-46093041075529/563444135365164542742 : ℝ)
  | 7 => (823090019205875/563444135365164542742 : ℝ)
  | 8 => (-5761630134441125/290259100036599915958 : ℝ)
  | 9 => (6974604899586625/33067492409232901818 : ℝ)
  | 10 => (-597823277107425/334015074840736382 : ℝ)
  | 11 => (545838644315475/44267058111422894 : ℝ)
  | 12 => (-181946214771825/2603944594789582 : ℝ)
  | 13 => (33417454779758525/101553839196793698 : ℝ)
  | 14 => (-493854011523525/380351457665894 : ℝ)
  | 15 => (126384144884515/29257804435838 : ℝ)
  | 16 => (-3917908491419965/321835848794218 : ℝ)
  | 17 => (9383226218946975/321835848794218 : ℝ)
  | 18 => (-21894194510876275/368286383671734 : ℝ)
  | 19 => (1152326026888225/11160193444598 : ℝ)
  | 20 => (-691395616132935/4530375556718 : ℝ)
  | 21 => (765665134145/3998566246 : ℝ)
  | 22 => (-26798279695075/131952686118 : ℝ)
  | 23 => (1710528491175/9454553834 : ℝ)
  | 24 => (-81453737675/607173182 : ℝ)
  | 25 => (3258149507/39853066 : ℝ)
  | 26 => (-184423557/4584866 : ℝ)
  | 27 => (307372595/19734858 : ℝ)
  | 28 => (-16177505/3542154 : ℝ)
  | 29 => (9455/9922 : ℝ)
  | 30 => (-31/246 : ℝ)
  | 31 => (1/126 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-7324494053/95732165443780929074501076444 : ℝ)
  | 1 => (1589415209501/63821443629187286049667384296 : ℝ)
  | 2 => (-7947076047505/2454670908814895617294899396 : ℝ)
  | 3 => (32923600768235/146547516944172872674322352 : ℝ)
  | 4 => (-46093041075529/4778723378614332804597468 : ℝ)
  | 5 => (46093041075529/164525687526628046480664 : ℝ)
  | 6 => (-6584720153647/1126888270730329085484 : ℝ)
  | 7 => (823090019205875/9015106165842632683872 : ℝ)
  | 8 => (-5761630134441125/5224663800658798487244 : ℝ)
  | 9 => (1394920979917325/132269969636931607272 : ℝ)
  | 10 => (-597823277107425/7348331646496200404 : ℝ)
  | 11 => (181946214771825/354136464891383152 : ℝ)
  | 12 => (-181946214771825/67702559464529132 : ℝ)
  | 13 => (4773922111394075/406215356787174792 : ℝ)
  | 14 => (-32923600768235/760702915331788 : ℝ)
  | 15 => (126384144884515/936249741946816 : ℝ)
  | 16 => (-230465205377645/643671697588436 : ℝ)
  | 17 => (3127742072982325/3862030185530616 : ℝ)
  | 18 => (-1152326026888225/736572767343468 : ℝ)
  | 19 => (230465205377645/89281547556784 : ℝ)
  | 20 => (-32923600768235/9060751113436 : ℝ)
  | 21 => (765665134145/175936914824 : ℝ)
  | 22 => (-26798279695075/6069823561428 : ℝ)
  | 23 => (570176163725/151272861344 : ℝ)
  | 24 => (-3258149507/1214346364 : ℝ)
  | 25 => (3258149507/2072359432 : ℝ)
  | 26 => (-61474519/82527588 : ℝ)
  | 27 => (307372595/1105152048 : ℝ)
  | 28 => (-557845/7084308 : ℝ)
  | 29 => (1891/119064 : ℝ)
  | 30 => (-1/492 : ℝ)
  | 31 => (1/8064 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (120073673/3063429294200989730384034446208 : ℝ)
  | 1 => (-3001841825/39274734541038329876718390336 : ℝ)
  | 2 => (87053412925/3517140406660148944183736448 : ℝ)
  | 3 => (-121874778095/38229787028914662436779744 : ℝ)
  | 4 => (17410682585/79770030315940871020928 : ℝ)
  | 5 => (-45267774721/4917330635914163282112 : ℝ)
  | 6 => (28292359200625/108181273990111592206464 : ℝ)
  | 7 => (-2176335323125/409777552992846940176 : ℝ)
  | 8 => (10011142486375/124489383187700336256 : ℝ)
  | 9 => (-10011142486375/10688482394903564224 : ℝ)
  | 10 => (2212989391725/257553792648278656 : ℝ)
  | 11 => (-2634511180625/41663113516633312 : ℝ)
  | 12 => (63113724370625/166652454066533248 : ℝ)
  | 13 => (-22720940773425/12171246645308608 : ℝ)
  | 14 => (42917332572025/5617498451680896 : ℝ)
  | 15 => (-9175429722295/351093653230056 : ℝ)
  | 16 => (140591261873875/1872499483893632 : ℝ)
  | 17 => (-57890519595125/318517953445824 : ℝ)
  | 18 => (21502192992475/57912355171968 : ℝ)
  | 19 => (-1131694368025/1767951436768 : ℝ)
  | 20 => (17410682585/18724993152 : ℝ)
  | 21 => (-435267064625/383862359616 : ℝ)
  | 22 => (30367469625/26308323712 : ℝ)
  | 23 => (-2024497975/2081736624 : ℝ)
  | 24 => (301520975/450105216 : ℝ)
  | 25 => (-1722977/4647104 : ℝ)
  | 26 => (43074425/267915648 : ℝ)
  | 27 => (-812725/15456672 : ℝ)
  | 28 => (162545/13335168 : ℝ)
  | 29 => (-295/165312 : ℝ)
  | 30 => (1/8064 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 32 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 32 t + (0 : ℝ) * t + (120073673/3063429294200989730384034446208 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 31 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (144115188075855872/47525108681621077813119434012975583 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (144115188075855872/47525108681621077813119434012975583 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 32
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 32

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 32 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 32 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3906 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (144115188075855872/47525108681621077813119434012975583 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3906)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (144115188075855872/47525108681621077813119434012975583 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (144115188075855872/47525108681621077813119434012975583 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(144115188075855872/47525108681621077813119434012975583 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (120073673/3063429294200989730384034446208 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 32 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 32 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (120073673/3063429294200989730384034446208 : ℝ))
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
      = ∑ j ∈ Finset.range 32, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 32, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 61) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 30 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 62 * basis u / 2 = (20769187434139310514121985316880384/282329494399986892612137944481211788893604960988441926216051219273736125 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 61` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 61) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-62 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 62 * basis u / 2 = (20769187434139310514121985316880384/282329494399986892612137944481211788893604960988441926216051219273736125 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 62]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp62
