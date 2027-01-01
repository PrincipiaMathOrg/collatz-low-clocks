import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-63 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-63 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B63(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4032 B = 0`;
* `basis_abs_le`: the sharp bound `|B63(u)| ≤ B63(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B63/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B63(u)/2 du = 0` for every `p ≤ 62` and every real `c`;
* `moment_top`: the `p = 63` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp63

noncomputable def coeff : ℕ → ℝ
  | 0 => (-1076700625791/110801117411783482725116986625 : ℝ)
  | 1 => (11125906466507/1704632575565899734232569025 : ℝ)
  | 2 => (-33377719399521/25442277247252234839292075 : ℝ)
  | 3 => (138279123226587/1106185967271836297360525 : ℝ)
  | 4 => (-322651287528703/46740252138246604113825 : ℝ)
  | 5 => (2903861587758327/11738419486774261307125 : ℝ)
  | 6 => (-2903861587758327/469536779470970452285 : ℝ)
  | 7 => (967953862586109/8537032354017644587 : ℝ)
  | 8 => (-2903861587758327/1837082911624050101 : ℝ)
  | 9 => (31636807824524931/1837082911624050101 : ℝ)
  | 10 => (-1506514658310711/10060695025323385 : ℝ)
  | 11 => (1375513383674997/1301972297394791 : ℝ)
  | 12 => (-39889888126574913/6509861486973955 : ℝ)
  | 13 => (28070662014997161/950878644164735 : ℝ)
  | 14 => (-8711584763274981/73144511089595 : ℝ)
  | 15 => (148096940975674677/365722555447975 : ℝ)
  | 16 => (-937947292845939621/804589621985545 : ℝ)
  | 17 => (23645730071746377/8294738370985 : ℝ)
  | 18 => (-165520110502224639/27900483611495 : ℝ)
  | 19 => (2903861587758327/276242411995 : ℝ)
  | 20 => (-8711584763274981/549802858825 : ℝ)
  | 21 => (202594994494767/9996415615 : ℝ)
  | 22 => (-22510554943863/1027668895 : ℝ)
  | 23 => (4310531797761/216847565 : ℝ)
  | 24 => (-87970036689/5860745 : ℝ)
  | 25 => (205263418941/22042625 : ℝ)
  | 26 => (-11618684091/2491775 : ℝ)
  | 27 => (3872894697/2108425 : ℝ)
  | 28 => (-67945521/124025 : ℝ)
  | 29 => (119133/1025 : ℝ)
  | 30 => (-1953/125 : ℝ)
  | 31 => (1 : ℝ)
  | _ => 0

/-- The degree-63 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 32 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-1076700625791/443204469647133930900467946500 : ℝ)
  | 1 => (11125906466507/13637060604527197873860552200 : ℝ)
  | 2 => (-11125906466507/101769108989008939357168300 : ℝ)
  | 3 => (138279123226587/17698975476349380757768400 : ℝ)
  | 4 => (-322651287528703/934805042764932082276500 : ℝ)
  | 5 => (967953862586109/93907355894194090457000 : ℝ)
  | 6 => (-414837369679761/1878147117883881809140 : ℝ)
  | 7 => (967953862586109/273185035328564626784 : ℝ)
  | 8 => (-322651287528703/7348331646496200404 : ℝ)
  | 9 => (31636807824524931/73483316464962004040 : ℝ)
  | 10 => (-1506514658310711/442670581114228940 : ℝ)
  | 11 => (458504461224999/20831556758316656 : ℝ)
  | 12 => (-39889888126574913/338512797322645660 : ℝ)
  | 13 => (4010094573571023/7607029153317880 : ℝ)
  | 14 => (-2903861587758327/1462890221791900 : ℝ)
  | 15 => (148096940975674677/23406243548670400 : ℝ)
  | 16 => (-55173370167408213/3218358487942180 : ℝ)
  | 17 => (2627303341305153/66357906967880 : ℝ)
  | 18 => (-8711584763274981/111601934445980 : ℝ)
  | 19 => (2903861587758327/22099392959600 : ℝ)
  | 20 => (-414837369679761/2199211435300 : ℝ)
  | 21 => (202594994494767/879684574120 : ℝ)
  | 22 => (-22510554943863/94545538340 : ℝ)
  | 23 => (1436843932587/6939122080 : ℝ)
  | 24 => (-87970036689/586074500 : ℝ)
  | 25 => (205263418941/2292433000 : ℝ)
  | 26 => (-430321633/9967100 : ℝ)
  | 27 => (553270671/33734800 : ℝ)
  | 28 => (-2342949/496100 : ℝ)
  | 29 => (39711/41000 : ℝ)
  | 30 => (-63/500 : ℝ)
  | 31 => (1/128 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-358900208597/443204469647133930900467946500 : ℝ)
  | 1 => (11125906466507/68185303022635989369302761000 : ℝ)
  | 2 => (-1589415209501/101769108989008939357168300 : ℝ)
  | 3 => (46093041075529/53096926429048142273305200 : ℝ)
  | 4 => (-322651287528703/10282855470414252905041500 : ℝ)
  | 5 => (967953862586109/1220795626624523175941000 : ℝ)
  | 6 => (-138279123226587/9390735589419409045700 : ℝ)
  | 7 => (967953862586109/4644145600585598655328 : ℝ)
  | 8 => (-16981646712037/7348331646496200404 : ℝ)
  | 9 => (1506514658310711/73483316464962004040 : ℝ)
  | 10 => (-65500637317857/442670581114228940 : ℝ)
  | 11 => (458504461224999/520788918957916400 : ℝ)
  | 12 => (-1477403263947219/338512797322645660 : ℝ)
  | 13 => (138279123226587/7607029153317880 : ℝ)
  | 14 => (-93672954443817/1462890221791900 : ℝ)
  | 15 => (49365646991891559/257468679035374400 : ℝ)
  | 16 => (-7881910023915459/16091792439710900 : ℝ)
  | 17 => (2627303341305153/2455242557811560 : ℝ)
  | 18 => (-2903861587758327/1450825147797740 : ℝ)
  | 19 => (2903861587758327/906075111343600 : ℝ)
  | 20 => (-9647380690227/2199211435300 : ℝ)
  | 21 => (22510554943863/4398422870600 : ℝ)
  | 22 => (-478947977529/94545538340 : ℝ)
  | 23 => (29323345563/6939122080 : ℝ)
  | 24 => (-29323345563/9963266500 : ℝ)
  | 25 => (3872894697/2292433000 : ℝ)
  | 26 => (-430321633/548190500 : ℝ)
  | 27 => (9706503/33734800 : ℝ)
  | 28 => (-39711/496100 : ℝ)
  | 29 => (651/41000 : ℝ)
  | 30 => (-1/500 : ℝ)
  | 31 => (1/8320 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (51271458371/42547629086124857366444922864000 : ℝ)
  | 1 => (-51271458371/63503924009141578158873019200 : ℝ)
  | 2 => (1486872292759/9203467247701677994039568000 : ℝ)
  | 3 => (-1486872292759/97219724447552936556756000 : ℝ)
  | 4 => (1486872292759/1775702729635670074096000 : ℝ)
  | 5 => (-4460616878277/150251769430710544731200 : ℝ)
  | 6 => (10408106049313/14205621837085360592768 : ℝ)
  | 7 => (-1486872292759/112386248711118359120 : ℝ)
  | 8 => (2770043081410017/15284529824712096840320 : ℝ)
  | 9 => (-16199082347427/8370498261069056320 : ℝ)
  | 10 => (16199082347427/984764501302241920 : ℝ)
  | 11 => (-61274789748963/541620475716233056 : ℝ)
  | 12 => (388073668410099/608562332265430400 : ℝ)
  | 13 => (-905505226290231/304281166132715200 : ℝ)
  | 14 => (7052235284555937/608562332265430400 : ℝ)
  | 15 => (-1440779251683471/38035145766589400 : ℝ)
  | 16 => (1440779251683471/13802444649319040 : ℝ)
  | 17 => (-762765486185367/3136919238481600 : ℝ)
  | 18 => (84751720687263/176795143676800 : ℝ)
  | 19 => (-4460616878277/5578487543200 : ℝ)
  | 20 => (93672954443817/83170177916800 : ℝ)
  | 21 => (-103735276239/77729138240 : ℝ)
  | 22 => (103735276239/78442249600 : ℝ)
  | 23 => (-6621400611/6095174800 : ℝ)
  | 24 => (315304791/431516800 : ℝ)
  | 25 => (-315304791/797368000 : ℝ)
  | 26 => (53542323/318947200 : ℝ)
  | 27 => (-13881343/257972000 : ℝ)
  | 28 => (104371/8528000 : ℝ)
  | 29 => (-183/104000 : ℝ)
  | 30 => (1/8320 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 32 t + (51271458371/42547629086124857366444922864000 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 32 t + (51271458371/42547629086124857366444922864000 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 31 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (144115188075855872/94295850558771979787935384946380125 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-144115188075855872/94295850558771979787935384946380125 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 32
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 32

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 32 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 32 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4032 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (144115188075855872/94295850558771979787935384946380125 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4032)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (144115188075855872/94295850558771979787935384946380125 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (144115188075855872/94295850558771979787935384946380125 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(144115188075855872/94295850558771979787935384946380125 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 32 x).add_const (51271458371/42547629086124857366444922864000 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 32 x).add
      ((hasDerivAt_id x).const_mul (51271458371/42547629086124857366444922864000 : ℝ))).add_const (0 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 32, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 62) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 30 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 63 * basis u / 2 = (20769187434139310514121985316880384/1129246843940486752385409389931780586718563556485642625013810306366984375 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 62` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 62) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-63 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 63 * basis u / 2 = (20769187434139310514121985316880384/1129246843940486752385409389931780586718563556485642625013810306366984375 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 63]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp63
