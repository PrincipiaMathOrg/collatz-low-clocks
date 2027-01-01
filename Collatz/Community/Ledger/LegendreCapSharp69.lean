import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-69 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-69 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B69(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4830 B = 0`;
* `basis_abs_le`: the sharp bound `|B69(u)| ≤ B69(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B69/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B69(u)/2 du = 0` for every `p ≤ 68` and every real `c`;
* `moment_top`: the `p = 69` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp69

noncomputable def coeff : ℕ → ℝ
  | 0 => (1257186200179/7563886150313133136945879368675 : ℝ)
  | 1 => (-42744330806086/319600823252667597335741381775 : ℝ)
  | 2 => (21372165403043/663347495335549185005689875 : ℝ)
  | 3 => (-97701327556768/26533899813421967400227595 : ℝ)
  | 4 => (58303267219501304/238805098320797706602048355 : ℝ)
  | 5 => (-10600594039909328/1007616448610960787350415 : ℝ)
  | 6 => (35471218518158136/111957383178995643038935 : ℝ)
  | 7 => (-47294958024210848/6744420673433472472225 : ℝ)
  | 8 => (159620483331711612/1348884134686694494445 : ℝ)
  | 9 => (-40117948144036851816/25628798559047195394455 : ℝ)
  | 10 => (955189241524686948/57592805750667854819 : ℝ)
  | 11 => (-90701447977822447584/633520863257346403009 : ℝ)
  | 12 => (16167533102046851281848/15838021581433660075225 : ℝ)
  | 13 => (-276368087214476090288/45468004540000938015 : ℝ)
  | 14 => (4764967020939242936/156247438281790165 : ℝ)
  | 15 => (-20289536992386453792/156247438281790165 : ℝ)
  | 16 => (730115914498754966/1547004339423665 : ℝ)
  | 17 => (-110437701352752852/75097298030275 : ℝ)
  | 18 => (2190347743496264898/555720005424035 : ℝ)
  | 19 => (-47294958024210848/5193644910505 : ℝ)
  | 20 => (35471218518158136/1953572856245 : ℝ)
  | 21 => (-70942437036316272/2270368454555 : ℝ)
  | 22 => (153708613578685256/3315139778775 : ℝ)
  | 23 => (-13081584134356192/221009318585 : ℝ)
  | 24 => (9110388950712348/140642293645 : ℝ)
  | 25 => (-6073592633808232/100458781175 : ℝ)
  | 26 => (4799813046601716/100458781175 : ℝ)
  | 27 => (-387863680533472/12251070875 : ℝ)
  | 28 => (96965920133368/5586488319 : ℝ)
  | 29 => (-113344149776/14662699 : ℝ)
  | 30 => (929050408/340993 : ℝ)
  | 31 => (-119877472/163989 : ℝ)
  | 32 => (288167/2055 : ℝ)
  | 33 => (-2346/137 : ℝ)
  | 34 => (1 : ℝ)
  | _ => 0

/-- The degree-69 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 35 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (1257186200179/30255544601252532547783517474700 : ℝ)
  | 1 => (-21372165403043/1278403293010670389342965527100 : ℝ)
  | 2 => (21372165403043/7960169944026590220068278500 : ℝ)
  | 3 => (-6106332972298/26533899813421967400227595 : ℝ)
  | 4 => (14575816804875326/1194025491603988533010241775 : ℝ)
  | 5 => (-1325074254988666/3022849345832882362051245 : ℝ)
  | 6 => (1266829232791362/111957383178995643038935 : ℝ)
  | 7 => (-1477967438256589/6744420673433472472225 : ℝ)
  | 8 => (4433902314769767/1348884134686694494445 : ℝ)
  | 9 => (-5014743518004606477/128143992795235976972275 : ℝ)
  | 10 => (238797310381171737/633520863257346403009 : ℝ)
  | 11 => (-1889613499537967658/633520863257346403009 : ℝ)
  | 12 => (310914098116285601574/15838021581433660075225 : ℝ)
  | 13 => (-4935144414544215898/45468004540000938015 : ℝ)
  | 14 => (1191241755234810734/2343711574226852475 : ℝ)
  | 15 => (-634048031012076681/312494876563580330 : ℝ)
  | 16 => (21473997485257499/3094008678847330 : ℝ)
  | 17 => (-3067713926465357/150194596060550 : ℝ)
  | 18 => (57640730092006971/1111440010848070 : ℝ)
  | 19 => (-2955934876513178/25968224552525 : ℝ)
  | 20 => (422276410930454/1953572856245 : ℝ)
  | 21 => (-8867804629539534/24974053000105 : ℝ)
  | 22 => (1670745799768318/3315139778775 : ℝ)
  | 23 => (-408799504198631/663027955755 : ℝ)
  | 24 => (2277597237678087/3516057341125 : ℝ)
  | 25 => (-58399929171233/100458781175 : ℝ)
  | 26 => (133328140183381/301376343525 : ℝ)
  | 27 => (-24241480033342/85757496125 : ℝ)
  | 28 => (835913104598/5586488319 : ℝ)
  | 29 => (-14168018722/219940485 : ℝ)
  | 30 => (7492342/340993 : ℝ)
  | 31 => (-3746171/655956 : ℝ)
  | 32 => (26197/24660 : ℝ)
  | 33 => (-69/548 : ℝ)
  | 34 => (1/140 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (1257186200179/90766633803757597643350552424100 : ℝ)
  | 1 => (-21372165403043/6392016465053351946714827635500 : ℝ)
  | 2 => (3053166486149/7960169944026590220068278500 : ℝ)
  | 3 => (-6106332972298/238805098320797706602048355 : ℝ)
  | 4 => (1325074254988666/1194025491603988533010241775 : ℝ)
  | 5 => (-101928788845282/3022849345832882362051245 : ℝ)
  | 6 => (422276410930454/559786915894978215194675 : ℝ)
  | 7 => (-86939261073917/6744420673433472472225 : ℝ)
  | 8 => (4433902314769767/25628798559047195394455 : ℝ)
  | 9 => (-238797310381171737/128143992795235976972275 : ℝ)
  | 10 => (10382491755703119/633520863257346403009 : ℝ)
  | 11 => (-1889613499537967658/15838021581433660075225 : ℝ)
  | 12 => (34546010901809511286/47514064744300980225675 : ℝ)
  | 13 => (-170177393604972962/45468004540000938015 : ℝ)
  | 14 => (38427153394671314/2343711574226852475 : ℝ)
  | 15 => (-19213576697335657/312494876563580330 : ℝ)
  | 16 => (3067713926465357/15470043394236650 : ℝ)
  | 17 => (-3067713926465357/5557200054240350 : ℝ)
  | 18 => (1477967438256589/1111440010848070 : ℝ)
  | 19 => (-2955934876513178/1064697206653525 : ℝ)
  | 20 => (422276410930454/84003632818535 : ℝ)
  | 21 => (-2955934876513178/374610795001575 : ℝ)
  | 22 => (35547782973794/3315139778775 : ℝ)
  | 23 => (-58399929171233/4641195690285 : ℝ)
  | 24 => (44658769366237/3516057341125 : ℝ)
  | 25 => (-1101885456061/100458781175 : ℝ)
  | 26 => (12120740016671/1506881717625 : ℝ)
  | 27 => (-24241480033342/4888177279125 : ℝ)
  | 28 => (14168018722/5586488319 : ℝ)
  | 29 => (-232262602/219940485 : ℝ)
  | 30 => (7492342/21482559 : ℝ)
  | 31 => (-288167/3279780 : ℝ)
  | 32 => (391/24660 : ℝ)
  | 33 => (-1/548 : ℝ)
  | 34 => (1/9940 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-7808609939/453833169018787988216752762120500 : ℝ)
  | 1 => (7808609939/565172066025887905624847773500 : ℝ)
  | 2 => (-31234439756/9419534433764798427080796225 : ℝ)
  | 3 => (10650943956796/28258603301294395281242388675 : ℝ)
  | 4 => (-5325471978398/214622303554134647705638395 : ℝ)
  | 5 => (42119642010966/39744871028543453278821925 : ℝ)
  | 6 => (-15119871491116/478853867813776545527975 : ℝ)
  | 7 => (330477191162964/478853867813776545527975 : ℝ)
  | 8 => (-5496613282431063/478853867813776545527975 : ℝ)
  | 9 => (610734809159007/4089089208297417692149 : ℝ)
  | 10 => (-31758210076268364/20445446041487088460745 : ℝ)
  | 11 => (2953513537092957852/224899906456357973068195 : ℝ)
  | 12 => (-492252256182159642/5380380537233444331775 : ℝ)
  | 13 => (88352969058336346/166403521770106525725 : ℝ)
  | 14 => (-28725595851478812/11093568118007101715 : ℝ)
  | 15 => (5868670120194596/549186540495401075 : ℝ)
  | 16 => (-400136599104177/10663816320299050 : ℝ)
  | 17 => (1200409797312531/10663816320299050 : ℝ)
  | 18 => (-533515465472236/1843743943229275 : ℝ)
  | 19 => (2159981641588/3383016409595 : ℝ)
  | 20 => (-22679807236674/18743739566675 : ℝ)
  | 21 => (14039880670322/7132573463425 : ℝ)
  | 22 => (-645834510834812/235374924293025 : ℝ)
  | 23 => (23300227495428/7132573463425 : ℝ)
  | 24 => (-33008655618523/9985602848795 : ℝ)
  | 25 => (704831881736697/249640071219875 : ℝ)
  | 26 => (-12275736692076/6088782224875 : ℝ)
  | 27 => (123997340324/104379123855 : ℝ)
  | 28 => (-61998670162/109310421045 : ℝ)
  | 29 => (36235342/169473521 : ℝ)
  | 30 => (-1188044/19405365 : ℝ)
  | 31 => (38324/3064005 : ℝ)
  | 32 => (-2211/1361780 : ℝ)
  | 33 => (1/9940 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 35 t + (-7808609939/453833169018787988216752762120500 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 35 t + (-7808609939/453833169018787988216752762120500 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 34 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (73786976294838206464/2952998146964389786121858192731762966125 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-73786976294838206464/2952998146964389786121858192731762966125 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 35
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 35

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 35 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 35 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4830 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (73786976294838206464/2952998146964389786121858192731762966125 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4830)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (73786976294838206464/2952998146964389786121858192731762966125 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (73786976294838206464/2952998146964389786121858192731762966125 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(73786976294838206464/2952998146964389786121858192731762966125 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 35 x).add_const (-7808609939/453833169018787988216752762120500 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 35 x).add
      ((hasDerivAt_id x).const_mul (-7808609939/453833169018787988216752762120500 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 35, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 35, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 68) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 33 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 69 * basis u / 2 = (5444517870735015415413993718908291383296/1212107529780541654675369713633968977617749919401899248704756137752296047754671875 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 68` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 68) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-69 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 69 * basis u / 2 = (5444517870735015415413993718908291383296/1212107529780541654675369713633968977617749919401899248704756137752296047754671875 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 69]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp69
