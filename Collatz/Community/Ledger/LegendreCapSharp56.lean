import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-56 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-56 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B56(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 3192 B = 0`;
* `basis_abs_le`: the sharp bound `|B56(u)| ≤ B56(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B56/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B56(u)/2 du = 0` for every `p ≤ 55` and every real `c`;
* `moment_top`: the `p = 56` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp56

noncomputable def coeff : ℕ → ℝ
  | 0 => (28743237985/1467809746892785487479821921 : ℝ)
  | 1 => (-804810663580/25751048191101499780347753 : ℝ)
  | 2 => (1207215995370/145486147972324857516089 : ℝ)
  | 3 => (-2092507725308/2385018819218440287149 : ℝ)
  | 4 => (117703559548575/2385018819218440287149 : ℝ)
  | 5 => (-4080390064350600/2385018819218440287149 : ℝ)
  | 6 => (1421954113334300/35597295809230452047 : ℝ)
  | 7 => (-23720069714741400/35597295809230452047 : ℝ)
  | 8 => (4151012200079745/501370363510288057 : ℝ)
  | 9 => (-1627847921599900/20604261514121427 : ℝ)
  | 10 => (4069619803999750/6868087171373809 : ℝ)
  | 11 => (-24417718823998500/6868087171373809 : ℝ)
  | 12 => (1503989927565125/86937812295871 : ℝ)
  | 13 => (-5997449064998160/86937812295871 : ℝ)
  | 14 => (237994010515800/1047443521637 : ℝ)
  | 15 => (-18880858167586800/30375862127473 : ℝ)
  | 16 => (46022091783492825/32470749170747 : ℝ)
  | 17 => (-984429770769900/364839878323 : ℝ)
  | 18 => (1564149524667730/364839878323 : ℝ)
  | 19 => (-46924485740031900/8273626918099 : ℝ)
  | 20 => (2707181869617225/435454048321 : ℝ)
  | 21 => (-25153838509800/4489216993 : ℝ)
  | 22 => (18426649140900/4489216993 : ℝ)
  | 23 => (-106821154440/44447693 : ℝ)
  | 24 => (473498025/431531 : ℝ)
  | 25 => (-162342180/431531 : ℝ)
  | 26 => (367290/4033 : ℝ)
  | 27 => (-1540/111 : ℝ)
  | 28 => (1 : ℝ)
  | _ => 0

/-- The degree-56 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 29 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (28743237985/2935619493785570974959643842 : ℝ)
  | 1 => (-402405331790/77253144573304499341043259 : ℝ)
  | 2 => (120721599537/145486147972324857516089 : ℝ)
  | 3 => (-149464837522/2385018819218440287149 : ℝ)
  | 4 => (13078173283175/4770037638436880574298 : ℝ)
  | 5 => (-185472275652300/2385018819218440287149 : ℝ)
  | 6 => (54690542820550/35597295809230452047 : ℝ)
  | 7 => (-790668990491380/35597295809230452047 : ℝ)
  | 8 => (244177188239985/1002740727020576114 : ℝ)
  | 9 => (-813923960799950/391480968768307113 : ℝ)
  | 10 => (290687128857125/20604261514121427 : ℝ)
  | 11 => (-530819974434750/6868087171373809 : ℝ)
  | 12 => (60159597102605/173875624591742 : ℝ)
  | 13 => (-111063871574040/86937812295871 : ℝ)
  | 14 => (118997005257900/30375862127473 : ℝ)
  | 15 => (-9440429083793400/941651725951663 : ℝ)
  | 16 => (1394608841924025/64941498341494 : ℝ)
  | 17 => (-14063282439570/364839878323 : ℝ)
  | 18 => (782074762333865/13499075497951 : ℝ)
  | 19 => (-601595971026050/8273626918099 : ℝ)
  | 20 => (66028826088225/870908096642 : ℝ)
  | 21 => (-292486494300/4489216993 : ℝ)
  | 22 => (204740546010/4489216993 : ℝ)
  | 23 => (-1136395260/44447693 : ℝ)
  | 24 => (9663225/863062 : ℝ)
  | 25 => (-1591590/431531 : ℝ)
  | 26 => (3465/4033 : ℝ)
  | 27 => (-14/111 : ℝ)
  | 28 => (1/114 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (28743237985/5871238987571141949919287684 : ℝ)
  | 1 => (-201202665895/154506289146608998682086518 : ℝ)
  | 2 => (40240533179/290972295944649715032178 : ℝ)
  | 3 => (-74732418761/9540075276873761148596 : ℝ)
  | 4 => (2615634656635/9540075276873761148596 : ℝ)
  | 5 => (-15456022971025/2385018819218440287149 : ℝ)
  | 6 => (3906467344325/35597295809230452047 : ℝ)
  | 7 => (-197667247622845/142389183236921808188 : ℝ)
  | 8 => (81392396079995/6016444362123456684 : ℝ)
  | 9 => (-81392396079995/782961937536614226 : ℝ)
  | 10 => (26426102623375/41208523028242854 : ℝ)
  | 11 => (-88469995739125/27472348685495236 : ℝ)
  | 12 => (4627661315585/347751249183484 : ℝ)
  | 13 => (-3966566841930/86937812295871 : ℝ)
  | 14 => (3966566841930/30375862127473 : ℝ)
  | 15 => (-1180053635474175/3766606903806652 : ℝ)
  | 16 => (82035814230825/129882996682988 : ℝ)
  | 17 => (-781293468865/729679756646 : ℝ)
  | 18 => (782074762333865/512964868922138 : ℝ)
  | 19 => (-60159597102605/33094507672396 : ℝ)
  | 20 => (3144229813725/1741816193284 : ℝ)
  | 21 => (-6647420325/4489216993 : ℝ)
  | 22 => (4450881435/4489216993 : ℝ)
  | 23 => (-94699605/177790772 : ℝ)
  | 24 => (386529/1726124 : ℝ)
  | 25 => (-61215/863062 : ℝ)
  | 26 => (385/24198 : ℝ)
  | 27 => (-1/444 : ℝ)
  | 28 => (1/6612 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-522604327/170265930639563116547659342836 : ℝ)
  | 1 => (1567812981/320651470131003985965460156 : ℝ)
  | 2 => (-6793856251/5256581477557442392876396 : ℝ)
  | 3 => (713354906355/5256581477557442392876396 : ℝ)
  | 4 => (-19872029534175/2628290738778721196438198 : ℝ)
  | 5 => (10156815095245/39228219981771958155794 : ℝ)
  | 6 => (-233606747190635/39228219981771958155794 : ℝ)
  | 7 => (53909249351685/552510140588337438814 : ℝ)
  | 8 => (-17969749783895/15137264125707875036 : ℝ)
  | 9 => (26426102623375/2390094335638085532 : ℝ)
  | 10 => (-1220885941199925/15137264125707875036 : ℝ)
  | 11 => (89848748919475/191610938300099684 : ℝ)
  | 12 => (-105474618296775/47902734575024921 : ℝ)
  | 13 => (4868059306005/577141380421987 : ℝ)
  | 14 => (-15325371889275/577141380421987 : ℝ)
  | 15 => (39845966912115/577141380421987 : ℝ)
  | 16 => (-119537900736345/804107091823892 : ℝ)
  | 17 => (213293117000145/804107091823892 : ℝ)
  | 18 => (-10156815095245/25938938445932 : ℝ)
  | 19 => (457056679286025/959740722499484 : ℝ)
  | 20 => (-2343880406595/4947117126286 : ℝ)
  | 21 => (1886537888235/4947117126286 : ℝ)
  | 22 => (-11965356585/48981357686 : ℝ)
  | 23 => (57803655/475547162 : ℝ)
  | 24 => (-43045275/951094324 : ℝ)
  | 25 => (105417/8888732 : ℝ)
  | 26 => (-159/81548 : ℝ)
  | 27 => (1/6612 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 29 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 29 t + (0 : ℝ) * t + (-522604327/170265930639563116547659342836 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 28 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (9007199254740992/48823755610894723670041316558223 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (9007199254740992/48823755610894723670041316558223 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 29
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 29

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 29 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 29 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (3192 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (9007199254740992/48823755610894723670041316558223 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 3192)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (9007199254740992/48823755610894723670041316558223 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (9007199254740992/48823755610894723670041316558223 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(9007199254740992/48823755610894723670041316558223 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-522604327/170265930639563116547659342836 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 29 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 29 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-522604327/170265930639563116547659342836 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 29, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 55) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 27 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 56 * basis u / 2 = (81129638414606681695789005144064/269364779650618263323225431062907434766801714477432783584027703377 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 55` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 55) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-56 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 56 * basis u / 2 = (81129638414606681695789005144064/269364779650618263323225431062907434766801714477432783584027703377 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 56]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp56
