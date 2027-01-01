import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-68 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-68 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B68(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 4692 B = 0`;
* `basis_abs_le`: the sharp bound `|B68(u)| ≤ B68(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B68/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B68(u)/2 du = 0` for every `p ≤ 67` and every real `c`;
* `moment_top`: the `p = 68` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp68

noncomputable def coeff : ℕ → ℝ
  | 0 => (54660269573/11428645497188456637575160797925 : ℝ)
  | 1 => (-1858449165482/165632543437513864312683489825 : ℝ)
  | 2 => (929224582741/212077520406547841629556325 : ℝ)
  | 3 => (-29735186647712/43577572686276953759497875 : ℝ)
  | 4 => (32921099502824/581034302483692716793305 : ℝ)
  | 5 => (-5069849323434896/1743102907451078150379915 : ℝ)
  | 6 => (6682983199073272/66193781295610562672655 : ℝ)
  | 7 => (-2056302522791776/817207176489019292255 : ℝ)
  | 8 => (2313340338140748/49229347981266222425 : ℝ)
  | 9 => (-6682983199073272/9845869596253244485 : ℝ)
  | 10 => (290709769159687332/37414304465762329043 : ℝ)
  | 11 => (-332239736182499808/4624239877790849657 : ℝ)
  | 12 => (2519484666050623544/4624239877790849657 : ℝ)
  | 13 => (-36048011375801229168/10509636085888294675 : ℝ)
  | 14 => (6008001895966871528/331883244817525095 : ℝ)
  | 15 => (-828689916685085728/10264430252088405 : ℝ)
  | 16 => (349185872151578462/1140492250232045 : ℝ)
  | 17 => (-11203824774916956/11292002477545 : ℝ)
  | 18 => (4534881456514006/1644466380225 : ℝ)
  | 19 => (-26731932796293088/4056350404555 : ℝ)
  | 20 => (514075630697944/37909816865 : ℝ)
  | 21 => (-1028151261395888/42778967655 : ℝ)
  | 22 => (6682983199073272/182292357665 : ℝ)
  | 23 => (-26731932796293088/556556313225 : ℝ)
  | 24 => (71095565947588/1319896395 : ℝ)
  | 25 => (-264069244948184/5132930425 : ℝ)
  | 26 => (30469528263252/733275775 : ℝ)
  | 27 => (-185500021124704/6599481975 : ℝ)
  | 28 => (4215909571016/268271625 : ℝ)
  | 29 => (-290752384208/40777287 : ℝ)
  | 30 => (2464003256/963243 : ℝ)
  | 31 => (-5212064/7467 : ℝ)
  | 32 => (162877/1197 : ℝ)
  | 33 => (-2278/135 : ℝ)
  | 34 => (1 : ℝ)
  | _ => 0

/-- The degree-68 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 35 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (54660269573/22857290994376913275150321595850 : ℝ)
  | 1 => (-929224582741/496897630312541592938050469475 : ℝ)
  | 2 => (929224582741/2120775204065478416295563250 : ℝ)
  | 3 => (-2123941903408/43577572686276953759497875 : ℝ)
  | 4 => (16460549751412/5229308722353234451139745 : ℝ)
  | 5 => (-230447696519768/1743102907451078150379915 : ℝ)
  | 6 => (257037815348972/66193781295610562672655 : ℝ)
  | 7 => (-1028151261395888/12258107647335289383825 : ℝ)
  | 8 => (68039421710022/49229347981266222425 : ℝ)
  | 9 => (-3341491599536636/187071522328811645215 : ℝ)
  | 10 => (6921661170468746/37414304465762329043 : ℝ)
  | 11 => (-166119868091249904/106357517189189542111 : ℝ)
  | 12 => (1259742333025311772/115605996944771241425 : ℝ)
  | 13 => (-6008001895966871528/94586724772994652075 : ℝ)
  | 14 => (103586239585635716/331883244817525095 : ℝ)
  | 15 => (-13365966398146544/10264430252088405 : ℝ)
  | 16 => (15872085097799021/3421476750696135 : ℝ)
  | 17 => (-800273198208354/56460012387725 : ℝ)
  | 18 => (2267440728257003/60845256068325 : ℝ)
  | 19 => (-1028151261395888/12169051213665 : ℝ)
  | 20 => (257037815348972/1554302491465 : ℝ)
  | 21 => (-514075630697944/1839495609165 : ℝ)
  | 22 => (3341491599536636/8203156094925 : ℝ)
  | 23 => (-284382263790352/556556313225 : ℝ)
  | 24 => (5078254710542/9239274765 : ℝ)
  | 25 => (-7766742498476/15398791275 : ℝ)
  | 26 => (287448379842/733275775 : ℝ)
  | 27 => (-8431819142032/32997409875 : ℝ)
  | 28 => (2107954785508/15291482625 : ℝ)
  | 29 => (-2464003256/40777287 : ℝ)
  | 30 => (20196748/963243 : ℝ)
  | 31 => (-2606032/470421 : ℝ)
  | 32 => (12529/11970 : ℝ)
  | 33 => (-17/135 : ℝ)
  | 34 => (1/138 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (54660269573/45714581988753826550300643191700 : ℝ)
  | 1 => (-929224582741/1987590521250166371752201877900 : ℝ)
  | 2 => (929224582741/12724651224392870497773379500 : ℝ)
  | 3 => (-265492737926/43577572686276953759497875 : ℝ)
  | 4 => (8230274875706/26146543611766172255698725 : ℝ)
  | 5 => (-57611924129942/5229308722353234451139745 : ℝ)
  | 6 => (18359843953498/66193781295610562672655 : ℝ)
  | 7 => (-64259453837243/12258107647335289383825 : ℝ)
  | 8 => (3779967872779/49229347981266222425 : ℝ)
  | 9 => (-835372899884159/935357611644058226075 : ℝ)
  | 10 => (3460830585234373/411557349123385619473 : ℝ)
  | 11 => (-6921661170468746/106357517189189542111 : ℝ)
  | 12 => (48451628193281222/115605996944771241425 : ℝ)
  | 13 => (-214571496284531126/94586724772994652075 : ℝ)
  | 14 => (51793119792817858/4978248672262876425 : ℝ)
  | 15 => (-835372899884159/20528860504176810 : ℝ)
  | 16 => (933652064576413/6842953501392270 : ℝ)
  | 17 => (-133378866368059/338760074326350 : ℝ)
  | 18 => (119338985697737/121690512136650 : ℝ)
  | 19 => (-128518907674486/60845256068325 : ℝ)
  | 20 => (18359843953498/4662907474395 : ℝ)
  | 21 => (-128518907674486/20234451700815 : ℝ)
  | 22 => (1670745799768318/188672590183275 : ℝ)
  | 23 => (-17773891486897/1669668939675 : ℝ)
  | 24 => (2539127355271/230981869125 : ℝ)
  | 25 => (-149360432663/15398791275 : ℝ)
  | 26 => (47908063307/6599481975 : ℝ)
  | 27 => (-1053977392754/230981869125 : ℝ)
  | 28 => (36344048026/15291482625 : ℝ)
  | 29 => (-616000814/611659305 : ℝ)
  | 30 => (325754/963243 : ℝ)
  | 31 => (-162877/1881684 : ℝ)
  | 32 => (1139/71820 : ℝ)
  | 33 => (-1/540 : ℝ)
  | 34 => (1/9660 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-116546417/228572909943769132751503215958500 : ℝ)
  | 1 => (116546417/97555659387012007149595909500 : ℝ)
  | 2 => (-466185668/1002284171784369936468451125 : ℝ)
  | 3 => (14451755708/200456834356873987293690225 : ℝ)
  | 4 => (-79484656394/13363788957124932486246015 : ℝ)
  | 5 => (2305055035426/7612284848995214707355325 : ℝ)
  | 6 => (-2933706408724/281936475888711655827975 : ℝ)
  | 7 => (290146787676/1132275003569123115775 : ℝ)
  | 8 => (-5343536673033/1132275003569123115775 : ℝ)
  | 9 => (3038481637607/45291000142764924631 : ℝ)
  | 10 => (-36461779651284/48344325995086155505 : ℝ)
  | 11 => (158001045155564/23121199388954248285 : ℝ)
  | 12 => (-2449016199911242/48344325995086155505 : ℝ)
  | 13 => (3956103092164314/12722191051338461975 : ℝ)
  | 14 => (-376771723063268/236081895798033315 : ℝ)
  | 15 => (2715354831731828/393469826330055525 : ℝ)
  | 16 => (-65694068509641/2597160569835350 : ℝ)
  | 17 => (1990729348777/25215151163450 : ℝ)
  | 18 => (-7962917395108/37822726745175 : ℝ)
  | 19 => (419100915532/871925787895 : ℝ)
  | 20 => (-112834861874/119989787325 : ℝ)
  | 21 => (209550457766/132961656225 : ℝ)
  | 22 => (-419100915532/185518771075 : ℝ)
  | 23 => (419100915532/151788085425 : ℝ)
  | 24 => (-28980382457/10119205695 : ℝ)
  | 25 => (1477999505307/590286998875 : ℝ)
  | 26 => (-1078961931476/590286998875 : ℝ)
  | 27 => (20357772292/18510742125 : ℝ)
  | 28 => (-925353286/1727669265 : ℝ)
  | 29 => (31908734/155082123 : ℝ)
  | 30 => (-1081652/18032805 : ℝ)
  | 31 => (572/45885 : ℝ)
  | 32 => (-143/86940 : ℝ)
  | 33 => (1/9660 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 35 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 35 t + (0 : ℝ) * t + (-116546417/228572909943769132751503215958500 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 34 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (73786976294838206464/1487276438982064928776702301448844121625 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (73786976294838206464/1487276438982064928776702301448844121625 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 35
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 35

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 35 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 35 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (4692 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (73786976294838206464/1487276438982064928776702301448844121625 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 4692)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (73786976294838206464/1487276438982064928776702301448844121625 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (73786976294838206464/1487276438982064928776702301448844121625 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(73786976294838206464/1487276438982064928776702301448844121625 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (-116546417/228572909943769132751503215958500 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 35 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 35 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (-116546417/228572909943769132751503215958500 : ℝ))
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
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 35, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 67) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 33 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 68 * basis u / 2 = (5444517870735015415413993718908291383296/303042795215310550748801932815802462975272140223307374000070575636122537591765625 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 67` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 67) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-68 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 68 * basis u / 2 = (5444517870735015415413993718908291383296/303042795215310550748801932815802462975272140223307374000070575636122537591765625 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 68]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp68
