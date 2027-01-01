import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-50 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-50 Legendre polynomial (even), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B50(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2550 B = 0`;
* `basis_abs_le`: the sharp bound `|B50(u)| ≤ B50(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B50/2 = F t`, with `F` odd, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` even, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B50(u)/2 du = 0` for every `p ≤ 49` and every real `c`;
* `moment_top`: the `p = 50` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp50

noncomputable def coeff : ℕ → ℝ
  | 0 => (-150226993/119899775326768814036979 : ℝ)
  | 1 => (3755674825/2350975986799388510529 : ℝ)
  | 2 => (-15022699300/44358037486780915293 : ℝ)
  | 3 => (345522083900/12097646587303885989 : ℝ)
  | 4 => (-271481637350/212239413812348877 : ℝ)
  | 5 => (380074292290/10791834600627909 : ℝ)
  | 6 => (-345522083900/530745963965307 : ℝ)
  | 7 => (6564919594100/766633059060999 : ℝ)
  | 8 => (-1641229898525/19657257924641 : ℝ)
  | 9 => (1641229898525/2640527183907 : ℝ)
  | 10 => (-3178803171880/880175727969 : ℝ)
  | 11 => (2270573694200/136365253629 : ℝ)
  | 12 => (-345522083900/5604051519 : ℝ)
  | 13 => (345522083900/1868017173 : ℝ)
  | 14 => (-691044167800/1528377687 : ℝ)
  | 15 => (1520297169160/1683150111 : ℝ)
  | 16 => (-950185730725/644168561 : ℝ)
  | 17 => (259141562925/131938139 : ℝ)
  | 18 => (-49360297700/23283201 : ℝ)
  | 19 => (9338434700/5084837 : ℝ)
  | 20 => (-933843470/742729 : ℝ)
  | 21 => (113883350/171399 : ℝ)
  | 22 => (-5296900/20273 : ℝ)
  | 23 => (230300/3201 : ℝ)
  | 24 => (-1225/99 : ℝ)
  | 25 => (1 : ℝ)
  | _ => 0

/-- The degree-50 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j) 26 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (-150226993/239799550653537628073958 : ℝ)
  | 1 => (3755674825/14105855920796331063174 : ℝ)
  | 2 => (-1502269930/44358037486780915293 : ℝ)
  | 3 => (24680148850/12097646587303885989 : ℝ)
  | 4 => (-135740818675/1910154724311139893 : ℝ)
  | 5 => (17276104195/10791834600627909 : ℝ)
  | 6 => (-172761041950/6899697531548991 : ℝ)
  | 7 => (656491959410/2299899177182997 : ℝ)
  | 8 => (-1641229898525/668346769437794 : ℝ)
  | 9 => (86380520975/5281054367814 : ℝ)
  | 10 => (-227057369420/2640527183907 : ℝ)
  | 11 => (49360297700/136365253629 : ℝ)
  | 12 => (-6910441678/5604051519 : ℝ)
  | 13 => (172761041950/50436463671 : ℝ)
  | 14 => (-345522083900/44322952923 : ℝ)
  | 15 => (760148584580/52177653441 : ℝ)
  | 16 => (-86380520975/3865011366 : ℝ)
  | 17 => (7404044655/263876278 : ℝ)
  | 18 => (-667031050/23283201 : ℝ)
  | 19 => (4669217350/198308643 : ℝ)
  | 20 => (-11388335/742729 : ℝ)
  | 21 => (1324225/171399 : ℝ)
  | 22 => (-529690/182457 : ℝ)
  | 23 => (2450/3201 : ℝ)
  | 24 => (-25/198 : ℝ)
  | 25 => (1/102 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (-150226993/479599101307075256147916 : ℝ)
  | 1 => (3755674825/56423423683185324252696 : ℝ)
  | 2 => (-751134965/133074112460342745879 : ℝ)
  | 3 => (12340074425/48390586349215543956 : ℝ)
  | 4 => (-27148163735/3820309448622279786 : ℝ)
  | 5 => (17276104195/129502015207534908 : ℝ)
  | 6 => (-12340074425/6899697531548991 : ℝ)
  | 7 => (328245979705/18399193417463976 : ℝ)
  | 8 => (-1641229898525/12030241849880292 : ℝ)
  | 9 => (17276104195/21124217471256 : ℝ)
  | 10 => (-113528684710/29045799022977 : ℝ)
  | 11 => (12340074425/818191521774 : ℝ)
  | 12 => (-3455220839/72852669747 : ℝ)
  | 13 => (12340074425/100872927342 : ℝ)
  | 14 => (-34552208390/132968858769 : ℝ)
  | 15 => (190037146145/417421227528 : ℝ)
  | 16 => (-86380520975/131410386444 : ℝ)
  | 17 => (2468014885/3166515336 : ℝ)
  | 18 => (-333515525/442380819 : ℝ)
  | 19 => (466921735/793234572 : ℝ)
  | 20 => (-1626905/4456374 : ℝ)
  | 21 => (1324225/7541556 : ℝ)
  | 22 => (-11515/182457 : ℝ)
  | 23 => (1225/76824 : ℝ)
  | 24 => (-1/396 : ℝ)
  | 25 => (1/5304 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (3065857/12469576633983956659845816 : ℝ)
  | 1 => (-3065857/9803126284578582279753 : ℝ)
  | 2 => (352573555/5347159791588317607138 : ℝ)
  | 3 => (-775661821/140714731357587305451 : ℝ)
  | 4 => (775661821/3179993928985023852 : ℝ)
  | 5 => (-775661821/117294858036332847 : ℝ)
  | 6 => (9378456563/78196572024221898 : ℝ)
  | 7 => (-6698897545/4344254001345661 : ℝ)
  | 8 => (1339779509/91538275708776 : ℝ)
  | 9 => (-61629857414/583556507643447 : ℝ)
  | 10 => (1621838353/2739701913819 : ℝ)
  | 11 => (-3243676706/1238495385699 : ℝ)
  | 12 => (1762867775/190537751646 : ℝ)
  | 13 => (-987205954/37530163203 : ℝ)
  | 14 => (775661821/12826764639 : ℝ)
  | 15 => (-1551323642/13776895353 : ℝ)
  | 16 => (2326985463/13721566456 : ℝ)
  | 17 => (-352573555/1715195807 : ℝ)
  | 18 => (70514711/354868098 : ℝ)
  | 19 => (-1905803/12626393 : ℝ)
  | 20 => (13340621/151516716 : ℝ)
  | 21 => (-46483/1221909 : ℝ)
  | 22 => (5405/471614 : ℝ)
  | 23 => (-47/21879 : ℝ)
  | 24 => (1/5304 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 1) 26 t + (0 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 2) 26 t + (0 : ℝ) * t + (3065857/12469576633983956659845816 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 25 s

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (140737488355328/12611418068195524166851562157 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (140737488355328/12611418068195524166851562157 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1) 26
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 0 : ℕ) : ℝ) * ((2 * j + 0 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 0 - 1 - 1) 26

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 26 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 26 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2550 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (140737488355328/12611418068195524166851562157 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2550)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_even]) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (140737488355328/12611418068195524166851562157 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (140737488355328/12611418068195524166851562157 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(140737488355328/12611418068195524166851562157 : ℝ) ≤ basis u :=
  (abs_le.mp (basis_abs_le hu)).1

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num; try ring

theorem F_one : F 1 = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem F_neg_one : F (-1) = 0 := by
  simp only [F, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Fc]; norm_num

theorem R_even (t : ℝ) : R (-t) = R t := by
  simp only [R, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, Rc]; norm_num; try ring

theorem R_zero : R 0 = (3065857/12469576633983956659845816 : ℝ) := by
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 1) 26 x).add_const (0 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 2) 26 x).add
      ((hasDerivAt_id x).const_mul (0 : ℝ))).add_const (3065857/12469576633983956659845816 : ℝ))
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
      = ∑ j ∈ Finset.range 26, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 0) + 1)) / (p + (2 * j + 0) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 26, (coeff j / 2) * u ^ (p + (2 * j + 0)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 49) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : k ≤ 24 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])
  · exact mono_sym p ho


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 50 * basis u / 2 = (19807040628566084398385987584/16063834434771661191161473607166722989851247353354683757549 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 49` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 49) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-50 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 50 * basis u / 2 = (19807040628566084398385987584/16063834434771661191161473607166722989851247353354683757549 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 50]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp50
