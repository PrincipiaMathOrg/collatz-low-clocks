import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-49 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-49 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B49(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2450 B = 0`;
* `basis_abs_le`: the sharp bound `|B49(u)| ≤ B49(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B49/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B49(u)/2 du = 0` for every `p ≤ 48` and every real `c`;
* `moment_top`: the `p = 49` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp49

noncomputable def coeff : ℕ → ℝ
  | 0 => (150226993/1211108841684533475121 : ℝ)
  | 1 => (-3605447832/71241696569678439713 : ℝ)
  | 2 => (41462650068/6720914770724381105 : ℝ)
  | 3 => (-477807681736/1344182954144876221 : ℝ)
  | 4 => (836163443038/70746471270782959 : ℝ)
  | 5 => (-304059433832/1199092733403101 : ℝ)
  | 6 => (2888564621404/766633059060999 : ℝ)
  | 7 => (-51994163185272/1277721765101665 : ℝ)
  | 8 => (6499270398159/19657257924641 : ℝ)
  | 9 => (-608118867664/293391909323 : ℝ)
  | 10 => (2997157276344/293391909323 : ℝ)
  | 11 => (-165850600272/4132280413 : ℝ)
  | 12 => (179671483628/1415164525 : ℝ)
  | 13 => (-55283533424/169819743 : ℝ)
  | 14 => (3344653772152/4924772547 : ℝ)
  | 15 => (-6689307544304/5797517049 : ℝ)
  | 16 => (1026200589183/644168561 : ℝ)
  | 17 => (-1172800673352/659690695 : ℝ)
  | 18 => (12326733804/7761067 : ℝ)
  | 19 => (-73960402824/66102881 : ℝ)
  | 20 => (450978066/742729 : ℝ)
  | 21 => (-13983816/57133 : ℝ)
  | 22 => (635628/9215 : ℝ)
  | 23 => (-1176/97 : ℝ)
  | 24 => (1 : ℝ)
  | _ => 0

/-- The degree-49 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 25 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (150226993/4844435366738133900484 : ℝ)
  | 1 => (-450680979/71241696569678439713 : ℝ)
  | 2 => (3455220839/6720914770724381105 : ℝ)
  | 3 => (-59725960217/2688365908289752442 : ℝ)
  | 4 => (418081721519/707464712707829590 : ℝ)
  | 5 => (-38007429229/3597278200209303 : ℝ)
  | 6 => (103163022193/766633059060999 : ℝ)
  | 7 => (-6499270398159/5110887060406660 : ℝ)
  | 8 => (722141155351/78629031698564 : ℝ)
  | 9 => (-76014858458/1466959546615 : ℝ)
  | 10 => (68117210826/293391909323 : ℝ)
  | 11 => (-3455220839/4132280413 : ℝ)
  | 12 => (3455220839/1415164525 : ℝ)
  | 13 => (-987205954/169819743 : ℝ)
  | 14 => (836163443038/73871588205 : ℝ)
  | 15 => (-418081721519/23190068196 : ℝ)
  | 16 => (1026200589183/43803462148 : ℝ)
  | 17 => (-16288898241/659690695 : ℝ)
  | 18 => (3081683451/147460273 : ℝ)
  | 19 => (-9245050353/661028810 : ℝ)
  | 20 => (10737573/1485458 : ℝ)
  | 21 => (-158907/57133 : ℝ)
  | 22 => (6909/9215 : ℝ)
  | 23 => (-49/388 : ℝ)
  | 24 => (1/100 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (150226993/14533306100214401701452 : ℝ)
  | 1 => (-450680979/356208482848392198565 : ℝ)
  | 2 => (493602977/6720914770724381105 : ℝ)
  | 3 => (-59725960217/24195293174607771978 : ℝ)
  | 4 => (38007429229/707464712707829590 : ℝ)
  | 5 => (-38007429229/46764616602720939 : ℝ)
  | 6 => (103163022193/11499495885914985 : ℝ)
  | 7 => (-6499270398159/86885080026913220 : ℝ)
  | 8 => (38007429229/78629031698564 : ℝ)
  | 9 => (-10859265494/4400878639845 : ℝ)
  | 10 => (2961617862/293391909323 : ℝ)
  | 11 => (-3455220839/103307010325 : ℝ)
  | 12 => (3455220839/38209442175 : ℝ)
  | 13 => (-987205954/4924772547 : ℝ)
  | 14 => (836163443038/2290019234355 : ℝ)
  | 15 => (-38007429229/69570204588 : ℝ)
  | 16 => (146600084169/219017310740 : ℝ)
  | 17 => (-440240493/659690695 : ℝ)
  | 18 => (1027227817/1916983549 : ℝ)
  | 19 => (-225489033/661028810 : ℝ)
  | 20 => (249711/1485458 : ℝ)
  | 21 => (-52969/856995 : ℝ)
  | 22 => (147/9215 : ℝ)
  | 23 => (-1/388 : ℝ)
  | 24 => (1/5100 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-3065857/121110884168453347512100 : ℝ)
  | 1 => (70514711/6855333066138868727100 : ℝ)
  | 2 => (-8532280031/6855333066138868727100 : ℝ)
  | 3 => (8532280031/120269001160331030300 : ℝ)
  | 4 => (-8532280031/3669223764213489060 : ℝ)
  | 5 => (14737574599/300756046247007300 : ℝ)
  | 6 => (-309489066579/434425400134566100 : ℝ)
  | 7 => (14737574599/1965725792464100 : ℝ)
  | 8 => (-14737574599/249383122924550 : ℝ)
  | 9 => (17840221883/49876624584910 : ℝ)
  | 10 => (-17840221883/10537315053150 : ℝ)
  | 11 => (916691243/144346781550 : ℝ)
  | 12 => (-916691243/48115593850 : ℝ)
  | 13 => (59725960217/1299121033950 : ℝ)
  | 14 => (-8532280031/95378506290 : ℝ)
  | 15 => (76790520279/547543276850 : ℝ)
  | 16 => (-2326985463/13193813900 : ℝ)
  | 17 => (2326985463/13193813900 : ℝ)
  | 18 => (-62891499/454959100 : ℝ)
  | 19 => (20963833/252527860 : ℝ)
  | 20 => (-3579191/97126100 : ℝ)
  | 21 => (35673/3133100 : ℝ)
  | 22 => (-1081/494700 : ℝ)
  | 23 => (1/5100 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 25 t + (-3065857/121110884168453347512100 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 25 t + (-3065857/121110884168453347512100 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 24 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (70368744177664/3184701532372607112841303575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-70368744177664/3184701532372607112841303575 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 25
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 25

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 25 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 25 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2450 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (70368744177664/3184701532372607112841303575 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2450)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (70368744177664/3184701532372607112841303575 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (70368744177664/3184701532372607112841303575 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(70368744177664/3184701532372607112841303575 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 25 x).add_const (-3065857/121110884168453347512100 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 25 x).add
      ((hasDerivAt_id x).const_mul (-3065857/121110884168453347512100 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 25, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 25, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 48) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 23 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 49 * basis u / 2 = (4951760157141521099596496896/1004090061179346759123504450893009487814484408025470281875 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 48` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 48) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-49 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 49 * basis u / 2 = (4951760157141521099596496896/1004090061179346759123504450893009487814484408025470281875 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 49]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp49
