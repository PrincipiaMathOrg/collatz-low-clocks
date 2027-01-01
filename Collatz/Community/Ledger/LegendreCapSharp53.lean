import Mathlib
import Collatz.Community.Ledger.LegendreOdeSharpBound

/-!
# Degree-53 Legendre cap law (exact algebra + sharp sup bound)

`basis` is the monic degree-53 Legendre polynomial (odd), written as a monomial
sum.  Proved here, sorry-free:
* `basis_one`, `basis_neg_one`: endpoint values `B53(±1)`;
* `ode`: the Legendre equation `(1-u^2) B'' - 2u B' + 2862 B = 0`;
* `basis_abs_le`: the sharp bound `|B53(u)| ≤ B53(1)` on `[-1,1]`, through the
  generic monotone-energy lemma `LegendreOdeSharpBound.abs_le_abs_one_of_ode`;
* `integral_basis_half`: `∫_{-1}^t B53/2 = F t`, with `F` even, `F(±1) = 0`;
* `integral_F`: `∫_{-1}^t F = R t`, `R` odd, `R(±1) = 0`, `R(0)` exact, and the
  factorisation of `R` through `(t^2-1)^2 Q(t^2)`;
* `moment_le`: `∫_{-1}^1 (u-c)^p B53(u)/2 du = 0` for every `p ≤ 52` and every real `c`;
* `moment_top`: the `p = 53` moment, the same for every centre `c`.
Not claimed: the region-by-region sign/root brackets, any census identification,
any gamma/persistence statement.
-/

open intervalIntegral LegendreOdeSharpBound

set_option maxHeartbeats 2000000

namespace LegendreCapSharp53

noncomputable def coeff : ℕ → ℝ
  | 0 => (19336360099/2307283319874909308965395 : ℝ)
  | 1 => (-502745362574/125851817447722325943567 : ℝ)
  | 2 => (1256863406435/2207926621889865367431 : ℝ)
  | 3 => (-1436415321640/37422485116777379109 : ℝ)
  | 4 => (8259388099430/5521350263131088721 : ℝ)
  | 5 => (-23126286678404/613483362570120969 : ℝ)
  | 6 => (404710016872070/613483362570120969 : ℝ)
  | 7 => (-231262866784040/27469404294184521 : ℝ)
  | 8 => (743102005769305/9156468098061507 : ℝ)
  | 9 => (-78221263765190/128964339409317 : ℝ)
  | 10 => (18996592628689/5299904359287 : ℝ)
  | 11 => (-330375523977200/19432982650719 : ℝ)
  | 12 => (115631433392020/1766634786429 : ℝ)
  | 13 => (-124526159037560/603786572577 : ℝ)
  | 14 => (115631433392020/216170501293 : ℝ)
  | 15 => (-92505146713616/80738380001 : ℝ)
  | 16 => (491433591916085/242215140003 : ℝ)
  | 17 => (-8259388099430/2784082069 : ℝ)
  | 18 => (111613352695/31281821 : ℝ)
  | 19 => (-6250347750920/1783063797 : ℝ)
  | 20 => (53356627142/19172729 : ℝ)
  | 21 => (-1772645420/1009091 : ℝ)
  | 22 => (886322710/1029897 : ℝ)
  | 23 => (-3279640/10403 : ℝ)
  | 24 => (58565/721 : ℝ)
  | 25 => (-1378/105 : ℝ)
  | 26 => (1 : ℝ)
  | _ => 0

/-- The degree-53 monic Legendre polynomial. -/
noncomputable def basis (u : ℝ) : ℝ := mono coeff (fun j : ℕ => 2 * j + 1) 27 u

theorem mono_eq (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    mono c e m x = ∑ j ∈ Finset.range m, c j * x ^ e j := rfl

noncomputable def Fc : ℕ → ℝ
  | 0 => (19336360099/9229133279499637235861580 : ℝ)
  | 1 => (-251372681287/503407269790889303774268 : ℝ)
  | 2 => (1256863406435/26495119462678384409172 : ℝ)
  | 3 => (-179551915205/74844970233554758218 : ℝ)
  | 4 => (825938809943/11042700526262177442 : ℝ)
  | 5 => (-5781571669601/3680900175420725814 : ℝ)
  | 6 => (28907858348005/1226966725140241938 : ℝ)
  | 7 => (-28907858348005/109877617176738084 : ℝ)
  | 8 => (743102005769305/329632851530214252 : ℝ)
  | 9 => (-7822126376519/515857357637268 : ℝ)
  | 10 => (18996592628689/233195791808628 : ℝ)
  | 11 => (-20648470248575/58298947952157 : ℝ)
  | 12 => (2223681411385/1766634786429 : ℝ)
  | 13 => (-2223681411385/603786572577 : ℝ)
  | 14 => (5781571669601/648511503879 : ℝ)
  | 15 => (-5781571669601/322953520004 : ℝ)
  | 16 => (28907858348005/968860560012 : ℝ)
  | 17 => (-4129694049715/100226954484 : ℝ)
  | 18 => (111613352695/2377418396 : ℝ)
  | 19 => (-156258693773/3566127594 : ℝ)
  | 20 => (3811187653/115036374 : ℝ)
  | 21 => (-443161355/22200002 : ℝ)
  | 22 => (19267885/2059794 : ℝ)
  | 23 => (-409955/124836 : ℝ)
  | 24 => (11713/14420 : ℝ)
  | 25 => (-53/420 : ℝ)
  | 26 => (1/108 : ℝ)
  | _ => 0
noncomputable def Rc : ℕ → ℝ
  | 0 => (19336360099/27687399838498911707584740 : ℝ)
  | 1 => (-251372681287/2517036348954446518871340 : ℝ)
  | 2 => (179551915205/26495119462678384409172 : ℝ)
  | 3 => (-179551915205/673604732101992823962 : ℝ)
  | 4 => (825938809943/121469705788883951862 : ℝ)
  | 5 => (-444736282277/3680900175420725814 : ℝ)
  | 6 => (5781571669601/3680900175420725814 : ℝ)
  | 7 => (-1700462255765/109877617176738084 : ℝ)
  | 8 => (39110631882595/329632851530214252 : ℝ)
  | 9 => (-1117446625217/1547572072911804 : ℝ)
  | 10 => (825938809943/233195791808628 : ℝ)
  | 11 => (-825938809943/58298947952157 : ℝ)
  | 12 => (2223681411385/47699139233583 : ℝ)
  | 13 => (-2223681411385/17509810604733 : ℝ)
  | 14 => (5781571669601/20103856620249 : ℝ)
  | 15 => (-5781571669601/10657466160132 : ℝ)
  | 16 => (825938809943/968860560012 : ℝ)
  | 17 => (-111613352695/100226954484 : ℝ)
  | 18 => (8585642515/7132255188 : ℝ)
  | 19 => (-3811187653/3566127594 : ℝ)
  | 20 => (88632271/115036374 : ℝ)
  | 21 => (-88632271/199800018 : ℝ)
  | 22 => (409955/2059794 : ℝ)
  | 23 => (-58565/873852 : ℝ)
  | 24 => (689/43260 : ℝ)
  | 25 => (-1/420 : ℝ)
  | 26 => (1/5940 : ℝ)
  | _ => 0
noncomputable def Qc : ℕ → ℝ
  | 0 => (-364836983/249186598546490205368262660 : ℝ)
  | 1 => (1824184915/2623016826805160056508028 : ℝ)
  | 2 => (-364836983/3704826026560960531791 : ℝ)
  | 3 => (1198750087/182204558683325927793 : ℝ)
  | 4 => (-8391250609/33128101578786532326 : ℝ)
  | 5 => (763603805419/121469705788883951862 : ℝ)
  | 6 => (-293693771315/2719471025124267579 : ℝ)
  | 7 => (3666976516133/2719471025124267579 : ℝ)
  | 8 => (-215704500949/17023292802029844 : ℝ)
  | 9 => (192998764007/2098762126277652 : ℝ)
  | 10 => (-275712520010/524690531569413 : ℝ)
  | 11 => (419562530450/174896843856471 : ℝ)
  | 12 => (-58738754263/6641652298347 : ℝ)
  | 13 => (58738754263/2213884099449 : ℝ)
  | 14 => (-16782501218/257841923229 : ℝ)
  | 15 => (285302520706/2179936260027 : ℝ)
  | 16 => (-713256301765/3307489497972 : ℝ)
  | 17 => (1198750087/4129200372 : ℝ)
  | 18 => (-2948277241/9290700837 : ℝ)
  | 19 => (1587533899/5694300513 : ℝ)
  | 20 => (-38720339/199800018 : ℝ)
  | 21 => (643195/6179382 : ℝ)
  | 22 => (-128639/3089691 : ℝ)
  | 23 => (119/10197 : ℝ)
  | 24 => (-17/8316 : ℝ)
  | 25 => (1/5940 : ℝ)
  | _ => 0

/-- `F t = ∫_{-1}^t B/2`. -/
noncomputable def F (t : ℝ) : ℝ := mono Fc (fun j : ℕ => 2 * j + 2) 27 t + (-364836983/249186598546490205368262660 : ℝ)
/-- `R t = ∫_{-1}^t F`. -/
noncomputable def R (t : ℝ) : ℝ := mono Rc (fun j : ℕ => 2 * j + 3) 27 t + (-364836983/249186598546490205368262660 : ℝ) * t + (0 : ℝ)
noncomputable def Q (s : ℝ) : ℝ := mono Qc (fun j : ℕ => j) 26 s

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem basis_one : basis 1 = (562949953421312/392032816163265715595619229845 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_neg_one : basis (-1) = (-562949953421312/392032816163265715595619229845 : ℝ) := by
  simp only [basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]; norm_num

theorem basis_continuous : Continuous basis := continuous_mono _ _ _

/-- First and second derivatives of `basis`. -/
noncomputable def D1 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1) 27
noncomputable def D2 : ℝ → ℝ := mono (fun j => coeff j * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 - 1 : ℕ) : ℝ)) (fun j => 2 * j + 1 - 1 - 1) 27

theorem hasDerivAt_basis (x : ℝ) : HasDerivAt basis (D1 x) x :=
  hasDerivAt_mono coeff _ 27 x

theorem hasDerivAt_D1 (x : ℝ) : HasDerivAt D1 (D2 x) x :=
  hasDerivAt_mono _ _ 27 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The Legendre differential equation. -/
theorem ode (x : ℝ) : (1 - x ^ 2) * D2 x - 2 * x * D1 x + (2862 : ℝ) * basis x = 0 := by
  simp only [D1, D2, basis, mono_eq, Finset.sum_range_succ, Finset.sum_range_zero, coeff]
  norm_num
  ring

/-- Sharp sup bound on `[-1,1]`. -/
theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ (562949953421312/392032816163265715595619229845 : ℝ) := by
  have h := abs_le_abs_one_of_ode (B := basis) (B1 := D1) (B2 := D2) (N := 2862)
    (by norm_num) hasDerivAt_basis hasDerivAt_D1 ode
    (fun x => by rw [basis_odd]; exact abs_neg _) u
    (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
  rw [basis_one] at h
  simpa [abs_of_pos (show (0 : ℝ) < (562949953421312/392032816163265715595619229845 : ℝ) by norm_num)] using h

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ (562949953421312/392032816163265715595619229845 : ℝ) :=
  (abs_le.mp (basis_abs_le hu)).2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -(562949953421312/392032816163265715595619229845 : ℝ) ≤ basis u :=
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
    have h := (hasDerivAt_mono Fc (fun j : ℕ => 2 * j + 2) 27 x).add_const (-364836983/249186598546490205368262660 : ℝ)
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
    have h := (((hasDerivAt_mono Rc (fun j : ℕ => 2 * j + 3) 27 x).add
      ((hasDerivAt_id x).const_mul (-364836983/249186598546490205368262660 : ℝ))).add_const (0 : ℝ))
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
      = ∑ j ∈ Finset.range 27, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (p + (2 * j + 1) + 1)) / (p + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ p * basis u / 2
      = ∑ j ∈ Finset.range 27, (coeff j / 2) * u ^ (p + (2 * j + 1)) := by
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
theorem mono_moment_le (p : ℕ) (hp : p ≤ 52) :
    ∫ u in (-1 : ℝ)..1, u ^ p * basis u / 2 = 0 := by
  rcases Nat.even_or_odd p with he | ho
  · exact mono_sym p he
  · obtain ⟨k, rfl⟩ := ho
    have hk : k ≤ 25 := by omega
    interval_cases k <;>
      (rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ])


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_top :
    ∫ u in (-1 : ℝ)..1, u ^ 53 * basis u / 2 = (316912650057057350374175801344/16444800997532395498470184169253340803915721098293150443470675 : ℝ) := by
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

/-- Moment neutrality: every centred moment of order `p ≤ 52` vanishes. -/
theorem moment_le (p : ℕ) (hp : p ≤ 52) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

/-- The order-53 centred moment, independent of the centre. -/
theorem moment_top (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 53 * basis u / 2 = (316912650057057350374175801344/16444800997532395498470184169253340803915721098293150443470675 : ℝ) := by
  rw [moment_sum, Finset.sum_eq_single 53]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_top
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end LegendreCapSharp53
