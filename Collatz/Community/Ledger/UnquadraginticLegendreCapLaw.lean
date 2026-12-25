import Mathlib

/-!
# Unquadragintic Legendre cap law (abstract core)

Basis `B41` (a positive scalar multiple of the degree-41 Legendre
polynomial, odd): exact even antiderivative `F` with `F(1) = F(-1) = 0`,
exact odd second integral `R` with `R(t) = t * (t^2-1)^2 * Q(t^2)`,
`R(0) = R(1) = R(-1) = 0`, endpoint values
`B41(1) = 274877906944/53098072606098965203605`, `B41(-1) = -B41(1)`,
moment neutrality `∫ (u-c)^p * B41 u / 2 = 0` for `p ≤ 40` and every
centre `c`, and the 41st moment
`75557863725914323419136/234010641102052260412625466160065120065714670075`.
Exact algebra only, per the part's stated scope fallback: the sharp bound
`|B41(u)| ≤ B41(1)` on `[-1,1]` and the forty-region sign/root
brackets are not claimed here; no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace UnquadraginticLegendreCapLaw
noncomputable def coeff : ℕ → ℝ
  | 0 => (17729179/666266046879966939)
  | 1 => (-354583580/46483677689300019)
  | 2 => (3368544010/5164853076588891)
  | 3 => (-6737088020/256411145646257)
  | 4 => (28632624085/47095924710537)
  | 5 => (-1557614750224/172685057271969)
  | 6 => (299541298120/3258208627773)
  | 7 => (-599082596240/888602353029)
  | 8 => (1088039715230/296200784343)
  | 9 => (-229060992680/15061056831)
  | 10 => (251967091948/5184953991)
  | 11 => (-229060992680/1892919711)
  | 12 => (148889645242/630973237)
  | 13 => (-91624397072/254272797)
  | 14 => (1579730984/3685113)
  | 15 => (-101918128/259515)
  | 16 => (6369883/23463)
  | 17 => (-7493980/54747)
  | 18 => (101270/2133)
  | 19 => (-820/81)
  | 20 => (1)
  | _ => 0
noncomputable def basis (u : ℝ) : ℝ := ∑ j ∈ Finset.range 21, coeff j * u ^ (2 * j + 1)
theorem basis_eq (u : ℝ) : basis u = (1)*u^41+(-820/81)*u^39+(101270/2133)*u^37+(-7493980/54747)*u^35+(6369883/23463)*u^33+(-101918128/259515)*u^31+(1579730984/3685113)*u^29+(-91624397072/254272797)*u^27+(148889645242/630973237)*u^25+(-229060992680/1892919711)*u^23+(251967091948/5184953991)*u^21+(-229060992680/15061056831)*u^19+(1088039715230/296200784343)*u^17+(-599082596240/888602353029)*u^15+(299541298120/3258208627773)*u^13+(-1557614750224/172685057271969)*u^11+(28632624085/47095924710537)*u^9+(-6737088020/256411145646257)*u^7+(3368544010/5164853076588891)*u^5+(-354583580/46483677689300019)*u^3+(17729179/666266046879966939)*u^1 := by
  simp [basis, coeff, Finset.sum_range_succ]; ring
noncomputable def F (t : ℝ) : ℝ := (1/84)*t^42+(-41/324)*t^40+(2665/4266)*t^38+(-1873495/985446)*t^36+(374699/93852)*t^34+(-6369883/1038060)*t^32+(394932746/55276695)*t^30+(-11453049634/1779909579)*t^28+(5726524817/1261946474)*t^26+(-28632624085/11357518266)*t^24+(5726524817/5184953991)*t^22+(-5726524817/15061056831)*t^20+(544019857615/5331614118174)*t^18+(-37442662265/1777204706058)*t^16+(74885324530/22807460394411)*t^14+(-194701843778/518055171815907)*t^12+(5726524817/188383698842148)*t^10+(-1684272005/1025644582585028)*t^8+(1684272005/30989118459533346)*t^6+(-88645895/92967355378600038)*t^4+(17729179/2665064187519867756)*t^2+(-432419/55966347937917222876)
noncomputable def Rdef (t : ℝ) : ℝ := (1/3612)*t^43+(-1/324)*t^41+(205/12798)*t^39+(-50635/985446)*t^37+(374699/3284820)*t^35+(-6369883/34255980)*t^33+(12739766/55276695)*t^31+(-394932746/1779909579)*t^29+(5726524817/34072554798)*t^27+(-5726524817/56787591330)*t^25+(5726524817/119253941793)*t^23+(-5726524817/316282193451)*t^21+(28632624085/5331614118174)*t^19+(-2202509545/1777204706058)*t^17+(14977064906/68422381183233)*t^15+(-14977064906/518055171815907)*t^13+(5726524817/2072220687263628)*t^11+(-1684272005/9230801243265252)*t^9+(1684272005/216923829216733422)*t^7+(-17729179/92967355378600038)*t^5+(17729179/7995192562559603268)*t^3+(-432419/55966347937917222876)*t^1
noncomputable def Qdef (s : ℝ) : ℝ := (1/3612)*s^19+(-247/97524)*s^18+(9139/856044)*s^17+(-776815/28249452)*s^16+(155363/3210165)*s^15+(-4816253/78114015)*s^14+(139671337/2376897885)*s^13+(-1815727381/42520062165)*s^12+(9078636905/379845888674)*s^11+(-1536384707/148635347742)*s^10+(1536384707/445906043226)*s^9+(-2653755403/3022252070754)*s^8+(45113841851/267469308261729)*s^7+(-913235665/38209901180247)*s^6+(2374412729/980720796959673)*s^5+(-2374412729/14175873337871637)*s^4+(139671337/18901164450495516)*s^3+(-8215961/44102717051156204)*s^2+(41079805/18655449312639074292)*s^1+(-432419/55966347937917222876)*s^0

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by rw [basis_eq, basis_eq]; ring
theorem basis_one : basis 1 = 274877906944 / 53098072606098965203605 := by rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = -274877906944 / 53098072606098965203605 := by rw [basis_eq]; norm_num
theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_odd (t : ℝ) : Rdef (-t) = -Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 0 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t : ℝ) : Rdef t = t * (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring

set_option maxHeartbeats 0 in
theorem basis_continuous : Continuous basis := by
  have h : basis = fun u : ℝ => ∑ j ∈ Finset.range 21, coeff j * u ^ (2 * j + 1) := rfl
  rw [h]; fun_prop

theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/84)*s^42+(-41/324)*s^40+(2665/4266)*s^38+(-1873495/985446)*s^36+(374699/93852)*s^34+(-6369883/1038060)*s^32+(394932746/55276695)*s^30+(-11453049634/1779909579)*s^28+(5726524817/1261946474)*s^26+(-28632624085/11357518266)*s^24+(5726524817/5184953991)*s^22+(-5726524817/15061056831)*s^20+(544019857615/5331614118174)*s^18+(-37442662265/1777204706058)*s^16+(74885324530/22807460394411)*s^14+(-194701843778/518055171815907)*s^12+(5726524817/188383698842148)*s^10+(-1684272005/1025644582585028)*s^8+(1684272005/30989118459533346)*s^6+(-88645895/92967355378600038)*s^4+(17729179/2665064187519867756)*s^2+(-432419/55966347937917222876))
    (f := fun u => basis u / 2)
    (fun u => by rw [basis_eq]; set h := hasDerivAt_id u; exact (((((((((((((((((((((((HasDerivAt.const_mul (1/84) (h.pow 42))).add (HasDerivAt.const_mul (-41/324) (h.pow 40))).add (HasDerivAt.const_mul (2665/4266) (h.pow 38))).add (HasDerivAt.const_mul (-1873495/985446) (h.pow 36))).add (HasDerivAt.const_mul (374699/93852) (h.pow 34))).add (HasDerivAt.const_mul (-6369883/1038060) (h.pow 32))).add (HasDerivAt.const_mul (394932746/55276695) (h.pow 30))).add (HasDerivAt.const_mul (-11453049634/1779909579) (h.pow 28))).add (HasDerivAt.const_mul (5726524817/1261946474) (h.pow 26))).add (HasDerivAt.const_mul (-28632624085/11357518266) (h.pow 24))).add (HasDerivAt.const_mul (5726524817/5184953991) (h.pow 22))).add (HasDerivAt.const_mul (-5726524817/15061056831) (h.pow 20))).add (HasDerivAt.const_mul (544019857615/5331614118174) (h.pow 18))).add (HasDerivAt.const_mul (-37442662265/1777204706058) (h.pow 16))).add (HasDerivAt.const_mul (74885324530/22807460394411) (h.pow 14))).add (HasDerivAt.const_mul (-194701843778/518055171815907) (h.pow 12))).add (HasDerivAt.const_mul (5726524817/188383698842148) (h.pow 10))).add (HasDerivAt.const_mul (-1684272005/1025644582585028) (h.pow 8))).add (HasDerivAt.const_mul (1684272005/30989118459533346) (h.pow 6))).add (HasDerivAt.const_mul (-88645895/92967355378600038) (h.pow 4))).add (HasDerivAt.const_mul (17729179/2665064187519867756) (h.pow 2))).add (hasDerivAt_const u (-432419/55966347937917222876))).congr_deriv (by simp only [id_eq]; ring))
    (basis_continuous.div_const 2)]
  unfold F; ring

set_option maxHeartbeats 0 in
theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/3612)*s^43+(-1/324)*s^41+(205/12798)*s^39+(-50635/985446)*s^37+(374699/3284820)*s^35+(-6369883/34255980)*s^33+(12739766/55276695)*s^31+(-394932746/1779909579)*s^29+(5726524817/34072554798)*s^27+(-5726524817/56787591330)*s^25+(5726524817/119253941793)*s^23+(-5726524817/316282193451)*s^21+(28632624085/5331614118174)*s^19+(-2202509545/1777204706058)*s^17+(14977064906/68422381183233)*s^15+(-14977064906/518055171815907)*s^13+(5726524817/2072220687263628)*s^11+(-1684272005/9230801243265252)*s^9+(1684272005/216923829216733422)*s^7+(-17729179/92967355378600038)*s^5+(17729179/7995192562559603268)*s^3+(-432419/55966347937917222876)*s^1)
    (f := fun u => F u)
    (fun u => by unfold F; set h := hasDerivAt_id u; exact (((((((((((((((((((((((HasDerivAt.const_mul (1/3612) (h.pow 43))).add (HasDerivAt.const_mul (-1/324) (h.pow 41))).add (HasDerivAt.const_mul (205/12798) (h.pow 39))).add (HasDerivAt.const_mul (-50635/985446) (h.pow 37))).add (HasDerivAt.const_mul (374699/3284820) (h.pow 35))).add (HasDerivAt.const_mul (-6369883/34255980) (h.pow 33))).add (HasDerivAt.const_mul (12739766/55276695) (h.pow 31))).add (HasDerivAt.const_mul (-394932746/1779909579) (h.pow 29))).add (HasDerivAt.const_mul (5726524817/34072554798) (h.pow 27))).add (HasDerivAt.const_mul (-5726524817/56787591330) (h.pow 25))).add (HasDerivAt.const_mul (5726524817/119253941793) (h.pow 23))).add (HasDerivAt.const_mul (-5726524817/316282193451) (h.pow 21))).add (HasDerivAt.const_mul (28632624085/5331614118174) (h.pow 19))).add (HasDerivAt.const_mul (-2202509545/1777204706058) (h.pow 17))).add (HasDerivAt.const_mul (14977064906/68422381183233) (h.pow 15))).add (HasDerivAt.const_mul (-14977064906/518055171815907) (h.pow 13))).add (HasDerivAt.const_mul (5726524817/2072220687263628) (h.pow 11))).add (HasDerivAt.const_mul (-1684272005/9230801243265252) (h.pow 9))).add (HasDerivAt.const_mul (1684272005/216923829216733422) (h.pow 7))).add (HasDerivAt.const_mul (-17729179/92967355378600038) (h.pow 5))).add (HasDerivAt.const_mul (17729179/7995192562559603268) (h.pow 3))).add (HasDerivAt.const_mul (-432419/55966347937917222876) (h.pow 1))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring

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

theorem mono_eq_sum (n : ℕ) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2
      = ∑ j ∈ Finset.range 21, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (n + (2 * j + 1) + 1)) / (n + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ n * basis u / 2
      = ∑ j ∈ Finset.range 21, (coeff j / 2) * u ^ (n + (2 * j + 1)) := by
    intro u
    rw [basis, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun j u => (coeff j / 2) * u ^ (n + (2 * j + 1)))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · intro j
    exact IntervalIntegrable.const_mul
      ((continuous_id.pow _).intervalIntegrable _ _) _

theorem mono_even (n : ℕ) (hn : Even n) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  have h1 : (∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2)
      = ∫ u in (-1 : ℝ)..1, (-u) ^ n * basis (-u) / 2 := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ n * basis x / 2)
      (a := (-1 : ℝ)) (b := (1 : ℝ))
    simpa using h.symm
  have h2 : ∀ u : ℝ, (-u) ^ n * basis (-u) / 2 = -(u ^ n * basis u / 2) := by
    intro u; rw [basis_odd, hn.neg_pow]; ring
  rw [intervalIntegral.integral_congr (fun u _ => h2 u),
    intervalIntegral.integral_neg] at h1
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_le (n : ℕ) (hn : n ≤ 40) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact mono_even n he
  · obtain ⟨m, rfl⟩ := ho
    have hm : m ≤ 19 := by omega
    interval_cases m
    · show ∫ u in (-1 : ℝ)..1, u ^ 1 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 3 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 5 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 7 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 9 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 11 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 13 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 15 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 17 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 19 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 21 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 23 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 25 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 27 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 29 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 31 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 33 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 35 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 37 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 39 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_41 :
    ∫ u in (-1 : ℝ)..1, u ^ 41 * basis u / 2
      = 75557863725914323419136 / 234010641102052260412625466160065120065714670075 := by
  rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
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

theorem moment_le (p : ℕ) (hp : p ≤ 40) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_41 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 41 * basis u / 2
      = 75557863725914323419136 / 234010641102052260412625466160065120065714670075 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 41]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_41
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end UnquadraginticLegendreCapLaw
