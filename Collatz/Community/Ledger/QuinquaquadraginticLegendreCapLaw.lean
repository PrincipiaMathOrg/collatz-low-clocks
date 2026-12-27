import Mathlib

/-!
# Quinquaquadragintic Legendre cap law (abstract core)

Basis `B45` (a positive scalar multiple of the degree-45 Legendre
polynomial, odd): exact even antiderivative `F` with `F(1) = F(-1) = 0`,
exact odd second integral `R` with `R(t) = t * (t^2-1)^2 * Q(t^2)`,
`R(0) = R(1) = R(-1) = 0`, endpoint values
`B45(1) = 2199023255552/6489213830472088210604445`, `B45(-1) = -B45(1)`,
moment neutrality for `p ≤ 44` at every centre, and the 45th moment
`4835703278458516698824704/3832000548520711074752926644284177020306255091980275`.
Exact algebra only, per the part scope fallback: sharp bound and
forty-four-region sign brackets are not claimed; no census/gamma/
persistence claim.
-/

open intervalIntegral

namespace QuinquaquadraginticLegendreCapLaw
noncomputable def coeff : ℕ → ℝ
  | 0 => (394321395/216199028168318780963)
  | 1 => (-2891690230/4599979322730186829)
  | 2 => (42507846381/657139903247169547)
  | 3 => (-121450989660/38655288426304091)
  | 4 => (192297400295/2188035193941741)
  | 5 => (-1153784401770/729345064647247)
  | 6 => (14333552375835/729345064647247)
  | 7 => (-2184160362032/12361780756733)
  | 8 => (240900039930/202652143553)
  | 9 => (-1242537048060/202652143553)
  | 10 => (4999732407670/202652143553)
  | 11 => (-5454253535640/69567153757)
  | 12 => (2999839444602/15123294295)
  | 13 => (-153837920236/383407461)
  | 14 => (10988422874/16923617)
  | 15 => (-14178610160/16923617)
  | 16 => (43421993615/50770851)
  | 17 => (-2481256778/3641791)
  | 18 => (1508872365/3641791)
  | 19 => (-8145060/43877)
  | 20 => (148995/2581)
  | 21 => (-990/89)
  | 22 => (1)
  | _ => 0
noncomputable def basis (u : ℝ) : ℝ := ∑ j ∈ Finset.range 23, coeff j * u ^ (2 * j + 1)
theorem basis_eq (u : ℝ) : basis u = (1)*u^45+(-990/89)*u^43+(148995/2581)*u^41+(-8145060/43877)*u^39+(1508872365/3641791)*u^37+(-2481256778/3641791)*u^35+(43421993615/50770851)*u^33+(-14178610160/16923617)*u^31+(10988422874/16923617)*u^29+(-153837920236/383407461)*u^27+(2999839444602/15123294295)*u^25+(-5454253535640/69567153757)*u^23+(4999732407670/202652143553)*u^21+(-1242537048060/202652143553)*u^19+(240900039930/202652143553)*u^17+(-2184160362032/12361780756733)*u^15+(14333552375835/729345064647247)*u^13+(-1153784401770/729345064647247)*u^11+(192297400295/2188035193941741)*u^9+(-121450989660/38655288426304091)*u^7+(42507846381/657139903247169547)*u^5+(-2891690230/4599979322730186829)*u^3+(394321395/216199028168318780963)*u^1 := by
  simp [basis, coeff, Finset.sum_range_succ]; ring
noncomputable def F (t : ℝ) : ℝ := (1/92)*t^46+(-45/356)*t^44+(7095/10324)*t^42+(-407253/175508)*t^40+(79414335/14567164)*t^38+(-1240628389/131104476)*t^36+(43421993615/3452417868)*t^34+(-886163135/67694468)*t^32+(5494211437/507708510)*t^30+(-5494211437/766814922)*t^28+(115378440177/30246588590)*t^26+(-227260563985/139134307514)*t^24+(227260563985/405304287106)*t^22+(-62126852403/405304287106)*t^20+(40150006655/1215912861318)*t^18+(-136510022627/24723561513466)*t^16+(2047650339405/2917380258588988)*t^14+(-192297400295/2917380258588988)*t^12+(38459480059/8752140775766964)*t^10+(-30362747415/154621153705216364)*t^8+(14169282127/2628559612988678188)*t^6+(-1445845115/18399917290920747316)*t^4+(394321395/864796112673275123852)*t^2+(-26288093/59670931774455983545788)
noncomputable def Rdef (t : ℝ) : ℝ := (1/4324)*t^47+(-1/356)*t^45+(165/10324)*t^43+(-9933/175508)*t^41+(2036265/14567164)*t^39+(-33530497/131104476)*t^37+(1240628389/3452417868)*t^35+(-80560285/203083404)*t^33+(177232627/507708510)*t^31+(-5494211437/22237632738)*t^29+(38459480059/272219297310)*t^27+(-45452112797/695671537570)*t^25+(227260563985/9321998603438)*t^23+(-2958421543/405304287106)*t^21+(2113158245/1215912861318)*t^19+(-8030001331/24723561513466)*t^17+(136510022627/2917380258588988)*t^15+(-14792107715/2917380258588988)*t^13+(3496316369/8752140775766964)*t^11+(-10120915805/463863461115649092)*t^9+(2024183161/2628559612988678188)*t^7+(-289169023/18399917290920747316)*t^5+(131440465/864796112673275123852)*t^3+(-26288093/59670931774455983545788)*t^1
noncomputable def Qdef (s : ℝ) : ℝ := (1/4324)*s^21+(-903/384836)*s^20+(61705/5580122)*s^19+(-3048227/94862074)*s^18+(1015059591/15747104284)*s^17+(-789490793/8336702268)*s^16+(17368797446/164649869793)*s^15+(-4994737670/54883289931)*s^14+(3496316369/56775817170)*s^13+(-45452112797/1381544884470)*s^12+(45452112797/3269656226579)*s^11+(-45452112797/9808968679737)*s^10+(1590823947895/1314401803084758)*s^9+(-107310017787/438133934361586)*s^8+(24820004114/657200901542379)*s^7+(-173740028798/40089254994085119)*s^6+(1129310187187/3153688059534696028)*s^5+(-192297400295/9461064178604088084)*s^4+(3496316369/4730532089302044042)*s^3+(-1288116557/83572733577669444742)*s^2+(1288116557/8524418824922283363684)*s^1+(-26288093/59670931774455983545788)*s^0

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by rw [basis_eq, basis_eq]; ring
theorem basis_one : basis 1 = 2199023255552 / 6489213830472088210604445 := by rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = -2199023255552 / 6489213830472088210604445 := by rw [basis_eq]; norm_num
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
set_option maxRecDepth 100000 in
theorem basis_continuous : Continuous basis := by
  have h : basis = fun u : ℝ => ∑ j ∈ Finset.range 23, coeff j * u ^ (2 * j + 1) := rfl
  rw [h]; fun_prop

theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/92)*s^46+(-45/356)*s^44+(7095/10324)*s^42+(-407253/175508)*s^40+(79414335/14567164)*s^38+(-1240628389/131104476)*s^36+(43421993615/3452417868)*s^34+(-886163135/67694468)*s^32+(5494211437/507708510)*s^30+(-5494211437/766814922)*s^28+(115378440177/30246588590)*s^26+(-227260563985/139134307514)*s^24+(227260563985/405304287106)*s^22+(-62126852403/405304287106)*s^20+(40150006655/1215912861318)*s^18+(-136510022627/24723561513466)*s^16+(2047650339405/2917380258588988)*s^14+(-192297400295/2917380258588988)*s^12+(38459480059/8752140775766964)*s^10+(-30362747415/154621153705216364)*s^8+(14169282127/2628559612988678188)*s^6+(-1445845115/18399917290920747316)*s^4+(394321395/864796112673275123852)*s^2+(-26288093/59670931774455983545788))
    (f := fun u => basis u / 2)
    (fun u => by rw [basis_eq]; set h := hasDerivAt_id u; exact (((((((((((((((((((((((((HasDerivAt.const_mul (1/92) (h.pow 46))).add (HasDerivAt.const_mul (-45/356) (h.pow 44))).add (HasDerivAt.const_mul (7095/10324) (h.pow 42))).add (HasDerivAt.const_mul (-407253/175508) (h.pow 40))).add (HasDerivAt.const_mul (79414335/14567164) (h.pow 38))).add (HasDerivAt.const_mul (-1240628389/131104476) (h.pow 36))).add (HasDerivAt.const_mul (43421993615/3452417868) (h.pow 34))).add (HasDerivAt.const_mul (-886163135/67694468) (h.pow 32))).add (HasDerivAt.const_mul (5494211437/507708510) (h.pow 30))).add (HasDerivAt.const_mul (-5494211437/766814922) (h.pow 28))).add (HasDerivAt.const_mul (115378440177/30246588590) (h.pow 26))).add (HasDerivAt.const_mul (-227260563985/139134307514) (h.pow 24))).add (HasDerivAt.const_mul (227260563985/405304287106) (h.pow 22))).add (HasDerivAt.const_mul (-62126852403/405304287106) (h.pow 20))).add (HasDerivAt.const_mul (40150006655/1215912861318) (h.pow 18))).add (HasDerivAt.const_mul (-136510022627/24723561513466) (h.pow 16))).add (HasDerivAt.const_mul (2047650339405/2917380258588988) (h.pow 14))).add (HasDerivAt.const_mul (-192297400295/2917380258588988) (h.pow 12))).add (HasDerivAt.const_mul (38459480059/8752140775766964) (h.pow 10))).add (HasDerivAt.const_mul (-30362747415/154621153705216364) (h.pow 8))).add (HasDerivAt.const_mul (14169282127/2628559612988678188) (h.pow 6))).add (HasDerivAt.const_mul (-1445845115/18399917290920747316) (h.pow 4))).add (HasDerivAt.const_mul (394321395/864796112673275123852) (h.pow 2))).add (hasDerivAt_const u (-26288093/59670931774455983545788))).congr_deriv (by simp only [id_eq]; ring))
    (basis_continuous.div_const 2)]
  unfold F; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/4324)*s^47+(-1/356)*s^45+(165/10324)*s^43+(-9933/175508)*s^41+(2036265/14567164)*s^39+(-33530497/131104476)*s^37+(1240628389/3452417868)*s^35+(-80560285/203083404)*s^33+(177232627/507708510)*s^31+(-5494211437/22237632738)*s^29+(38459480059/272219297310)*s^27+(-45452112797/695671537570)*s^25+(227260563985/9321998603438)*s^23+(-2958421543/405304287106)*s^21+(2113158245/1215912861318)*s^19+(-8030001331/24723561513466)*s^17+(136510022627/2917380258588988)*s^15+(-14792107715/2917380258588988)*s^13+(3496316369/8752140775766964)*s^11+(-10120915805/463863461115649092)*s^9+(2024183161/2628559612988678188)*s^7+(-289169023/18399917290920747316)*s^5+(131440465/864796112673275123852)*s^3+(-26288093/59670931774455983545788)*s^1)
    (f := fun u => F u)
    (fun u => by unfold F; set h := hasDerivAt_id u; exact (((((((((((((((((((((((((HasDerivAt.const_mul (1/4324) (h.pow 47))).add (HasDerivAt.const_mul (-1/356) (h.pow 45))).add (HasDerivAt.const_mul (165/10324) (h.pow 43))).add (HasDerivAt.const_mul (-9933/175508) (h.pow 41))).add (HasDerivAt.const_mul (2036265/14567164) (h.pow 39))).add (HasDerivAt.const_mul (-33530497/131104476) (h.pow 37))).add (HasDerivAt.const_mul (1240628389/3452417868) (h.pow 35))).add (HasDerivAt.const_mul (-80560285/203083404) (h.pow 33))).add (HasDerivAt.const_mul (177232627/507708510) (h.pow 31))).add (HasDerivAt.const_mul (-5494211437/22237632738) (h.pow 29))).add (HasDerivAt.const_mul (38459480059/272219297310) (h.pow 27))).add (HasDerivAt.const_mul (-45452112797/695671537570) (h.pow 25))).add (HasDerivAt.const_mul (227260563985/9321998603438) (h.pow 23))).add (HasDerivAt.const_mul (-2958421543/405304287106) (h.pow 21))).add (HasDerivAt.const_mul (2113158245/1215912861318) (h.pow 19))).add (HasDerivAt.const_mul (-8030001331/24723561513466) (h.pow 17))).add (HasDerivAt.const_mul (136510022627/2917380258588988) (h.pow 15))).add (HasDerivAt.const_mul (-14792107715/2917380258588988) (h.pow 13))).add (HasDerivAt.const_mul (3496316369/8752140775766964) (h.pow 11))).add (HasDerivAt.const_mul (-10120915805/463863461115649092) (h.pow 9))).add (HasDerivAt.const_mul (2024183161/2628559612988678188) (h.pow 7))).add (HasDerivAt.const_mul (-289169023/18399917290920747316) (h.pow 5))).add (HasDerivAt.const_mul (131440465/864796112673275123852) (h.pow 3))).add (HasDerivAt.const_mul (-26288093/59670931774455983545788) (h.pow 1))).congr_deriv (by simp only [id_eq]; ring))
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
      = ∑ j ∈ Finset.range 23, coeff j / 2 *
          ((1 - (-1 : ℝ) ^ (n + (2 * j + 1) + 1)) / (n + (2 * j + 1) + 1 : ℝ)) := by
  have hexp : ∀ u : ℝ, u ^ n * basis u / 2
      = ∑ j ∈ Finset.range 23, (coeff j / 2) * u ^ (n + (2 * j + 1)) := by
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
theorem mono_moment_le (n : ℕ) (hn : n ≤ 44) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact mono_even n he
  · obtain ⟨m, rfl⟩ := ho
    have hm : m ≤ 21 := by omega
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
    · show ∫ u in (-1 : ℝ)..1, u ^ 41 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]
    · show ∫ u in (-1 : ℝ)..1, u ^ 43 * basis u / 2 = 0
      rw [mono_eq_sum]; norm_num [coeff, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_45 :
    ∫ u in (-1 : ℝ)..1, u ^ 45 * basis u / 2
      = 4835703278458516698824704 / 3832000548520711074752926644284177020306255091980275 := by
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

theorem moment_le (p : ℕ) (hp : p ≤ 44) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_45 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 45 * basis u / 2
      = 4835703278458516698824704 / 3832000548520711074752926644284177020306255091980275 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 45]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_45
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end QuinquaquadraginticLegendreCapLaw
