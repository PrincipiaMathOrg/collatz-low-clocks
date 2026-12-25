import Mathlib

/-!
# Sexaquadragintic Legendre cap law (abstract core)

Basis `B46` (a positive scalar multiple of the degree-46 Legendre
polynomial, leading coefficient 1): exact odd antiderivative `F` with
`F(1) = F(-1) = 0`, exact even second integral `R` with
`R(t) = (t^2-1)^2*Q(t^2)`, `R(0) = 2022161/435857240787330662421408`,
`R(1) = R(-1) = 0`, endpoint values
`B46(1) = B46(-1) = 4398046511104/25674715590128696833261065`, moment neutrality
`∫ (u-c)^p*B46 u/2 = 0` for `p ≤ 45` and every centre `c`, and
the 46th moment `19342813113834066795298816/61304764918961772827285478621128525752082867378882925` (twice the dm46 value stated in the part; exact-verified).
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace SexaquadraginticLegendreCapLaw

/-- Rational coefficients of `B46` by degree. -/
def c : ℕ → ℚ
| 0 => -30332415/1513393197178231466741
| 2 => 697645545/32199855259111307803
| 4 => -2558033665/657139903247169547
| 6 => 10743741393/38655288426304091
| 8 => -7674100995/729345064647247
| 10 => 534629035985/2188035193941741
| 12 => -2770350459195/729345064647247
| 14 => 47095957806315/1124922048862703
| 16 => -6279461040842/18441345063323
| 18 => 5540700918390/2634477866189
| 20 => -2041310864670/202652143553
| 22 => 114878966410/3024658859
| 24 => -344636899230/3024658859
| 26 => 58323167562/213004145
| 28 => -19441055854/36765099
| 30 => 97205279270/118465319
| 32 => -17246097935/16923617
| 34 => 10974789595/10925373
| 36 => -2822088753/3641791
| 38 => 20071755/43877
| 40 => -6690585/33553
| 42 => 489555/8099
| 44 => -1035/91
| 46 => 1
| _ => 0

noncomputable def basis (u:ℝ):ℝ := ∑ i ∈ Finset.range 47, (c i:ℝ)*u^i
noncomputable def F (t:ℝ):ℝ := (1/94:ℝ)*t^47+(-23/182:ℝ)*t^45+(11385/16198:ℝ)*t^43+(-163185/67106:ℝ)*t^41+(6690585/1140802:ℝ)*t^39+(-76272669/7283582:ℝ)*t^37+(313565417/21850746:ℝ)*t^35+(-1567827085/101541702:ℝ)*t^33+(1567827085/118465319:ℝ)*t^31+(-9720527927/1066187871:ℝ)*t^29+(9720527927/1917037305:ℝ)*t^27+(-34463689923/15123294295:ℝ)*t^25+(2497368835/3024658859:ℝ)*t^23+(-48602639635/202652143553:ℝ)*t^21+(145807918905/2634477866189:ℝ)*t^19+(-184690030613/18441345063323:ℝ)*t^17+(3139730520421/2249844097725406:ℝ)*t^15+(-2770350459195/18962971680828422:ℝ)*t^13+(48602639635/4376070387883482:ℝ)*t^11+(-2558033665/4376070387883482:ℝ)*t^9+(1534820199/77310576852608182:ℝ)*t^7+(-511606733/1314279806494339094:ℝ)*t^5+(232548515/64399710518222615606:ℝ)*t^3+(-30332415/3026786394356462933482:ℝ)*t^1
noncomputable def Rdef (t:ℝ):ℝ := (1/4512:ℝ)*t^48+(-1/364:ℝ)*t^46+(1035/64792:ℝ)*t^44+(-54395/939484:ℝ)*t^42+(1338117/9126416:ℝ)*t^40+(-4014351/14567164:ℝ)*t^38+(313565417/786626856:ℝ)*t^36+(-1567827085/3452417868:ℝ)*t^34+(1567827085/3790890208:ℝ)*t^32+(-9720527927/31985636130:ℝ)*t^30+(9720527927/53677044540:ℝ)*t^28+(-2651053071/30246588590:ℝ)*t^26+(2497368835/72591812616:ℝ)*t^24+(-4418421785/405304287106:ℝ)*t^22+(29161583781/10537911464756:ℝ)*t^20+(-184690030613/331944211139814:ℝ)*t^18+(3139730520421/35997505563606496:ℝ)*t^16+(-2770350459195/265481603531597908:ℝ)*t^14+(48602639635/52512844654601784:ℝ)*t^12+(-511606733/8752140775766964:ℝ)*t^10+(1534820199/618484614820865456:ℝ)*t^8+(-511606733/7885678838966034564:ℝ)*t^6+(232548515/257598842072890462424:ℝ)*t^4+(-30332415/6053572788712925866964:ℝ)*t^2+(2022161/435857240787330662421408:ℝ)
noncomputable def Qdef (s:ℝ):ℝ := (1/4512:ℝ)*s^22+(-473/205296:ℝ)*s^21+(19393/1740128:ℝ)*s^20+(-96965/2911368:ℝ)*s^19+(13633279/197973024:ℝ)*s^18+(-286298859/2738626832:ℝ)*s^17+(1049762483/8699167584:ℝ)*s^16+(-4648948139/42952139946:ℝ)*s^15+(2113158245/27647354448:ℝ)*s^14+(-422631649/9874055160:ℝ)*s^13+(5494211437/288322410672:ℝ)*s^12+(-11487896641/1705907596476:ℝ)*s^11+(38459480059/20470891157712:ℝ)*s^10+(-281050046585/685774853783352:ℝ)*s^9+(136510022627/1981127355374128:ℝ)*s^8+(-136510022627/15601377923571258:ℝ)*s^7+(136510022627/167329064323137888:ℝ)*s^6+(-88330014641/1645402465844189232:ℝ)*s^5+(23244740695/9872414795065135392:ℝ)*s^4+(-155706397/2468103698766283848:ℝ)*s^3+(155706397/174412661379484058592:ℝ)*s^2+(-22243771/4447522865176843494096:ℝ)*s^1+(2022161/435857240787330662421408:ℝ)*s^0

set_option maxRecDepth 10000 in
theorem basis_eq (u:ℝ) : basis u = (1:ℝ)*u^46+(-1035/91:ℝ)*u^44+(489555/8099:ℝ)*u^42+(-6690585/33553:ℝ)*u^40+(20071755/43877:ℝ)*u^38+(-2822088753/3641791:ℝ)*u^36+(10974789595/10925373:ℝ)*u^34+(-17246097935/16923617:ℝ)*u^32+(97205279270/118465319:ℝ)*u^30+(-19441055854/36765099:ℝ)*u^28+(58323167562/213004145:ℝ)*u^26+(-344636899230/3024658859:ℝ)*u^24+(114878966410/3024658859:ℝ)*u^22+(-2041310864670/202652143553:ℝ)*u^20+(5540700918390/2634477866189:ℝ)*u^18+(-6279461040842/18441345063323:ℝ)*u^16+(47095957806315/1124922048862703:ℝ)*u^14+(-2770350459195/729345064647247:ℝ)*u^12+(534629035985/2188035193941741:ℝ)*u^10+(-7674100995/729345064647247:ℝ)*u^8+(10743741393/38655288426304091:ℝ)*u^6+(-2558033665/657139903247169547:ℝ)*u^4+(697645545/32199855259111307803:ℝ)*u^2+(-30332415/1513393197178231466741:ℝ) := by
  unfold basis; norm_num [c, Finset.sum_range_succ]; ring

theorem ftc {G f:ℝ → ℝ} {a b:ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_one : basis 1 = 4398046511104/25674715590128696833261065 := by
  rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = 4398046511104/25674715590128696833261065 := by
  rw [basis_eq]; norm_num
theorem F_odd (t:ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t:ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 2022161/435857240787330662421408 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t:ℝ) : Rdef t = (t^2-1)^2*Qdef (t^2) := by
  unfold Rdef Qdef; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_basis_half (t:ℝ) : ∫ u in (-1:ℝ)..t, basis u/2 = F t := by
  rw [ftc (G := fun s:ℝ => (1/94:ℝ)*s^47+(-23/182:ℝ)*s^45+(11385/16198:ℝ)*s^43+(-163185/67106:ℝ)*s^41+(6690585/1140802:ℝ)*s^39+(-76272669/7283582:ℝ)*s^37+(313565417/21850746:ℝ)*s^35+(-1567827085/101541702:ℝ)*s^33+(1567827085/118465319:ℝ)*s^31+(-9720527927/1066187871:ℝ)*s^29+(9720527927/1917037305:ℝ)*s^27+(-34463689923/15123294295:ℝ)*s^25+(2497368835/3024658859:ℝ)*s^23+(-48602639635/202652143553:ℝ)*s^21+(145807918905/2634477866189:ℝ)*s^19+(-184690030613/18441345063323:ℝ)*s^17+(3139730520421/2249844097725406:ℝ)*s^15+(-2770350459195/18962971680828422:ℝ)*s^13+(48602639635/4376070387883482:ℝ)*s^11+(-2558033665/4376070387883482:ℝ)*s^9+(1534820199/77310576852608182:ℝ)*s^7+(-511606733/1314279806494339094:ℝ)*s^5+(232548515/64399710518222615606:ℝ)*s^3+(-30332415/3026786394356462933482:ℝ)*s^1)
    (f := fun u => basis u/2)
    (fun u => by rw [basis_eq]; exact (((((((((((((((((((((((((((hasDerivAt_id u).pow 47).const_mul (1/94:ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-23/182:ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (11385/16198:ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-163185/67106:ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (6690585/1140802:ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-76272669/7283582:ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (313565417/21850746:ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-1567827085/101541702:ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (1567827085/118465319:ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-9720527927/1066187871:ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (9720527927/1917037305:ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-34463689923/15123294295:ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (2497368835/3024658859:ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-48602639635/202652143553:ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (145807918905/2634477866189:ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-184690030613/18441345063323:ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (3139730520421/2249844097725406:ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-2770350459195/18962971680828422:ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (48602639635/4376070387883482:ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-2558033665/4376070387883482:ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (1534820199/77310576852608182:ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-511606733/1314279806494339094:ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (232548515/64399710518222615606:ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-30332415/3026786394356462933482:ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by simp only [basis_eq]; fun_prop)]
  unfold F; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_F (t:ℝ) : ∫ u in (-1:ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s:ℝ => (1/4512:ℝ)*s^48+(-1/364:ℝ)*s^46+(1035/64792:ℝ)*s^44+(-54395/939484:ℝ)*s^42+(1338117/9126416:ℝ)*s^40+(-4014351/14567164:ℝ)*s^38+(313565417/786626856:ℝ)*s^36+(-1567827085/3452417868:ℝ)*s^34+(1567827085/3790890208:ℝ)*s^32+(-9720527927/31985636130:ℝ)*s^30+(9720527927/53677044540:ℝ)*s^28+(-2651053071/30246588590:ℝ)*s^26+(2497368835/72591812616:ℝ)*s^24+(-4418421785/405304287106:ℝ)*s^22+(29161583781/10537911464756:ℝ)*s^20+(-184690030613/331944211139814:ℝ)*s^18+(3139730520421/35997505563606496:ℝ)*s^16+(-2770350459195/265481603531597908:ℝ)*s^14+(48602639635/52512844654601784:ℝ)*s^12+(-511606733/8752140775766964:ℝ)*s^10+(1534820199/618484614820865456:ℝ)*s^8+(-511606733/7885678838966034564:ℝ)*s^6+(232548515/257598842072890462424:ℝ)*s^4+(-30332415/6053572788712925866964:ℝ)*s^2+(2022161/435857240787330662421408:ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact ((((((((((((((((((((((((((((hasDerivAt_id u).pow 48).const_mul (1/4512:ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (-1/364:ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (1035/64792:ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-54395/939484:ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (1338117/9126416:ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-4014351/14567164:ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (313565417/786626856:ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-1567827085/3452417868:ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (1567827085/3790890208:ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-9720527927/31985636130:ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (9720527927/53677044540:ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-2651053071/30246588590:ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (2497368835/72591812616:ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-4418421785/405304287106:ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (29161583781/10537911464756:ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-184690030613/331944211139814:ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (3139730520421/35997505563606496:ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-2770350459195/265481603531597908:ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (48602639635/52512844654601784:ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-511606733/8752140775766964:ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1534820199/618484614820865456:ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-511606733/7885678838966034564:ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (232548515/257598842072890462424:ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-30332415/6053572788712925866964:ℝ))).add (hasDerivAt_const u (2022161/435857240787330662421408:ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring

theorem integral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume (-1) 1) :
    ∫ u in (-1:ℝ)..1, ∑ i ∈ Finset.range n, f i u
      = ∑ i ∈ Finset.range n, ∫ u in (-1:ℝ)..1, f i u := by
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
          have hfun : (fun x => ∑ i ∈ Finset.range (m+1), f i x)
              = (fun x => (∑ i ∈ Finset.range m, f i x)+f m x) :=
            funext fun x => Finset.sum_range_succ _ _
          rw [hfun]
          exact ihm.add (hf m)
      exact hint n
    · exact hf n

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in

theorem integral_pow_sym (k:ℕ) :
    ∫ u in (-1:ℝ)..1, u^k = if Even k then 2/((k:ℝ)+1) else 0 := by
  rw [integral_pow]
  by_cases hk : Even k
  · have h1 : (-1:ℝ)^(k+1) = -1 := by
      rw [pow_succ, hk.neg_one_pow]; norm_num
    simp [hk, h1]; field_simp; ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have h1 : (-1:ℝ)^(k+1) = 1 := by
      obtain ⟨m, hm⟩ := hodd
      have h2 : k+1 = 2*(m+1) := by omega
      rw [h2, pow_mul]; norm_num
    simp [hk, h1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem mono_moment_gen (n:ℕ) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 =
      ((∑ i ∈ Finset.range 47, c i/2*(if Even (n+i) then 2/((n+i:ℚ)+1) else 0) : ℚ):ℝ) := by
  have hexp : ∀ u:ℝ, u^n*basis u/2 =
      ∑ i ∈ Finset.range 47, ((c i/2:ℚ):ℝ)*u^(n+i) := by
    intro u
    calc u^n*basis u/2 = ∑ i ∈ Finset.range 47, (u^n*((c i:ℝ)*u^i))/2 := by
          unfold basis; rw [Finset.mul_sum, Finset.sum_div]
      _ = ∑ i ∈ Finset.range 47, ((c i/2:ℚ):ℝ)*u^(n+i) := by
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun i u => ((c i/2:ℚ):ℝ)*u^(n+i))]
  · push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow_sym]
    by_cases h : Even (n+i) <;> simp [h] <;> push_cast <;> field_simp <;> ring
  · intro i
    apply IntervalIntegrable.const_mul
    exact (continuous_pow _).intervalIntegrable _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem mono_moment_le (n:ℕ) (hn : n ≤ 45) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 = 0 := by
  rw [mono_moment_gen]
  interval_cases n <;> norm_num [c, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem mono_moment_46 :
    ∫ u in (-1:ℝ)..1, u^46*basis u/2
      = 19342813113834066795298816/61304764918961772827285478621128525752082867378882925 := by
  rw [mono_moment_gen]; norm_num [c, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem moment_sum (p : ℕ) (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ p*basis u / 2
      = ∑ i ∈ Finset.range (p+1),
          ((-c) ^ (p - i)*(p.choose i:ℝ))
           *∫ u in (-1:ℝ)..1, u ^ i*basis u / 2 := by
  have hexp : ∀ u:ℝ, (u - c) ^ p*basis u / 2
      = ∑ i ∈ Finset.range (p+1),
          ((-c) ^ (p - i)*(p.choose i:ℝ))*(u ^ i*basis u / 2) := by
    intro u
    rw [show u - c = u+(-c) by ring, add_pow, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun i u =>
      ((-c) ^ (p - i)*(p.choose i:ℝ))*(u ^ i*basis u / 2))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
  · intro i
    apply IntervalIntegrable.const_mul
    exact (by unfold basis; fun_prop :
      Continuous fun u:ℝ => u ^ i*basis u / 2).intervalIntegrable _ _

set_option maxRecDepth 10000 in
theorem moment_le (p : ℕ) (hp : p ≤ 45) (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ p*basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

set_option maxRecDepth 10000 in
theorem moment_46 (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ 46*basis u / 2
      = 19342813113834066795298816 / 61304764918961772827285478621128525752082867378882925 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 46]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_46
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end SexaquadraginticLegendreCapLaw
