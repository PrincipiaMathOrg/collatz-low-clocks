import Mathlib

/-!
# Quadragintaquattuor Legendre cap law (abstract core)

Basis `B44` (a positive scalar multiple of the degree-44 Legendre
polynomial, leading coefficient 1): exact odd antiderivative `F` with
`F(1) = F(-1) = 0`, exact even second integral `R` with
`R(t) = (t^2-1)^2*Q(t^2)`, `R(0) = -611351/30170695841017070332140`,
`R(1) = R(-1) = 0`, endpoint values
`B44(1) = B44(-1) = 2199023255552/3281063172710606398620225`, moment neutrality
`∫ (u-c)^p*B44 u/2 = 0` for `p ≤ 43` and every centre `c`, and
the 44th moment `4835703278458516698824704/958118423355283359226407760794599143859756335505625`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace QuadragintaquattuorLegendreCapLaw

/-- Rational coefficients of `B44` by degree. -/
def c : ℕ → ℚ
| 0 => 26288093/327942346098011634045
| 2 => -578338046/7287607691066925201
| 4 => 289169023/22150783255522569
| 6 => -56677128508/66452349766567707
| 8 => 38459480059/1302987250324857
| 10 => -76918960118/122923325502345
| 12 => 653811161003/73753995301407
| 14 => -2184160362032/24584665100469
| 16 => 273020045254/416689238991
| 18 => -224840037268/61478740179
| 20 => 538432720826/34154855655
| 22 => -363616902376/6830971131
| 24 => 999946481534/7034880717
| 26 => -153837920236/509773965
| 28 => 10988422874/21539745
| 30 => -87907382992/128353275
| 32 => 1240628389/1711377
| 34 => -17368797446/29093409
| 36 => 1240628389/3314439
| 38 => -7059052/40919
| 40 => 135751/2465
| 42 => -946/87
| 44 => 1
| _ => 0

noncomputable def basis (u:ℝ):ℝ := ∑ i ∈ Finset.range 45, (c i:ℝ)*u^i
noncomputable def F (t:ℝ):ℝ := (1/90:ℝ)*t^45+(-11/87:ℝ)*t^43+(3311/4930:ℝ)*t^41+(-271502/122757:ℝ)*t^39+(33530497/6628878:ℝ)*t^37+(-1240628389/145467045:ℝ)*t^35+(112784399/10268262:ℝ)*t^33+(-1417861016/128353275:ℝ)*t^31+(5494211437/624652605:ℝ)*t^29+(-76918960118/13763897055:ℝ)*t^27+(499973240767/175872017925:ℝ)*t^25+(-181808451188/157112336013:ℝ)*t^23+(38459480059/102464566965:ℝ)*t^21+(-5916843086/61478740179:ℝ)*t^19+(8030001331/416689238991:ℝ)*t^17+(-1092080181016/368769976507035:ℝ)*t^15+(50293166231/147507990602814:ℝ)*t^13+(-3496316369/122923325502345:ℝ)*t^11+(38459480059/23453770505847426:ℝ)*t^9+(-4048366322/66452349766567707:ℝ)*t^7+(289169023/221507832555225690:ℝ)*t^5+(-289169023/21862823073200775603:ℝ)*t^3+(26288093/655884692196023268090:ℝ)*t^1
noncomputable def Rdef (t:ℝ):ℝ := (1/4140:ℝ)*t^46+(-1/348:ℝ)*t^44+(473/29580:ℝ)*t^42+(-135751/2455140:ℝ)*t^40+(1764763/13257756:ℝ)*t^38+(-1240628389/5236813620:ℝ)*t^36+(112784399/349120908:ℝ)*t^34+(-177232627/513413100:ℝ)*t^32+(5494211437/18739578150:ℝ)*t^30+(-5494211437/27527794110:ℝ)*t^28+(38459480059/351744035850:ℝ)*t^26+(-45452112797/942674016078:ℝ)*t^24+(3496316369/204929133930:ℝ)*t^22+(-2958421543/614787401790:ℝ)*t^20+(8030001331/7500406301838:ℝ)*t^18+(-136510022627/737539953014070:ℝ)*t^16+(7184738033/295015981205628:ℝ)*t^14+(-3496316369/1475079906028140:ℝ)*t^12+(38459480059/234537705058474260:ℝ)*t^10+(-2024183161/265809399066270828:ℝ)*t^8+(289169023/1329046995331354140:ℝ)*t^6+(-289169023/87451292292803102412:ℝ)*t^4+(26288093/1311769384392046536180:ℝ)*t^2+(-611351/30170695841017070332140:ℝ)
noncomputable def Qdef (s:ℝ):ℝ := (1/4140:ℝ)*s^21+(-287/120060:ℝ)*s^20+(3731/340170:ℝ)*s^19+(-2622893/84702330:ℝ)*s^18+(18360251/304928388:ℝ)*s^17+(-201962761/2361700260:ℝ)*s^16+(162619366/1771275195:ℝ)*s^15+(-23231338/305392275:ℝ)*s^14+(81309683/1651380450:ℝ)*s^13+(-1057025879/42209284302:ℝ)*s^12+(1057025879/105523210755:ℝ)*s^11+(-7399181153/2356685040195:ℝ)*s^10+(10814187839/14140110241170:ℝ)*s^9+(-2020232893/14140110241170:ℝ)*s^8+(577209398/28751557490379:ℝ)*s^7+(-52526055218/25445128378985415:ℝ)*s^6+(15204910721/101780513515941660:ℝ)*s^5+(-81309683/11308945946215740:ℝ)*s^4+(569167781/2697183608172453990:ℝ)*s^3+(-29956199/9170424267786343566:ℝ)*s^2+(611351/30568080892621145220:ℝ)*s^1+(-611351/30170695841017070332140:ℝ)*s^0

theorem basis_eq (u:ℝ) : basis u = (1:ℝ)*u^44+(-946/87:ℝ)*u^42+(135751/2465:ℝ)*u^40+(-7059052/40919:ℝ)*u^38+(1240628389/3314439:ℝ)*u^36+(-17368797446/29093409:ℝ)*u^34+(1240628389/1711377:ℝ)*u^32+(-87907382992/128353275:ℝ)*u^30+(10988422874/21539745:ℝ)*u^28+(-153837920236/509773965:ℝ)*u^26+(999946481534/7034880717:ℝ)*u^24+(-363616902376/6830971131:ℝ)*u^22+(538432720826/34154855655:ℝ)*u^20+(-224840037268/61478740179:ℝ)*u^18+(273020045254/416689238991:ℝ)*u^16+(-2184160362032/24584665100469:ℝ)*u^14+(653811161003/73753995301407:ℝ)*u^12+(-76918960118/122923325502345:ℝ)*u^10+(38459480059/1302987250324857:ℝ)*u^8+(-56677128508/66452349766567707:ℝ)*u^6+(289169023/22150783255522569:ℝ)*u^4+(-578338046/7287607691066925201:ℝ)*u^2+(26288093/327942346098011634045:ℝ) := by
  unfold basis; norm_num [c, Finset.sum_range_succ]; ring

theorem ftc {G f:ℝ → ℝ} {a b:ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_one : basis 1 = 2199023255552/3281063172710606398620225 := by
  rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = 2199023255552/3281063172710606398620225 := by
  rw [basis_eq]; norm_num
theorem F_odd (t:ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t:ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = -611351/30170695841017070332140 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t:ℝ) : Rdef t = (t^2-1)^2*Qdef (t^2) := by
  unfold Rdef Qdef; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_basis_half (t:ℝ) : ∫ u in (-1:ℝ)..t, basis u/2 = F t := by
  rw [ftc (G := fun s:ℝ => (1/90:ℝ)*s^45+(-11/87:ℝ)*s^43+(3311/4930:ℝ)*s^41+(-271502/122757:ℝ)*s^39+(33530497/6628878:ℝ)*s^37+(-1240628389/145467045:ℝ)*s^35+(112784399/10268262:ℝ)*s^33+(-1417861016/128353275:ℝ)*s^31+(5494211437/624652605:ℝ)*s^29+(-76918960118/13763897055:ℝ)*s^27+(499973240767/175872017925:ℝ)*s^25+(-181808451188/157112336013:ℝ)*s^23+(38459480059/102464566965:ℝ)*s^21+(-5916843086/61478740179:ℝ)*s^19+(8030001331/416689238991:ℝ)*s^17+(-1092080181016/368769976507035:ℝ)*s^15+(50293166231/147507990602814:ℝ)*s^13+(-3496316369/122923325502345:ℝ)*s^11+(38459480059/23453770505847426:ℝ)*s^9+(-4048366322/66452349766567707:ℝ)*s^7+(289169023/221507832555225690:ℝ)*s^5+(-289169023/21862823073200775603:ℝ)*s^3+(26288093/655884692196023268090:ℝ)*s^1)
    (f := fun u => basis u/2)
    (fun u => by rw [basis_eq]; exact ((((((((((((((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/90:ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-11/87:ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (3311/4930:ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-271502/122757:ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (33530497/6628878:ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-1240628389/145467045:ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (112784399/10268262:ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-1417861016/128353275:ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (5494211437/624652605:ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-76918960118/13763897055:ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (499973240767/175872017925:ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-181808451188/157112336013:ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (38459480059/102464566965:ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-5916843086/61478740179:ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (8030001331/416689238991:ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-1092080181016/368769976507035:ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (50293166231/147507990602814:ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-3496316369/122923325502345:ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (38459480059/23453770505847426:ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-4048366322/66452349766567707:ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (289169023/221507832555225690:ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-289169023/21862823073200775603:ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (26288093/655884692196023268090:ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by simp only [basis_eq]; fun_prop)]
  unfold F; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_F (t:ℝ) : ∫ u in (-1:ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s:ℝ => (1/4140:ℝ)*s^46+(-1/348:ℝ)*s^44+(473/29580:ℝ)*s^42+(-135751/2455140:ℝ)*s^40+(1764763/13257756:ℝ)*s^38+(-1240628389/5236813620:ℝ)*s^36+(112784399/349120908:ℝ)*s^34+(-177232627/513413100:ℝ)*s^32+(5494211437/18739578150:ℝ)*s^30+(-5494211437/27527794110:ℝ)*s^28+(38459480059/351744035850:ℝ)*s^26+(-45452112797/942674016078:ℝ)*s^24+(3496316369/204929133930:ℝ)*s^22+(-2958421543/614787401790:ℝ)*s^20+(8030001331/7500406301838:ℝ)*s^18+(-136510022627/737539953014070:ℝ)*s^16+(7184738033/295015981205628:ℝ)*s^14+(-3496316369/1475079906028140:ℝ)*s^12+(38459480059/234537705058474260:ℝ)*s^10+(-2024183161/265809399066270828:ℝ)*s^8+(289169023/1329046995331354140:ℝ)*s^6+(-289169023/87451292292803102412:ℝ)*s^4+(26288093/1311769384392046536180:ℝ)*s^2+(-611351/30170695841017070332140:ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact (((((((((((((((((((((((((((hasDerivAt_id u).pow 46).const_mul (1/4140:ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-1/348:ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (473/29580:ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-135751/2455140:ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (1764763/13257756:ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-1240628389/5236813620:ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (112784399/349120908:ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-177232627/513413100:ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (5494211437/18739578150:ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-5494211437/27527794110:ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (38459480059/351744035850:ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-45452112797/942674016078:ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (3496316369/204929133930:ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-2958421543/614787401790:ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (8030001331/7500406301838:ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-136510022627/737539953014070:ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (7184738033/295015981205628:ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-3496316369/1475079906028140:ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (38459480059/234537705058474260:ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-2024183161/265809399066270828:ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (289169023/1329046995331354140:ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-289169023/87451292292803102412:ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (26288093/1311769384392046536180:ℝ))).add (hasDerivAt_const u (-611351/30170695841017070332140:ℝ))).congr_deriv (by simp only [id_eq]; ring))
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
      obtain ⟨m, hm⟩ := hodd; rw [hm]; show (-1:ℝ)^(2*(m+1)) = 1; rw [pow_mul]; norm_num
    simp [hk, h1]

set_option maxHeartbeats 0 in
theorem mono_moment_gen (n:ℕ) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 =
      ((∑ i ∈ Finset.range 45, c i/2*(if Even (n+i) then 2/((n+i:ℚ)+1) else 0) : ℚ):ℝ) := by
  have hexp : ∀ u:ℝ, u^n*basis u/2 =
      ∑ i ∈ Finset.range 45, ((c i/2:ℚ):ℝ)*u^(n+i) := by
    intro u
    calc u^n*basis u/2 = ∑ i ∈ Finset.range 45, (u^n*((c i:ℝ)*u^i))/2 := by
          unfold basis; rw [Finset.mul_sum, Finset.sum_div]
      _ = ∑ i ∈ Finset.range 45, ((c i/2:ℚ):ℝ)*u^(n+i) := by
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
theorem mono_moment_le (n:ℕ) (hn : n ≤ 43) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 = 0 := by
  rw [mono_moment_gen]
  interval_cases n <;> norm_cast <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mono_moment_44 :
    ∫ u in (-1:ℝ)..1, u^44*basis u/2
      = 4835703278458516698824704/958118423355283359226407760794599143859756335505625 := by
  rw [mono_moment_gen]
  norm_num [c, Finset.sum_range_succ]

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

theorem moment_le (p : ℕ) (hp : p ≤ 43) (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ p*basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_44 (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ 44*basis u / 2
      = 4835703278458516698824704 / 958118423355283359226407760794599143859756335505625 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 44]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_44
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end QuadragintaquattuorLegendreCapLaw
