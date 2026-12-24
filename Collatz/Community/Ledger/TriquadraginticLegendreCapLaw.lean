import Mathlib

/-!
# Triquadragintic Legendre cap law (abstract core)

Basis `B43` (a positive scalar multiple of the degree-43 Legendre
polynomial, leading coefficient 1): exact even antiderivative `F` with
`F(1) = F(-1) = 0`, exact odd second integral `R` with
`R(t) = t*(t^2-1)^2*Q(t^2)`, `R(0) = 0`,
`R(1) = R(-1) = 0`, endpoint values
`B43(1) = -B43(-1) = 549755813888/414847067813984717066925`, moment neutrality
`∫ (u-c)^p*B43 u/2 = 0` for `p ≤ 42` and every centre `c`, and
the 43rd moment `302231454903657293676544/14972533801625892608342417545673059073618819139375`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace TriquadraginticLegendreCapLaw

/-- Rational coefficients of `B43` by degree. -/
def c : ℕ → ℚ
| 1 => -762354697/109314115366003878015
| 3 => 762354697/347028937669853581
| 5 => -1524709394/7383594418507523
| 7 => 202786349402/22150783255522569
| 9 => -101393174701/434329083441619
| 11 => 1723683969917/450718860175265
| 13 => -1060728596872/24584665100469
| 15 => 2879120477224/8194888366823
| 17 => -296380049126/138896412997
| 19 => 202786349402/20492913393
| 21 => -405572698804/11384951885
| 23 => 5272445084452/52370778671
| 25 => -2636222542226/11724801195
| 27 => 202786349402/509773965
| 29 => -3995790136/7179915
| 31 => 902275192/1475325
| 33 => -112784399/216381
| 35 => 112784399/334407
| 37 => -6096454/38097
| 39 => 74046/1411
| 41 => -903/85
| 43 => 1
| _ => 0

noncomputable def basis (u:ℝ):ℝ := ∑ i ∈ Finset.range 44, (c i:ℝ)*u^i
noncomputable def F (t:ℝ):ℝ := (1/88:ℝ)*t^44+(-43/340:ℝ)*t^42+(37023/56440:ℝ)*t^40+(-160433/76194:ℝ)*t^38+(112784399/24077304:ℝ)*t^36+(-112784399/14713908:ℝ)*t^34+(112784399/11802600:ℝ)*t^32+(-998947534/107698725:ℝ)*t^30+(14484739243/2039095860:ℝ)*t^28+(-101393174701/23449602390:ℝ)*t^26+(1318111271113/628449344052:ℝ)*t^24+(-101393174701/125234470735:ℝ)*t^22+(101393174701/409858267860:ℝ)*t^20+(-148190024563/2500135433946:ℝ)*t^18+(359890059653/32779553467292:ℝ)*t^16+(-37883164174/24584665100469:ℝ)*t^14+(1723683969917/10817252644206360:ℝ)*t^12+(-101393174701/8686581668832380:ℝ)*t^10+(101393174701/177206266044180552:ℝ)*t^8+(-762354697/44301566511045138:ℝ)*t^6+(762354697/2776231501358828648:ℝ)*t^4+(-762354697/437256461464015512060:ℝ)*t^2+(17729179/9619642152208341265320:ℝ)
noncomputable def Rdef (t:ℝ):ℝ := (1/3960:ℝ)*t^45+(-1/340:ℝ)*t^43+(903/56440:ℝ)*t^41+(-12341/228582:ℝ)*t^39+(3048227/24077304:ℝ)*t^37+(-16112057/73569540:ℝ)*t^35+(112784399/389485800:ℝ)*t^33+(-32224114/107698725:ℝ)*t^31+(499473767/2039095860:ℝ)*t^29+(-101393174701/633139264530:ℝ)*t^27+(1318111271113/15711233601300:ℝ)*t^25+(-101393174701/2880392826905:ℝ)*t^23+(14484739243/1229574803580:ℝ)*t^21+(-7799474977/2500135433946:ℝ)*t^19+(21170003509/32779553467292:ℝ)*t^17+(-37883164174/368769976507035:ℝ)*t^15+(132591074609/10817252644206360:ℝ)*t^13+(-101393174701/95552398357156180:ℝ)*t^11+(101393174701/1594856394397624968:ℝ)*t^9+(-762354697/310110965577315966:ℝ)*t^7+(762354697/13881157506794143240:ℝ)*t^5+(-762354697/1311769384392046536180:ℝ)*t^3+(17729179/9619642152208341265320:ℝ)*t^1
noncomputable def Qdef (s:ℝ):ℝ := (1/3960:ℝ)*s^20+(-41/16830:ℝ)*s^19+(10127/931260:ℝ)*s^18+(-374699/12572010:ℝ)*s^17+(2622893/46738296:ℝ)*s^16+(-749398/9737145:ℝ)*s^15+(11615669/146057175:ℝ)*s^14+(-673708802/10662173775:ℝ)*s^13+(4379107213/112150272300:ℝ)*s^12+(-4379107213/232151063661:ℝ)*s^11+(4379107213/614787401790:ℝ)*s^10+(-2357980807/1127110236615:ℝ)*s^9+(6400233619/13525322839380:ℝ)*s^8+(-16739072542/206261173300545:ℝ)*s^7+(8369536271/811293948315477:ℝ)*s^6+(-11453049634/12169409224732155:ℝ)*s^5+(5726524817/97355273797857240:ℝ)*s^4+(-336854401/143328597535734270:ℝ)*s^3+(2357980807/43858550845934686620:ℝ)*s^2+(-17729179/30700985592154280634:ℝ)*s^1+(17729179/9619642152208341265320:ℝ)*s^0

set_option maxRecDepth 10000 in
theorem basis_eq (u:ℝ) : basis u = (1:ℝ)*u^43+(-903/85:ℝ)*u^41+(74046/1411:ℝ)*u^39+(-6096454/38097:ℝ)*u^37+(112784399/334407:ℝ)*u^35+(-112784399/216381:ℝ)*u^33+(902275192/1475325:ℝ)*u^31+(-3995790136/7179915:ℝ)*u^29+(202786349402/509773965:ℝ)*u^27+(-2636222542226/11724801195:ℝ)*u^25+(5272445084452/52370778671:ℝ)*u^23+(-405572698804/11384951885:ℝ)*u^21+(202786349402/20492913393:ℝ)*u^19+(-296380049126/138896412997:ℝ)*u^17+(2879120477224/8194888366823:ℝ)*u^15+(-1060728596872/24584665100469:ℝ)*u^13+(1723683969917/450718860175265:ℝ)*u^11+(-101393174701/434329083441619:ℝ)*u^9+(202786349402/22150783255522569:ℝ)*u^7+(-1524709394/7383594418507523:ℝ)*u^5+(762354697/347028937669853581:ℝ)*u^3+(-762354697/109314115366003878015:ℝ)*u^1 := by
  unfold basis; norm_num [c, Finset.sum_range_succ]; ring

theorem ftc {G f:ℝ → ℝ} {a b:ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_one : basis 1 = 549755813888/414847067813984717066925 := by
  rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = -549755813888/414847067813984717066925 := by
  rw [basis_eq]; norm_num
theorem F_even (t:ℝ) : F (-t) = F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_odd (t:ℝ) : Rdef (-t) = -Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 0 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t:ℝ) : Rdef t = t*(t^2-1)^2*Qdef (t^2) := by
  unfold Rdef Qdef; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_basis_half (t:ℝ) : ∫ u in (-1:ℝ)..t, basis u/2 = F t := by
  rw [ftc (G := fun s:ℝ => (1/88:ℝ)*s^44+(-43/340:ℝ)*s^42+(37023/56440:ℝ)*s^40+(-160433/76194:ℝ)*s^38+(112784399/24077304:ℝ)*s^36+(-112784399/14713908:ℝ)*s^34+(112784399/11802600:ℝ)*s^32+(-998947534/107698725:ℝ)*s^30+(14484739243/2039095860:ℝ)*s^28+(-101393174701/23449602390:ℝ)*s^26+(1318111271113/628449344052:ℝ)*s^24+(-101393174701/125234470735:ℝ)*s^22+(101393174701/409858267860:ℝ)*s^20+(-148190024563/2500135433946:ℝ)*s^18+(359890059653/32779553467292:ℝ)*s^16+(-37883164174/24584665100469:ℝ)*s^14+(1723683969917/10817252644206360:ℝ)*s^12+(-101393174701/8686581668832380:ℝ)*s^10+(101393174701/177206266044180552:ℝ)*s^8+(-762354697/44301566511045138:ℝ)*s^6+(762354697/2776231501358828648:ℝ)*s^4+(-762354697/437256461464015512060:ℝ)*s^2+(17729179/9619642152208341265320:ℝ))
    (f := fun u => basis u/2)
    (fun u => by rw [basis_eq]; exact ((((((((((((((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/88:ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-43/340:ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (37023/56440:ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-160433/76194:ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (112784399/24077304:ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-112784399/14713908:ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (112784399/11802600:ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-998947534/107698725:ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (14484739243/2039095860:ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-101393174701/23449602390:ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1318111271113/628449344052:ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-101393174701/125234470735:ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (101393174701/409858267860:ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-148190024563/2500135433946:ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (359890059653/32779553467292:ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-37883164174/24584665100469:ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1723683969917/10817252644206360:ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-101393174701/8686581668832380:ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (101393174701/177206266044180552:ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-762354697/44301566511045138:ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (762354697/2776231501358828648:ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-762354697/437256461464015512060:ℝ))).add (hasDerivAt_const u (17729179/9619642152208341265320:ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by simp only [basis_eq]; fun_prop)]
  unfold F; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_F (t:ℝ) : ∫ u in (-1:ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s:ℝ => (1/3960:ℝ)*s^45+(-1/340:ℝ)*s^43+(903/56440:ℝ)*s^41+(-12341/228582:ℝ)*s^39+(3048227/24077304:ℝ)*s^37+(-16112057/73569540:ℝ)*s^35+(112784399/389485800:ℝ)*s^33+(-32224114/107698725:ℝ)*s^31+(499473767/2039095860:ℝ)*s^29+(-101393174701/633139264530:ℝ)*s^27+(1318111271113/15711233601300:ℝ)*s^25+(-101393174701/2880392826905:ℝ)*s^23+(14484739243/1229574803580:ℝ)*s^21+(-7799474977/2500135433946:ℝ)*s^19+(21170003509/32779553467292:ℝ)*s^17+(-37883164174/368769976507035:ℝ)*s^15+(132591074609/10817252644206360:ℝ)*s^13+(-101393174701/95552398357156180:ℝ)*s^11+(101393174701/1594856394397624968:ℝ)*s^9+(-762354697/310110965577315966:ℝ)*s^7+(762354697/13881157506794143240:ℝ)*s^5+(-762354697/1311769384392046536180:ℝ)*s^3+(17729179/9619642152208341265320:ℝ)*s^1)
    (f := fun u => F u)
    (fun u => by unfold F; exact ((((((((((((((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/3960:ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-1/340:ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (903/56440:ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-12341/228582:ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (3048227/24077304:ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-16112057/73569540:ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (112784399/389485800:ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-32224114/107698725:ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (499473767/2039095860:ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-101393174701/633139264530:ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (1318111271113/15711233601300:ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-101393174701/2880392826905:ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (14484739243/1229574803580:ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-7799474977/2500135433946:ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (21170003509/32779553467292:ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-37883164174/368769976507035:ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (132591074609/10817252644206360:ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-101393174701/95552398357156180:ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (101393174701/1594856394397624968:ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-762354697/310110965577315966:ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (762354697/13881157506794143240:ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-762354697/1311769384392046536180:ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (17729179/9619642152208341265320:ℝ))).congr_deriv (by simp only [id_eq]; ring))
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
      ((∑ i ∈ Finset.range 44, c i/2*(if Even (n+i) then 2/((n+i:ℚ)+1) else 0) : ℚ):ℝ) := by
  have hexp : ∀ u:ℝ, u^n*basis u/2 =
      ∑ i ∈ Finset.range 44, ((c i/2:ℚ):ℝ)*u^(n+i) := by
    intro u
    calc u^n*basis u/2 = ∑ i ∈ Finset.range 44, (u^n*((c i:ℝ)*u^i))/2 := by
          unfold basis; rw [Finset.mul_sum, Finset.sum_div]
      _ = ∑ i ∈ Finset.range 44, ((c i/2:ℚ):ℝ)*u^(n+i) := by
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
theorem mono_moment_le (n:ℕ) (hn : n ≤ 42) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 = 0 := by
  rw [mono_moment_gen]
  interval_cases n <;> norm_num [c, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem mono_moment_43 :
    ∫ u in (-1:ℝ)..1, u^43*basis u/2
      = 302231454903657293676544/14972533801625892608342417545673059073618819139375 := by
  rw [mono_moment_gen]; norm_num [c, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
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

theorem moment_le (p : ℕ) (hp : p ≤ 42) (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ p*basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_43 (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ 43*basis u / 2
      = 302231454903657293676544 / 14972533801625892608342417545673059073618819139375 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 43]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_43
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end TriquadraginticLegendreCapLaw
