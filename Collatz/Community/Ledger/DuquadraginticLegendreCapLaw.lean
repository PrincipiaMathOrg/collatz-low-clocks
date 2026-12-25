import Mathlib

/-!
# Duquadragintic Legendre cap law (abstract core)

Basis `B42` (a positive scalar multiple of the degree-42 Legendre
polynomial, leading coefficient 1): exact odd antiderivative `F` with
`F(1) = F(-1) = 0`, exact even second integral `R` with
`R(t) = (t^2-1)^2*Q(t^2)`, `R(0) = 432419/4866407206411278522456`,
`R(1) = R(-1) = 0`, endpoint values
`B42(1) = B42(-1) = 549755813888/209863810776486386280915`, moment neutrality
`∫ (u-c)^p*B42 u/2 = 0` for `p ≤ 41` and every centre `c`, and
the 42nd moment `302231454903657293676544/3743639621258455095716718058411019097649925164125`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace DuquadraginticLegendreCapLaw

/-- Rational coefficients of `B42` by degree. -/
def c : ℕ → ℚ
| 0 => -17729179/55300081891037255937
| 2 => 17729179/61240400765268279
| 4 => -886458950/20413466921756093
| 6 => 3368544010/1302987250324857
| 8 => -35369712105/434329083441619
| 10 => 681456453223/434329083441619
| 12 => -5451651625784/270431316105159
| 14 => 1497706490600/8194888366823
| 16 => -9959748162490/8194888366823
| 18 => 7616278006610/1250067716973
| 20 => -160342694876/6830971131
| 22 => 160342694876/2276990377
| 24 => -26055687917350/157112336013
| 26 => 240514042314/781653413
| 28 => -45812198536/101954793
| 30 => 11058116888/21539745
| 32 => -44589181/98355
| 34 => 65572325/216381
| 36 => -26228930/177039
| 38 => 37310/747
| 40 => -861/83
| 42 => 1
| _ => 0

noncomputable def basis (u:ℝ):ℝ := ∑ i ∈ Finset.range 43, (c i:ℝ)*u^i
noncomputable def F (t:ℝ):ℝ := (1/86:ℝ)*t^43+(-21/166:ℝ)*t^41+(1435/2241:ℝ)*t^39+(-354445/177039:ℝ)*t^37+(1873495/432762:ℝ)*t^35+(-44589181/6491430:ℝ)*t^33+(178356724/21539745:ℝ)*t^31+(-789865492/101954793:ℝ)*t^29+(40085673719/7034880717:ℝ)*t^27+(-521113758347/157112336013:ℝ)*t^25+(80171347438/52370778671:ℝ)*t^23+(-11453049634/20492913393:ℝ)*t^21+(200428368595/1250067716973:ℝ)*t^19+(-292933769485/8194888366823:ℝ)*t^17+(149770649060/24584665100469:ℝ)*t^15+(-209678908684/270431316105159:ℝ)*t^13+(681456453223/9555239835715618:ℝ)*t^11+(-11789904035/2605974500649714:ℝ)*t^9+(1684272005/9120910752273999:ℝ)*t^7+(-88645895/20413466921756093:ℝ)*t^5+(17729179/367442404591609674:ℝ)*t^3+(-17729179/110600163782074511874:ℝ)*t^1
noncomputable def Rdef (t:ℝ):ℝ := (1/3784:ℝ)*t^44+(-1/332:ℝ)*t^42+(287/17928:ℝ)*t^40+(-18655/354078:ℝ)*t^38+(1873495/15579432:ℝ)*t^36+(-2622893/12982860:ℝ)*t^34+(44589181/172317960:ℝ)*t^32+(-394932746/1529321895:ℝ)*t^30+(5726524817/28139522868:ℝ)*t^28+(-40085673719/314224672026:ℝ)*t^26+(40085673719/628449344052:ℝ)*t^24+(-5726524817/225422047323:ℝ)*t^22+(40085673719/5000270867892:ℝ)*t^20+(-292933769485/147507990602814:ℝ)*t^18+(37442662265/98338660401876:ℝ)*t^16+(-14977064906/270431316105159:ℝ)*t^14+(681456453223/114662878028587416:ℝ)*t^12+(-2357980807/5211949001299428:ℝ)*t^10+(1684272005/72967286018191992:ℝ)*t^8+(-88645895/122480801530536558:ℝ)*t^6+(17729179/1469769618366438696:ℝ)*t^4+(-17729179/221200327564149023748:ℝ)*t^2+(432419/4866407206411278522456:ℝ)
noncomputable def Qdef (s:ℝ):ℝ := (1/3784:ℝ)*s^20+(-195/78518:ℝ)*s^19+(45695/4239972:ℝ)*s^18+(-1599325/55826298:ℝ)*s^17+(3884075/74435064:ℝ)*s^16+(-9632506/139565745:ℝ)*s^15+(139671337/2037659877:ℝ)*s^14+(-838028022/16074872363:ℝ)*s^13+(45393184525/1478888257396:ℝ)*s^12+(-45393184525/3231049344963:ℝ)*s^11+(977699359/195821172422:ℝ)*s^10+(-13268777015/9693148034889:ℝ)*s^9+(225569209255/788376040170972:ℝ)*s^8+(-173514776350/3876182197507279:ℝ)*s^7+(59360318225/11628546592521837:ℝ)*s^6+(-4748825458/11628546592521837:ℝ)*s^5+(35616190935/1643501251743086296:ℝ)*s^4+(-287558635/410875312935771574:ℝ)*s^3+(205399025/17256763143302406108:ℝ)*s^2+(-10810475/135177977955868847846:ℝ)*s^1+(432419/4866407206411278522456:ℝ)*s^0

set_option maxRecDepth 10000 in
theorem basis_eq (u:ℝ) : basis u = (1:ℝ)*u^42+(-861/83:ℝ)*u^40+(37310/747:ℝ)*u^38+(-26228930/177039:ℝ)*u^36+(65572325/216381:ℝ)*u^34+(-44589181/98355:ℝ)*u^32+(11058116888/21539745:ℝ)*u^30+(-45812198536/101954793:ℝ)*u^28+(240514042314/781653413:ℝ)*u^26+(-26055687917350/157112336013:ℝ)*u^24+(160342694876/2276990377:ℝ)*u^22+(-160342694876/6830971131:ℝ)*u^20+(7616278006610/1250067716973:ℝ)*u^18+(-9959748162490/8194888366823:ℝ)*u^16+(1497706490600/8194888366823:ℝ)*u^14+(-5451651625784/270431316105159:ℝ)*u^12+(681456453223/434329083441619:ℝ)*u^10+(-35369712105/434329083441619:ℝ)*u^8+(3368544010/1302987250324857:ℝ)*u^6+(-886458950/20413466921756093:ℝ)*u^4+(17729179/61240400765268279:ℝ)*u^2+(-17729179/55300081891037255937:ℝ) := by
  unfold basis; norm_num [c, Finset.sum_range_succ]; ring

theorem ftc {G f:ℝ → ℝ} {a b:ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_one : basis 1 = 549755813888/209863810776486386280915 := by
  rw [basis_eq]; norm_num
theorem basis_neg_one : basis (-1) = 549755813888/209863810776486386280915 := by
  rw [basis_eq]; norm_num
theorem F_odd (t:ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t:ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 432419/4866407206411278522456 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t:ℝ) : Rdef t = (t^2-1)^2*Qdef (t^2) := by
  unfold Rdef Qdef; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_basis_half (t:ℝ) : ∫ u in (-1:ℝ)..t, basis u/2 = F t := by
  rw [ftc (G := fun s:ℝ => (1/86:ℝ)*s^43+(-21/166:ℝ)*s^41+(1435/2241:ℝ)*s^39+(-354445/177039:ℝ)*s^37+(1873495/432762:ℝ)*s^35+(-44589181/6491430:ℝ)*s^33+(178356724/21539745:ℝ)*s^31+(-789865492/101954793:ℝ)*s^29+(40085673719/7034880717:ℝ)*s^27+(-521113758347/157112336013:ℝ)*s^25+(80171347438/52370778671:ℝ)*s^23+(-11453049634/20492913393:ℝ)*s^21+(200428368595/1250067716973:ℝ)*s^19+(-292933769485/8194888366823:ℝ)*s^17+(149770649060/24584665100469:ℝ)*s^15+(-209678908684/270431316105159:ℝ)*s^13+(681456453223/9555239835715618:ℝ)*s^11+(-11789904035/2605974500649714:ℝ)*s^9+(1684272005/9120910752273999:ℝ)*s^7+(-88645895/20413466921756093:ℝ)*s^5+(17729179/367442404591609674:ℝ)*s^3+(-17729179/110600163782074511874:ℝ)*s^1)
    (f := fun u => basis u/2)
    (fun u => by rw [basis_eq]; exact (((((((((((((((((((((((((hasDerivAt_id u).pow 43).const_mul (1/86:ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-21/166:ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (1435/2241:ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-354445/177039:ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (1873495/432762:ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-44589181/6491430:ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (178356724/21539745:ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-789865492/101954793:ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (40085673719/7034880717:ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-521113758347/157112336013:ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (80171347438/52370778671:ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-11453049634/20492913393:ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (200428368595/1250067716973:ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-292933769485/8194888366823:ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (149770649060/24584665100469:ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-209678908684/270431316105159:ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (681456453223/9555239835715618:ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-11789904035/2605974500649714:ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (1684272005/9120910752273999:ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-88645895/20413466921756093:ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (17729179/367442404591609674:ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-17729179/110600163782074511874:ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by simp only [basis_eq]; fun_prop)]
  unfold F; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem integral_F (t:ℝ) : ∫ u in (-1:ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s:ℝ => (1/3784:ℝ)*s^44+(-1/332:ℝ)*s^42+(287/17928:ℝ)*s^40+(-18655/354078:ℝ)*s^38+(1873495/15579432:ℝ)*s^36+(-2622893/12982860:ℝ)*s^34+(44589181/172317960:ℝ)*s^32+(-394932746/1529321895:ℝ)*s^30+(5726524817/28139522868:ℝ)*s^28+(-40085673719/314224672026:ℝ)*s^26+(40085673719/628449344052:ℝ)*s^24+(-5726524817/225422047323:ℝ)*s^22+(40085673719/5000270867892:ℝ)*s^20+(-292933769485/147507990602814:ℝ)*s^18+(37442662265/98338660401876:ℝ)*s^16+(-14977064906/270431316105159:ℝ)*s^14+(681456453223/114662878028587416:ℝ)*s^12+(-2357980807/5211949001299428:ℝ)*s^10+(1684272005/72967286018191992:ℝ)*s^8+(-88645895/122480801530536558:ℝ)*s^6+(17729179/1469769618366438696:ℝ)*s^4+(-17729179/221200327564149023748:ℝ)*s^2+(432419/4866407206411278522456:ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact ((((((((((((((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/3784:ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-1/332:ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (287/17928:ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-18655/354078:ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (1873495/15579432:ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-2622893/12982860:ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (44589181/172317960:ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-394932746/1529321895:ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (5726524817/28139522868:ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-40085673719/314224672026:ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (40085673719/628449344052:ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-5726524817/225422047323:ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (40085673719/5000270867892:ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-292933769485/147507990602814:ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (37442662265/98338660401876:ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-14977064906/270431316105159:ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (681456453223/114662878028587416:ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-2357980807/5211949001299428:ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1684272005/72967286018191992:ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-88645895/122480801530536558:ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (17729179/1469769618366438696:ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-17729179/221200327564149023748:ℝ))).add (hasDerivAt_const u (432419/4866407206411278522456:ℝ))).congr_deriv (by simp only [id_eq]; ring))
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
      ((∑ i ∈ Finset.range 43, c i/2*(if Even (n+i) then 2/((n+i:ℚ)+1) else 0) : ℚ):ℝ) := by
  have hexp : ∀ u:ℝ, u^n*basis u/2 =
      ∑ i ∈ Finset.range 43, ((c i/2:ℚ):ℝ)*u^(n+i) := by
    intro u
    calc u^n*basis u/2 = ∑ i ∈ Finset.range 43, (u^n*((c i:ℝ)*u^i))/2 := by
          unfold basis; rw [Finset.mul_sum, Finset.sum_div]
      _ = ∑ i ∈ Finset.range 43, ((c i/2:ℚ):ℝ)*u^(n+i) := by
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
theorem mono_moment_le (n:ℕ) (hn : n ≤ 41) :
    ∫ u in (-1:ℝ)..1, u^n*basis u/2 = 0 := by
  rw [mono_moment_gen]
  interval_cases n <;> norm_num [c, Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem mono_moment_42 :
    ∫ u in (-1:ℝ)..1, u^42*basis u/2
      = 302231454903657293676544/3743639621258455095716718058411019097649925164125 := by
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

theorem moment_le (p : ℕ) (hp : p ≤ 41) (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ p*basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_42 (c:ℝ) :
    ∫ u in (-1:ℝ)..1, (u - c) ^ 42*basis u / 2
      = 302231454903657293676544 / 3743639621258455095716718058411019097649925164125 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 42]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_42
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end DuquadraginticLegendreCapLaw
