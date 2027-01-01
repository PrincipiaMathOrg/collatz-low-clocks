import Mathlib

/-!
Hendecic Legendre cap law (thinking-g): exact `F`, `R`, ten-region sign,
and moments through `p = 12` for
`B11(u) = u^11 - 55u^9/21 + 330u^7/133 - 330u^5/323 + 55u^3/323 - 33u/4199`.
Abstract polynomial package only; Gamma/persistence not claimed.
-/

namespace HendecicLegendreCap

open intervalIntegral

noncomputable def B11 (u : ℝ) : ℝ :=
  u^11 - 55*u^9/21 + 330*u^7/133 - 330*u^5/323 + 55*u^3/323 - 33*u/4199

noncomputable def F (t : ℝ) : ℝ :=
  1/33592 - 33*t^2/16796 + 55*t^4/2584 - 55*t^6/646 + 165*t^8/1064
    - 11*t^10/84 + t^12/24

noncomputable def R (t : ℝ) : ℝ :=
  t/33592 - 11*t^3/16796 + 11*t^5/2584 - 55*t^7/4522 + 55*t^9/3192
    - t^11/84 + t^13/312

/-- Quartic factor of `R`, in `y = t^2`. -/
noncomputable def Q (y : ℝ) : ℝ :=
  y^4/312 - y^3/182 + 3*y^2/988 - 5*y/8398 + 1/33592

theorem R_factor (t : ℝ) : R t = t * (t^2 - 1)^2 * Q (t^2) := by
  unfold R Q; ring

theorem Q_eq (y : ℝ) :
    Q y = (2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21) / 705432 := by
  unfold Q; ring

theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem R_odd (t : ℝ) : R (-t) = -R t := by unfold R; ring
theorem F_one : F 1 = 0 := by norm_num [F]
theorem F_neg_one : F (-1) = 0 := by norm_num [F]
theorem R_zero : R 0 = 0 := by norm_num [R]
theorem R_one : R 1 = 0 := by norm_num [R]
theorem R_neg_one : R (-1) = 0 := by norm_num [R]

theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (B11 t / 2) t := by
  have h := ((((((hasDerivAt_const t (1/33592 : ℝ)).sub
    ((hasDerivAt_pow 2 t).const_mul (33/16796 : ℝ))).add
    ((hasDerivAt_pow 4 t).const_mul (55/2584 : ℝ))).sub
    ((hasDerivAt_pow 6 t).const_mul (55/646 : ℝ))).add
    ((hasDerivAt_pow 8 t).const_mul (165/1064 : ℝ))).sub
    ((hasDerivAt_pow 10 t).const_mul (11/84 : ℝ))) |>.add
    ((hasDerivAt_pow 12 t).const_mul (1/24 : ℝ))
  convert h using 1
  · ext x
    unfold F
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · unfold B11
    ring

theorem hasDerivAt_R (t : ℝ) : HasDerivAt R (F t) t := by
  have h := ((((((((hasDerivAt_pow 1 t).const_mul (1/33592 : ℝ)).sub ((hasDerivAt_pow 3 t).const_mul (11/16796 : ℝ))).add ((hasDerivAt_pow 5 t).const_mul (11/2584 : ℝ))).sub ((hasDerivAt_pow 7 t).const_mul (55/4522 : ℝ))).add ((hasDerivAt_pow 9 t).const_mul (55/3192 : ℝ))).sub ((hasDerivAt_pow 11 t).const_mul (1/84 : ℝ))).add ((hasDerivAt_pow 13 t).const_mul (1/312 : ℝ)))
  convert h using 1
  · ext x
    unfold R
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · unfold F
    ring

theorem continuous_B11 : Continuous B11 := by
  unfold B11
  fun_prop

theorem continuous_F : Continuous F := by
  unfold F
  fun_prop

theorem integral_B11_half (t : ℝ) :
    ∫ u in (-1)..t, B11 u / 2 = F t := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_F x)
    ((continuous_B11.div_const 2).intervalIntegrable (-1) t)
  rw [h, F_neg_one, sub_zero]

theorem integral_F (t : ℝ) :
    ∫ u in (-1)..t, F u = R t := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_R x)
    (continuous_F.intervalIntegrable (-1) t)
  rw [h, R_neg_one, sub_zero]

theorem Q_sign_0 {y : ℝ} (ha : 0 < y) (hb : y < 29241/390625) :
    0 < Q y := by
  have hid : 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 =
      (162981450557708740234375/243695566603946187) * (y - 0)^0 * (29241/390625 - y)^4 + (407919883728027343750000/243695566603946187) * (y - 0)^1 * (29241/390625 - y)^3 + (113008402790527343750000/81231855534648729) * (y - 0)^2 * (29241/390625 - y)^2 + (93598315376822800000000/243695566603946187) * (y - 0)^3 * (29241/390625 - y)^1 + (62535851650894594432/243695566603946187) * (y - 0)^4 * (29241/390625 - y)^0 := by ring
  have h0 : (0:ℝ) < (162981450557708740234375/243695566603946187) * (y - 0)^0 * (29241/390625 - y)^4 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 0)) (pow_pos (by linarith) 4)
  have h1 : (0:ℝ) < (407919883728027343750000/243695566603946187) * (y - 0)^1 * (29241/390625 - y)^3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 1)) (pow_pos (by linarith) 3)
  have h2 : (0:ℝ) < (113008402790527343750000/81231855534648729) * (y - 0)^2 * (29241/390625 - y)^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 2)
  have h3 : (0:ℝ) < (93598315376822800000000/243695566603946187) * (y - 0)^3 * (29241/390625 - y)^1 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (pow_pos (by linarith) 1)
  have h4 : (0:ℝ) < (62535851650894594432/243695566603946187) * (y - 0)^4 * (29241/390625 - y)^0 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 0)
  rw [Q_eq]
  have hN : (0:ℝ) < 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 := by
    linarith [hid ▸ add_pos (add_pos (add_pos (add_pos h0 h1) h2) h3) h4]
  exact div_pos hN (by norm_num)

theorem Q_sign_1 {y : ℝ} (ha : 7491169/100000000 < y) (hb : y < 277729/1000000) :
    Q y < 0 := by
  have hid : -(2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21) =
      (73215401415361110765902203819/169207680887503749568857162321) * (y - 7491169/100000000)^0 * (277729/1000000 - y)^4 + (3256117206368044813571089250551600/169207680887503749568857162321) * (y - 7491169/100000000)^1 * (277729/1000000 - y)^3 + (1408938690217881006813818066780000/56402560295834583189619054107) * (y - 7491169/100000000)^2 * (277729/1000000 - y)^2 + (1354036658599295586864762796000000/169207680887503749568857162321) * (y - 7491169/100000000)^3 * (277729/1000000 - y)^1 + (686012425636041108445900000000/169207680887503749568857162321) * (y - 7491169/100000000)^4 * (277729/1000000 - y)^0 := by ring
  have h0 : (0:ℝ) < (73215401415361110765902203819/169207680887503749568857162321) * (y - 7491169/100000000)^0 * (277729/1000000 - y)^4 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 0)) (pow_pos (by linarith) 4)
  have h1 : (0:ℝ) < (3256117206368044813571089250551600/169207680887503749568857162321) * (y - 7491169/100000000)^1 * (277729/1000000 - y)^3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 1)) (pow_pos (by linarith) 3)
  have h2 : (0:ℝ) < (1408938690217881006813818066780000/56402560295834583189619054107) * (y - 7491169/100000000)^2 * (277729/1000000 - y)^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 2)
  have h3 : (0:ℝ) < (1354036658599295586864762796000000/169207680887503749568857162321) * (y - 7491169/100000000)^3 * (277729/1000000 - y)^1 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (pow_pos (by linarith) 1)
  have h4 : (0:ℝ) < (686012425636041108445900000000/169207680887503749568857162321) * (y - 7491169/100000000)^4 * (277729/1000000 - y)^0 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 0)
  rw [Q_eq]
  have hN : 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 < 0 := by linarith [hid ▸ add_pos (add_pos (add_pos (add_pos h0 h1) h2) h3) h4]
  linarith

theorem Q_sign_2 {y : ℝ} (ha : 27783441/100000000 < y) (hb : y < 13741849/25000000) :
    0 < Q y := by
  have hid : 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 =
      (16247517784735313862614707221/546072832217457419121836100625) * (y - 27783441/100000000)^0 * (13741849/25000000 - y)^4 + (1810989416132925452064000620900304/546072832217457419121836100625) * (y - 27783441/100000000)^1 * (13741849/25000000 - y)^3 + (5126403254239477930972318980320736/546072832217457419121836100625) * (y - 27783441/100000000)^2 * (13741849/25000000 - y)^2 + (2081367576992290716146063751154944/546072832217457419121836100625) * (y - 27783441/100000000)^3 * (13741849/25000000 - y)^1 + (608165011624726558354200540416/546072832217457419121836100625) * (y - 27783441/100000000)^4 * (13741849/25000000 - y)^0 := by ring
  have h0 : (0:ℝ) < (16247517784735313862614707221/546072832217457419121836100625) * (y - 27783441/100000000)^0 * (13741849/25000000 - y)^4 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 0)) (pow_pos (by linarith) 4)
  have h1 : (0:ℝ) < (1810989416132925452064000620900304/546072832217457419121836100625) * (y - 27783441/100000000)^1 * (13741849/25000000 - y)^3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 1)) (pow_pos (by linarith) 3)
  have h2 : (0:ℝ) < (5126403254239477930972318980320736/546072832217457419121836100625) * (y - 27783441/100000000)^2 * (13741849/25000000 - y)^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 2)
  have h3 : (0:ℝ) < (2081367576992290716146063751154944/546072832217457419121836100625) * (y - 27783441/100000000)^3 * (13741849/25000000 - y)^1 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (pow_pos (by linarith) 1)
  have h4 : (0:ℝ) < (608165011624726558354200540416/546072832217457419121836100625) * (y - 27783441/100000000)^4 * (13741849/25000000 - y)^0 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 0)
  rw [Q_eq]
  have hN : (0:ℝ) < 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 := by
    linarith [hid ▸ add_pos (add_pos (add_pos (add_pos h0 h1) h2) h3) h4]
  exact div_pos hN (by norm_num)

theorem Q_sign_3 {y : ℝ} (ha : 2199289/4000000 < y) (hb : y < 81162081/100000000) :
    Q y < 0 := by
  have hid : -(2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21) =
      (526236809718902889555429296875/469752406564967036146585501696) * (y - 2199289/4000000)^0 * (81162081/100000000 - y)^4 + (501354624390731542632918762046875/117438101641241759036646375424) * (y - 2199289/4000000)^1 * (81162081/100000000 - y)^3 + (3521513589840954826041663183110625/234876203282483518073292750848) * (y - 2199289/4000000)^2 * (81162081/100000000 - y)^2 + (1526064412269397633517023170145275/117438101641241759036646375424) * (y - 2199289/4000000)^3 * (81162081/100000000 - y)^1 + (4012538905497680899456113915819/469752406564967036146585501696) * (y - 2199289/4000000)^4 * (81162081/100000000 - y)^0 := by ring
  have h0 : (0:ℝ) < (526236809718902889555429296875/469752406564967036146585501696) * (y - 2199289/4000000)^0 * (81162081/100000000 - y)^4 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 0)) (pow_pos (by linarith) 4)
  have h1 : (0:ℝ) < (501354624390731542632918762046875/117438101641241759036646375424) * (y - 2199289/4000000)^1 * (81162081/100000000 - y)^3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 1)) (pow_pos (by linarith) 3)
  have h2 : (0:ℝ) < (3521513589840954826041663183110625/234876203282483518073292750848) * (y - 2199289/4000000)^2 * (81162081/100000000 - y)^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 2)
  have h3 : (0:ℝ) < (1526064412269397633517023170145275/117438101641241759036646375424) * (y - 2199289/4000000)^3 * (81162081/100000000 - y)^1 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (pow_pos (by linarith) 1)
  have h4 : (0:ℝ) < (4012538905497680899456113915819/469752406564967036146585501696) * (y - 2199289/4000000)^4 * (81162081/100000000 - y)^0 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 0)
  rw [Q_eq]
  have hN : 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 < 0 := by linarith [hid ▸ add_pos (add_pos (add_pos (add_pos h0 h1) h2) h3) h4]
  linarith

theorem Q_sign_4 {y : ℝ} (ha : 811801/1000000 < y) (hb : y < 1) :
    0 < Q y := by
  have hid : 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 =
      (1831653590807083761461/1254495898786242687201) * (y - 811801/1000000)^0 * (1 - y)^4 + (43884939918515112368000000/1254495898786242687201) * (y - 811801/1000000)^1 * (1 - y)^3 + (63274934497360000000000000/418165299595414229067) * (y - 811801/1000000)^2 * (1 - y)^2 + (271105280000000000000000000/1254495898786242687201) * (y - 811801/1000000)^3 * (1 - y)^1 + (128000000000000000000000000/1254495898786242687201) * (y - 811801/1000000)^4 * (1 - y)^0 := by ring
  have h0 : (0:ℝ) < (1831653590807083761461/1254495898786242687201) * (y - 811801/1000000)^0 * (1 - y)^4 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 0)) (pow_pos (by linarith) 4)
  have h1 : (0:ℝ) < (43884939918515112368000000/1254495898786242687201) * (y - 811801/1000000)^1 * (1 - y)^3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 1)) (pow_pos (by linarith) 3)
  have h2 : (0:ℝ) < (63274934497360000000000000/418165299595414229067) * (y - 811801/1000000)^2 * (1 - y)^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 2)
  have h3 : (0:ℝ) < (271105280000000000000000000/1254495898786242687201) * (y - 811801/1000000)^3 * (1 - y)^1 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (pow_pos (by linarith) 1)
  have h4 : (0:ℝ) < (128000000000000000000000000/1254495898786242687201) * (y - 811801/1000000)^4 * (1 - y)^0 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 0)
  rw [Q_eq]
  have hN : (0:ℝ) < 2261*y^4 - 3876*y^3 + 2142*y^2 - 420*y + 21 := by
    linarith [hid ▸ add_pos (add_pos (add_pos (add_pos h0 h1) h2) h3) h4]
  exact div_pos hN (by norm_num)

theorem R_sign_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t < 2736/10000 → 0 < R t) ∧
    (2737/10000 < t → t < 5270/10000 → R t < 0) ∧
    (5271/10000 < t → t < 7414/10000 → 0 < R t) ∧
    (7415/10000 < t → t < 9009/10000 → R t < 0) ∧
    (9010/10000 < t → 0 < R t) := by
  have hsq : (0:ℝ) < (t^2 - 1)^2 :=
    sq_pos_of_ne_zero (ne_of_lt (by nlinarith))
  have key : ∀ {y : ℝ}, (0 < Q y → 0 < t * (t^2 - 1)^2 * Q y) ∧
      (Q y < 0 → t * (t^2 - 1)^2 * Q y < 0) := by
    intro y
    constructor
    · intro h; exact mul_pos (mul_pos ht0 hsq) h
    · intro h
      exact mul_neg_of_pos_of_neg (mul_pos ht0 hsq) h
  rw [R_factor]
  refine ⟨fun h => key.1 (Q_sign_0 (by nlinarith [mul_pos ht0 ht0]) (by nlinarith)),
    fun h1 h2 => key.2 (Q_sign_1 (by nlinarith) (by nlinarith)),
    fun h1 h2 => key.1 (Q_sign_2 (by nlinarith) (by nlinarith)),
    fun h1 h2 => key.2 (Q_sign_3 (by nlinarith) (by nlinarith)),
    fun h => key.1 (Q_sign_4 (by nlinarith) (by nlinarith))⟩

theorem R_sign_neg {t : ℝ} (ht0 : t < 0) (ht1 : -1 < t) :
    (-2736/10000 < t → R t < 0) ∧
    (t < -2737/10000 → -5270/10000 < t → 0 < R t) ∧
    (t < -5271/10000 → -7414/10000 < t → R t < 0) ∧
    (t < -7415/10000 → -9009/10000 < t → 0 < R t) ∧
    (t < -9010/10000 → R t < 0) := by
  have h := R_sign_pos (t := -t) (by linarith) (by linarith)
  rw [R_odd] at *
  refine ⟨fun h1 => by linarith [h.1 (by linarith)],
    fun h1 h2 => by linarith [h.2.1 (by linarith) (by linarith)],
    fun h1 h2 => by linarith [h.2.2.1 (by linarith) (by linarith)],
    fun h1 h2 => by linarith [h.2.2.2.1 (by linarith) (by linarith)],
    fun h1 => by linarith [h.2.2.2.2 (by linarith)]⟩

theorem moment_0 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^0 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-33/16796) * u^2 + (55/2584) * u^4 + (-55/646) * u^6 + (165/1064) * u^8 + (-11/84) * u^10 + (1/24) * u^12)
      ((u - k/3)^0 * (B11 u / 2)) u := by
    intro u
    have h := (((((((hasDerivAt_pow 2 u).const_mul (-33/16796 : ℝ)).add ((hasDerivAt_pow 4 u).const_mul (55/2584 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55/646 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (165/1064 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11/84 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (1/24 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^0 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_1 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^1 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k/16796) * u^2 + (-11/8398) * u^3 + (-55*k/7752) * u^4 + (11/646) * u^5 + (55*k/1938) * u^6 + (-165/2261) * u^7 + (-55*k/1064) * u^8 + (55/399) * u^9 + (11*k/252) * u^10 + (-5/42) * u^11 + (-k/72) * u^12 + (1/26) * u^13)
      ((u - k/3)^1 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((hasDerivAt_pow 2 u).const_mul (11*k/16796 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-11/8398 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k/7752 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (11/646 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k/1938 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-165/2261 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k/1064 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (55/399 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k/252 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-5/42 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k/72 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (1/26 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^1 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_2 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^2 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^2/50388) * u^2 + (11*k/12597) * u^3 + (55*k^2/23256 - 33/33592) * u^4 + (-11*k/969) * u^5 + (55/3876 - 55*k^2/5814) * u^6 + (110*k/2261) * u^7 + (55*k^2/3192 - 165/2584) * u^8 + (-110*k/1197) * u^9 + (33/266 - 11*k^2/756) * u^10 + (5*k/63) * u^11 + (k^2/216 - 55/504) * u^12 + (-k/39) * u^13 + (1/28) * u^14)
      ((u - k/3)^2 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^2/50388 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (11*k/12597 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^2/23256 - 33/33592 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-11*k/969 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55/3876 - 55*k^2/5814 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (110*k/2261 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^2/3192 - 165/2584 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-110*k/1197 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (33/266 - 11*k^2/756 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (5*k/63 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^2/216 - 55/504 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-k/39 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (1/28 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^2 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_3 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^3 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k^3/151164) * u^2 + (-11*k^2/25194) * u^3 + (-55*k^3/69768 + 33*k/33592) * u^4 + (11*k^2/1938 - 33/41990) * u^5 + (55*k^3/17442 - 55*k/3876) * u^6 + (55/4522 - 55*k^2/2261) * u^7 + (-55*k^3/9576 + 165*k/2584) * u^8 + (55*k^2/1197 - 55/969) * u^9 + (11*k^3/2268 - 33*k/266) * u^10 + (15/133 - 5*k^2/126) * u^11 + (-k^3/648 + 55*k/504) * u^12 + (k^2/78 - 55/546) * u^13 + (-k/28) * u^14 + (1/30) * u^15)
      ((u - k/3)^3 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((((hasDerivAt_pow 2 u).const_mul (11*k^3/151164 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-11*k^2/25194 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k^3/69768 + 33*k/33592 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (11*k^2/1938 - 33/41990 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k^3/17442 - 55*k/3876 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (55/4522 - 55*k^2/2261 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k^3/9576 + 165*k/2584 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (55*k^2/1197 - 55/969 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k^3/2268 - 33*k/266 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (15/133 - 5*k^2/126 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k^3/648 + 55*k/504 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (k^2/78 - 55/546 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-k/28 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (1/30 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^3 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_4 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^4 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^4/453492) * u^2 + (22*k^3/113373) * u^3 + (55*k^4/209304 - 11*k^2/16796) * u^4 + (-22*k^3/8721 + 22*k/20995) * u^5 + (-55*k^4/52326 + 55*k^2/5814 - 11/16796) * u^6 + (220*k^3/20349 - 110*k/6783) * u^7 + (55*k^4/28728 - 55*k^2/1292 + 55/5168) * u^8 + (-220*k^3/10773 + 220*k/2907) * u^9 + (-11*k^4/6804 + 11*k^2/133 - 33/646) * u^10 + (10*k^3/567 - 20*k/133) * u^11 + (k^4/1944 - 55*k^2/756 + 55/532) * u^12 + (-2*k^3/351 + 110*k/819) * u^13 + (k^2/42 - 55/588) * u^14 + (-2*k/45) * u^15 + (1/32) * u^16)
      ((u - k/3)^4 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^4/453492 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (22*k^3/113373 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^4/209304 - 11*k^2/16796 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-22*k^3/8721 + 22*k/20995 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55*k^4/52326 + 55*k^2/5814 - 11/16796 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (220*k^3/20349 - 110*k/6783 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^4/28728 - 55*k^2/1292 + 55/5168 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-220*k^3/10773 + 220*k/2907 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11*k^4/6804 + 11*k^2/133 - 33/646 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (10*k^3/567 - 20*k/133 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^4/1944 - 55*k^2/756 + 55/532 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-2*k^3/351 + 110*k/819 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (k^2/42 - 55/588 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-2*k/45 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (1/32 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^4 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_5 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^5 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k^5/1360476) * u^2 + (-55*k^4/680238) * u^3 + (-55*k^5/627912 + 55*k^3/151164) * u^4 + (55*k^4/52326 - 11*k^2/12597) * u^5 + (55*k^5/156978 - 275*k^3/52326 + 55*k/50388) * u^6 + (-275*k^4/61047 + 275*k^2/20349 - 33/58786) * u^7 + (-55*k^5/86184 + 275*k^3/11628 - 275*k/15504) * u^8 + (275*k^4/32319 - 550*k^2/8721 + 55/5814) * u^9 + (11*k^5/20412 - 55*k^3/1197 + 55*k/646) * u^10 + (-25*k^4/3402 + 50*k^2/399 - 15/323) * u^11 + (-k^5/5832 + 275*k^3/6804 - 275*k/1596) * u^12 + (5*k^4/2106 - 275*k^2/2457 + 165/1729) * u^13 + (-5*k^3/378 + 275*k/1764) * u^14 + (k^2/27 - 11/126) * u^15 + (-5*k/96) * u^16 + (1/34) * u^17)
      ((u - k/3)^5 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((((((hasDerivAt_pow 2 u).const_mul (11*k^5/1360476 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-55*k^4/680238 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k^5/627912 + 55*k^3/151164 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (55*k^4/52326 - 11*k^2/12597 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k^5/156978 - 275*k^3/52326 + 55*k/50388 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-275*k^4/61047 + 275*k^2/20349 - 33/58786 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k^5/86184 + 275*k^3/11628 - 275*k/15504 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (275*k^4/32319 - 550*k^2/8721 + 55/5814 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k^5/20412 - 55*k^3/1197 + 55*k/646 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-25*k^4/3402 + 50*k^2/399 - 15/323 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k^5/5832 + 275*k^3/6804 - 275*k/1596 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (5*k^4/2106 - 275*k^2/2457 + 165/1729 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-5*k^3/378 + 275*k/1764 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (k^2/27 - 11/126 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (-5*k/96 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (1/34 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^5 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_6 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^6 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^6/4081428) * u^2 + (11*k^5/340119) * u^3 + (55*k^6/1883736 - 55*k^4/302328) * u^4 + (-11*k^5/26163 + 22*k^3/37791) * u^5 + (-55*k^6/470934 + 275*k^4/104652 - 55*k^2/50388) * u^6 + (110*k^5/61047 - 550*k^3/61047 + 33*k/29393) * u^7 + (55*k^6/258552 - 275*k^4/23256 + 275*k^2/15504 - 33/67184) * u^8 + (-110*k^5/32319 + 1100*k^3/26163 - 55*k/2907) * u^9 + (-11*k^6/61236 + 55*k^4/2394 - 55*k^2/646 + 11/1292) * u^10 + (5*k^5/1701 - 100*k^3/1197 + 30*k/323) * u^11 + (k^6/17496 - 275*k^4/13608 + 275*k^2/1596 - 55/1292) * u^12 + (-k^5/1053 + 550*k^3/7371 - 330*k/1729) * u^13 + (5*k^4/756 - 275*k^2/1764 + 165/1862) * u^14 + (-2*k^3/81 + 11*k/63) * u^15 + (5*k^2/96 - 55/672) * u^16 + (-k/17) * u^17 + (1/36) * u^18)
      ((u - k/3)^6 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^6/4081428 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (11*k^5/340119 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^6/1883736 - 55*k^4/302328 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-11*k^5/26163 + 22*k^3/37791 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55*k^6/470934 + 275*k^4/104652 - 55*k^2/50388 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (110*k^5/61047 - 550*k^3/61047 + 33*k/29393 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^6/258552 - 275*k^4/23256 + 275*k^2/15504 - 33/67184 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-110*k^5/32319 + 1100*k^3/26163 - 55*k/2907 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11*k^6/61236 + 55*k^4/2394 - 55*k^2/646 + 11/1292 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (5*k^5/1701 - 100*k^3/1197 + 30*k/323 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^6/17496 - 275*k^4/13608 + 275*k^2/1596 - 55/1292 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-k^5/1053 + 550*k^3/7371 - 330*k/1729 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (5*k^4/756 - 275*k^2/1764 + 165/1862 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-2*k^3/81 + 11*k/63 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (5*k^2/96 - 55/672 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (-k/17 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (1/36 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^6 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_7 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^7 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k^7/12244284) * u^2 + (-77*k^6/6122142) * u^3 + (-55*k^7/5651208 + 77*k^5/906984) * u^4 + (77*k^6/470934 - 77*k^4/226746) * u^5 + (55*k^7/1412802 - 385*k^5/313956 + 385*k^3/453492) * u^6 + (-55*k^6/78489 + 275*k^4/52326 - 11*k^2/8398) * u^7 + (-55*k^7/775656 + 385*k^5/69768 - 1925*k^3/139536 + 77*k/67184) * u^8 + (55*k^6/41553 - 1925*k^4/78489 + 385*k^2/17442 - 11/25194) * u^9 + (11*k^7/183708 - 11*k^5/1026 + 385*k^3/5814 - 77*k/3876) * u^10 + (-5*k^6/4374 + 25*k^4/513 - 35*k^2/323 + 5/646) * u^11 + (-k^7/52488 + 55*k^5/5832 - 275*k^3/2052 + 385*k/3876) * u^12 + (7*k^6/18954 - 275*k^4/6318 + 55*k^2/247 - 165/4199) * u^13 + (-k^5/324 + 275*k^3/2268 - 55*k/266) * u^14 + (7*k^4/486 - 11*k^2/54 + 11/133) * u^15 + (-35*k^3/864 + 55*k/288) * u^16 + (7*k^2/102 - 55/714) * u^17 + (-7*k/108) * u^18 + (1/38) * u^19)
      ((u - k/3)^7 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((((((((hasDerivAt_pow 2 u).const_mul (11*k^7/12244284 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-77*k^6/6122142 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k^7/5651208 + 77*k^5/906984 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (77*k^6/470934 - 77*k^4/226746 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k^7/1412802 - 385*k^5/313956 + 385*k^3/453492 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-55*k^6/78489 + 275*k^4/52326 - 11*k^2/8398 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k^7/775656 + 385*k^5/69768 - 1925*k^3/139536 + 77*k/67184 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (55*k^6/41553 - 1925*k^4/78489 + 385*k^2/17442 - 11/25194 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k^7/183708 - 11*k^5/1026 + 385*k^3/5814 - 77*k/3876 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-5*k^6/4374 + 25*k^4/513 - 35*k^2/323 + 5/646 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k^7/52488 + 55*k^5/5832 - 275*k^3/2052 + 385*k/3876 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (7*k^6/18954 - 275*k^4/6318 + 55*k^2/247 - 165/4199 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-k^5/324 + 275*k^3/2268 - 55*k/266 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (7*k^4/486 - 11*k^2/54 + 11/133 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (-35*k^3/864 + 55*k/288 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (7*k^2/102 - 55/714 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (-7*k/108 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (1/38 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^7 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_8 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^8 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^8/36732852) * u^2 + (44*k^7/9183213) * u^3 + (55*k^8/16953624 - 77*k^6/2040714) * u^4 + (-44*k^7/706401 + 308*k^5/1700595) * u^5 + (-55*k^8/4238406 + 385*k^6/706401 - 385*k^4/680238) * u^6 + (440*k^7/1648269 - 220*k^5/78489 + 44*k^3/37791) * u^7 + (55*k^8/2326968 - 385*k^6/156978 + 1925*k^4/209304 - 77*k^2/50388) * u^8 + (-440*k^7/872613 + 3080*k^5/235467 - 1540*k^3/78489 + 44*k/37791) * u^9 + (-11*k^8/551124 + 22*k^6/4617 - 385*k^4/8721 + 77*k^2/2907 - 33/83980) * u^10 + (20*k^7/45927 - 40*k^5/1539 + 280*k^3/2907 - 20*k/969) * u^11 + (k^8/157464 - 55*k^6/13122 + 275*k^4/3078 - 385*k^2/2907 + 55/7752) * u^12 + (-4*k^7/28431 + 220*k^5/9477 - 440*k^3/2223 + 440*k/4199) * u^13 + (k^6/729 - 275*k^4/3402 + 110*k^2/399 - 165/4522) * u^14 + (-28*k^5/3645 + 44*k^3/243 - 88*k/399) * u^15 + (35*k^4/1296 - 55*k^2/216 + 165/2128) * u^16 + (-28*k^3/459 + 220*k/1071) * u^17 + (7*k^2/81 - 55/756) * u^18 + (-4*k/57) * u^19 + (1/40) * u^20)
      ((u - k/3)^8 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^8/36732852 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (44*k^7/9183213 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^8/16953624 - 77*k^6/2040714 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-44*k^7/706401 + 308*k^5/1700595 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55*k^8/4238406 + 385*k^6/706401 - 385*k^4/680238 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (440*k^7/1648269 - 220*k^5/78489 + 44*k^3/37791 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^8/2326968 - 385*k^6/156978 + 1925*k^4/209304 - 77*k^2/50388 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-440*k^7/872613 + 3080*k^5/235467 - 1540*k^3/78489 + 44*k/37791 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11*k^8/551124 + 22*k^6/4617 - 385*k^4/8721 + 77*k^2/2907 - 33/83980 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (20*k^7/45927 - 40*k^5/1539 + 280*k^3/2907 - 20*k/969 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^8/157464 - 55*k^6/13122 + 275*k^4/3078 - 385*k^2/2907 + 55/7752 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-4*k^7/28431 + 220*k^5/9477 - 440*k^3/2223 + 440*k/4199 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (k^6/729 - 275*k^4/3402 + 110*k^2/399 - 165/4522 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-28*k^5/3645 + 44*k^3/243 - 88*k/399 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (35*k^4/1296 - 55*k^2/216 + 165/2128 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (-28*k^3/459 + 220*k/1071 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (7*k^2/81 - 55/756 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (-4*k/57 : ℝ))).add ((hasDerivAt_pow 20 u).const_mul (1/40 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^8 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_9 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^9 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k^9/110198556) * u^2 + (-11*k^8/6122142) * u^3 + (-55*k^9/50860872 + 11*k^7/680238) * u^4 + (11*k^8/470934 - 154*k^6/1700595) * u^5 + (55*k^9/12715218 - 55*k^7/235467 + 77*k^5/226746) * u^6 + (-55*k^8/549423 + 110*k^6/78489 - 11*k^4/12597) * u^7 + (-55*k^9/6980904 + 55*k^7/52326 - 385*k^5/69768 + 77*k^3/50388) * u^8 + (55*k^8/290871 - 1540*k^6/235467 + 385*k^4/26163 - 22*k^2/12597) * u^9 + (11*k^9/1653372 - 22*k^7/10773 + 77*k^5/2907 - 77*k^3/2907 + 99*k/83980) * u^10 + (-5*k^8/30618 + 20*k^6/1539 - 70*k^4/969 + 10*k^2/323 - 3/8398) * u^11 + (-k^9/472392 + 55*k^7/30618 - 55*k^5/1026 + 385*k^3/2907 - 55*k/2584) * u^12 + (k^8/18954 - 110*k^6/9477 + 110*k^4/741 - 660*k^2/4199 + 55/8398) * u^13 + (-k^7/1701 + 55*k^5/1134 - 110*k^3/399 + 495*k/4522) * u^14 + (14*k^6/3645 - 11*k^4/81 + 44*k^2/133 - 11/323) * u^15 + (-7*k^5/432 + 55*k^3/216 - 495*k/2128) * u^16 + (7*k^4/153 - 110*k^2/357 + 165/2261) * u^17 + (-7*k^3/81 + 55*k/252) * u^18 + (2*k^2/19 - 55/798) * u^19 + (-3*k/40) * u^20 + (1/42) * u^21)
      ((u - k/3)^9 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((((((((((hasDerivAt_pow 2 u).const_mul (11*k^9/110198556 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-11*k^8/6122142 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k^9/50860872 + 11*k^7/680238 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (11*k^8/470934 - 154*k^6/1700595 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k^9/12715218 - 55*k^7/235467 + 77*k^5/226746 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-55*k^8/549423 + 110*k^6/78489 - 11*k^4/12597 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k^9/6980904 + 55*k^7/52326 - 385*k^5/69768 + 77*k^3/50388 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (55*k^8/290871 - 1540*k^6/235467 + 385*k^4/26163 - 22*k^2/12597 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k^9/1653372 - 22*k^7/10773 + 77*k^5/2907 - 77*k^3/2907 + 99*k/83980 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-5*k^8/30618 + 20*k^6/1539 - 70*k^4/969 + 10*k^2/323 - 3/8398 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k^9/472392 + 55*k^7/30618 - 55*k^5/1026 + 385*k^3/2907 - 55*k/2584 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (k^8/18954 - 110*k^6/9477 + 110*k^4/741 - 660*k^2/4199 + 55/8398 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-k^7/1701 + 55*k^5/1134 - 110*k^3/399 + 495*k/4522 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (14*k^6/3645 - 11*k^4/81 + 44*k^2/133 - 11/323 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (-7*k^5/432 + 55*k^3/216 - 495*k/2128 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (7*k^4/153 - 110*k^2/357 + 165/2261 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (-7*k^3/81 + 55*k/252 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (2*k^2/19 - 55/798 : ℝ))).add ((hasDerivAt_pow 20 u).const_mul (-3*k/40 : ℝ))).add ((hasDerivAt_pow 21 u).const_mul (1/42 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^9 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_10 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^10 * (B11 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^10/330595668) * u^2 + (55*k^9/82648917) * u^3 + (55*k^10/152582616 - 55*k^8/8162856) * u^4 + (-55*k^9/6357609 + 44*k^7/1020357) * u^5 + (-55*k^10/38145654 + 275*k^8/2825604 - 385*k^6/2040714) * u^6 + (550*k^9/14834421 - 1100*k^7/1648269 + 22*k^5/37791) * u^7 + (55*k^10/20942712 - 275*k^8/627912 + 1925*k^6/627912 - 385*k^4/302328) * u^8 + (-550*k^9/7853517 + 2200*k^7/706401 - 770*k^5/78489 + 220*k^3/113373) * u^9 + (-11*k^10/4960116 + 55*k^8/64638 - 385*k^6/26163 + 385*k^4/17442 - 33*k^2/16796) * u^10 + (25*k^9/413343 - 200*k^7/32319 + 140*k^5/2907 - 100*k^3/2907 + 5*k/4199) * u^11 + (k^10/1417176 - 275*k^8/367416 + 275*k^6/9234 - 1925*k^4/17442 + 275*k^2/7752 - 11/33592) * u^12 + (-5*k^9/255879 + 1100*k^7/199017 - 220*k^5/2223 + 2200*k^3/12597 - 275*k/12597) * u^13 + (5*k^8/20412 - 275*k^6/10206 + 275*k^4/1197 - 825*k^2/4522 + 55/9044) * u^14 + (-4*k^7/2187 + 22*k^5/243 - 440*k^3/1197 + 110*k/969) * u^15 + (35*k^6/3888 - 275*k^4/1296 + 825*k^2/2128 - 165/5168) * u^16 + (-14*k^5/459 + 1100*k^3/3213 - 550*k/2261) * u^17 + (35*k^4/486 - 275*k^2/756 + 55/798) * u^18 + (-20*k^3/171 + 275*k/1197) * u^19 + (k^2/8 - 11/168) * u^20 + (-5*k/63) * u^21 + (1/44) * u^22)
      ((u - k/3)^10 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^10/330595668 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (55*k^9/82648917 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^10/152582616 - 55*k^8/8162856 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-55*k^9/6357609 + 44*k^7/1020357 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55*k^10/38145654 + 275*k^8/2825604 - 385*k^6/2040714 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (550*k^9/14834421 - 1100*k^7/1648269 + 22*k^5/37791 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^10/20942712 - 275*k^8/627912 + 1925*k^6/627912 - 385*k^4/302328 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-550*k^9/7853517 + 2200*k^7/706401 - 770*k^5/78489 + 220*k^3/113373 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11*k^10/4960116 + 55*k^8/64638 - 385*k^6/26163 + 385*k^4/17442 - 33*k^2/16796 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (25*k^9/413343 - 200*k^7/32319 + 140*k^5/2907 - 100*k^3/2907 + 5*k/4199 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^10/1417176 - 275*k^8/367416 + 275*k^6/9234 - 1925*k^4/17442 + 275*k^2/7752 - 11/33592 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-5*k^9/255879 + 1100*k^7/199017 - 220*k^5/2223 + 2200*k^3/12597 - 275*k/12597 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (5*k^8/20412 - 275*k^6/10206 + 275*k^4/1197 - 825*k^2/4522 + 55/9044 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-4*k^7/2187 + 22*k^5/243 - 440*k^3/1197 + 110*k/969 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (35*k^6/3888 - 275*k^4/1296 + 825*k^2/2128 - 165/5168 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (-14*k^5/459 + 1100*k^3/3213 - 550*k/2261 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (35*k^4/486 - 275*k^2/756 + 55/798 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (-20*k^3/171 + 275*k/1197 : ℝ))).add ((hasDerivAt_pow 20 u).const_mul (k^2/8 - 11/168 : ℝ))).add ((hasDerivAt_pow 21 u).const_mul (-5*k/63 : ℝ))).add ((hasDerivAt_pow 22 u).const_mul (1/44 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^10 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_11 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^11 * (B11 u / 2) = 65536/178837328943 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (11*k^11/991787004) * u^2 + (-121*k^10/495893502) * u^3 + (-55*k^11/457747848 + 605*k^9/220397112) * u^4 + (121*k^10/38145654 - 121*k^8/6122142) * u^5 + (55*k^11/114436962 - 3025*k^9/76291308 + 605*k^7/6122142) * u^6 + (-605*k^10/44503263 + 3025*k^8/9889614 - 121*k^6/340119) * u^7 + (-55*k^11/62828136 + 3025*k^9/16953624 - 3025*k^7/1883736 + 847*k^5/906984) * u^8 + (605*k^10/23560551 - 3025*k^8/2119203 + 4235*k^6/706401 - 605*k^4/340119) * u^9 + (11*k^11/14880348 - 605*k^9/1745226 + 605*k^7/78489 - 847*k^5/52326 + 121*k^3/50388) * u^10 + (-55*k^10/2480058 + 275*k^8/96957 - 770*k^6/26163 + 275*k^4/8721 - 55*k^2/25194) * u^11 + (-k^11/4251528 + 3025*k^9/9920232 - 3025*k^7/193914 + 4235*k^5/52326 - 3025*k^3/69768 + 121*k/100776) * u^12 + (11*k^10/1535274 - 3025*k^8/1194102 + 1210*k^6/20007 - 6050*k^4/37791 + 3025*k^2/75582 - 33/109174) * u^13 + (-55*k^9/551124 + 3025*k^7/214326 - 605*k^5/3591 + 3025*k^3/13566 - 605*k/27132) * u^14 + (11*k^8/13122 - 121*k^6/2187 + 1210*k^4/3591 - 605*k^2/2907 + 11/1938) * u^15 + (-55*k^7/11664 + 605*k^5/3888 - 3025*k^3/6384 + 605*k/5168) * u^16 + (77*k^6/4131 - 3025*k^4/9639 + 3025*k^2/6783 - 165/5491) * u^17 + (-77*k^5/1458 + 3025*k^3/6804 - 605*k/2394) * u^18 + (55*k^4/513 - 3025*k^2/7182 + 165/2527) * u^19 + (-11*k^3/72 + 121*k/504) * u^20 + (55*k^2/378 - 55/882) * u^21 + (-k/12) * u^22 + (1/46) * u^23)
      ((u - k/3)^11 * (B11 u / 2)) u := by
    intro u
    have h := (((((((((((((((((((((((hasDerivAt_pow 2 u).const_mul (11*k^11/991787004 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-121*k^10/495893502 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-55*k^11/457747848 + 605*k^9/220397112 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (121*k^10/38145654 - 121*k^8/6122142 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (55*k^11/114436962 - 3025*k^9/76291308 + 605*k^7/6122142 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-605*k^10/44503263 + 3025*k^8/9889614 - 121*k^6/340119 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-55*k^11/62828136 + 3025*k^9/16953624 - 3025*k^7/1883736 + 847*k^5/906984 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (605*k^10/23560551 - 3025*k^8/2119203 + 4235*k^6/706401 - 605*k^4/340119 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (11*k^11/14880348 - 605*k^9/1745226 + 605*k^7/78489 - 847*k^5/52326 + 121*k^3/50388 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-55*k^10/2480058 + 275*k^8/96957 - 770*k^6/26163 + 275*k^4/8721 - 55*k^2/25194 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-k^11/4251528 + 3025*k^9/9920232 - 3025*k^7/193914 + 4235*k^5/52326 - 3025*k^3/69768 + 121*k/100776 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (11*k^10/1535274 - 3025*k^8/1194102 + 1210*k^6/20007 - 6050*k^4/37791 + 3025*k^2/75582 - 33/109174 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-55*k^9/551124 + 3025*k^7/214326 - 605*k^5/3591 + 3025*k^3/13566 - 605*k/27132 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (11*k^8/13122 - 121*k^6/2187 + 1210*k^4/3591 - 605*k^2/2907 + 11/1938 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (-55*k^7/11664 + 605*k^5/3888 - 3025*k^3/6384 + 605*k/5168 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (77*k^6/4131 - 3025*k^4/9639 + 3025*k^2/6783 - 165/5491 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (-77*k^5/1458 + 3025*k^3/6804 - 605*k/2394 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (55*k^4/513 - 3025*k^2/7182 + 165/2527 : ℝ))).add ((hasDerivAt_pow 20 u).const_mul (-11*k^3/72 + 121*k/504 : ℝ))).add ((hasDerivAt_pow 21 u).const_mul (55*k^2/378 - 55/882 : ℝ))).add ((hasDerivAt_pow 22 u).const_mul (-k/12 : ℝ))).add ((hasDerivAt_pow 23 u).const_mul (1/46 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^11 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

theorem moment_12 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^12 * (B11 u / 2) = -262144*k/178837328943 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-11*k^12/2975361012) * u^2 + (22*k^11/247946751) * u^3 + (55*k^12/1373243544 - 121*k^10/110198556) * u^4 + (-22*k^11/19072827 + 242*k^9/27549639) * u^5 + (-55*k^12/343310886 + 605*k^10/38145654 - 605*k^8/12244284) * u^6 + (220*k^11/44503263 - 6050*k^9/44503263 + 484*k^7/2380833) * u^7 + (55*k^12/188484408 - 605*k^10/8476812 + 3025*k^8/3767472 - 847*k^6/1360476) * u^8 + (-220*k^11/23560551 + 12100*k^9/19072827 - 2420*k^7/706401 + 484*k^5/340119) * u^9 + (-11*k^12/44641044 + 121*k^10/872613 - 605*k^8/156978 + 847*k^6/78489 - 121*k^4/50388) * u^10 + (10*k^11/1240029 - 1100*k^9/872613 + 440*k^7/26163 - 220*k^5/8721 + 110*k^3/37791) * u^11 + (k^12/12754584 - 605*k^10/4960116 + 3025*k^8/387828 - 4235*k^6/78489 + 3025*k^4/69768 - 121*k^2/50388) * u^12 + (-2*k^11/767637 + 6050*k^9/5373459 - 4840*k^7/140049 + 4840*k^5/37791 - 6050*k^3/113373 + 66*k/54587) * u^13 + (11*k^10/275562 - 3025*k^8/428652 + 1210*k^6/10773 - 3025*k^4/13566 + 605*k^2/13566 - 33/117572) * u^14 + (-22*k^9/59049 + 484*k^7/15309 - 968*k^5/3591 + 2420*k^3/8721 - 22*k/969) * u^15 + (55*k^8/23328 - 605*k^6/5832 + 3025*k^4/6384 - 605*k^2/2584 + 55/10336) * u^16 + (-44*k^7/4131 + 2420*k^5/9639 - 12100*k^3/20349 + 660*k/5491) * u^17 + (77*k^6/2187 - 3025*k^4/6804 + 605*k^2/1197 - 55/1938) * u^18 + (-44*k^5/513 + 6050*k^3/10773 - 660*k/2527) * u^19 + (11*k^4/72 - 121*k^2/252 + 33/532) * u^20 + (-110*k^3/567 + 110*k/441) * u^21 + (k^2/6 - 5/84) * u^22 + (-2*k/23) * u^23 + (1/48) * u^24)
      ((u - k/3)^12 * (B11 u / 2)) u := by
    intro u
    have h := ((((((((((((((((((((((((hasDerivAt_pow 2 u).const_mul (-11*k^12/2975361012 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (22*k^11/247946751 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (55*k^12/1373243544 - 121*k^10/110198556 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-22*k^11/19072827 + 242*k^9/27549639 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-55*k^12/343310886 + 605*k^10/38145654 - 605*k^8/12244284 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (220*k^11/44503263 - 6050*k^9/44503263 + 484*k^7/2380833 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (55*k^12/188484408 - 605*k^10/8476812 + 3025*k^8/3767472 - 847*k^6/1360476 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-220*k^11/23560551 + 12100*k^9/19072827 - 2420*k^7/706401 + 484*k^5/340119 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-11*k^12/44641044 + 121*k^10/872613 - 605*k^8/156978 + 847*k^6/78489 - 121*k^4/50388 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (10*k^11/1240029 - 1100*k^9/872613 + 440*k^7/26163 - 220*k^5/8721 + 110*k^3/37791 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (k^12/12754584 - 605*k^10/4960116 + 3025*k^8/387828 - 4235*k^6/78489 + 3025*k^4/69768 - 121*k^2/50388 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-2*k^11/767637 + 6050*k^9/5373459 - 4840*k^7/140049 + 4840*k^5/37791 - 6050*k^3/113373 + 66*k/54587 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (11*k^10/275562 - 3025*k^8/428652 + 1210*k^6/10773 - 3025*k^4/13566 + 605*k^2/13566 - 33/117572 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-22*k^9/59049 + 484*k^7/15309 - 968*k^5/3591 + 2420*k^3/8721 - 22*k/969 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (55*k^8/23328 - 605*k^6/5832 + 3025*k^4/6384 - 605*k^2/2584 + 55/10336 : ℝ))).add ((hasDerivAt_pow 17 u).const_mul (-44*k^7/4131 + 2420*k^5/9639 - 12100*k^3/20349 + 660*k/5491 : ℝ))).add ((hasDerivAt_pow 18 u).const_mul (77*k^6/2187 - 3025*k^4/6804 + 605*k^2/1197 - 55/1938 : ℝ))).add ((hasDerivAt_pow 19 u).const_mul (-44*k^5/513 + 6050*k^3/10773 - 660*k/2527 : ℝ))).add ((hasDerivAt_pow 20 u).const_mul (11*k^4/72 - 121*k^2/252 + 33/532 : ℝ))).add ((hasDerivAt_pow 21 u).const_mul (-110*k^3/567 + 110*k/441 : ℝ))).add ((hasDerivAt_pow 22 u).const_mul (k^2/6 - 5/84 : ℝ))).add ((hasDerivAt_pow 23 u).const_mul (-2*k/23 : ℝ))).add ((hasDerivAt_pow 24 u).const_mul (1/48 : ℝ)))
    convert h using 1
    unfold B11
    ring
  have hcont : Continuous fun u => (u - k/3)^12 * (B11 u / 2) := by
    have hB := continuous_B11
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num <;> ring

end HendecicLegendreCap
