import Mathlib
set_option maxRecDepth 1000000

/-! Five-stage iterated bidder bound (delegate lean-ffd8bde2ae38,
paper n-fac99a3810): the abstract stage step of IteratedBidderStep
iterated at Half/Quarter/Eighth/Sixteenth/ThirtySecond with
multipliers 2^72 then 2^128, Allowed factors 2^54/68/87/84/88.
Stage identification is explicit hypotheses: a predicate P
(the residue/active class, e.g. x % 288 = 82), bidder functions
v_s with P (v_s t), v_s t >= t / factor_s and the previous
threshold, key_s t the stay bid M * C_{s-1} t or offer bid
M * C_{s-1} (v_s t) - 1, cost_s t = key_s t ^ 2 + min t (key_s t),
and price bound t <= C_0 t on P.  Instantiating P, v_s, key_s,
cost_s from landed PowerDirectBid/PowerRayPrice/Allowed and
price(x) >= x is the remaining identification bridge; nothing
about those definitions is asserted here.  Conclusions:
cost_1 >= 2^34 t^2, cost_2 >= 2^50 t^4 (t >= 1, P t),
cost_3 >= 2^-342 t^8 (t >= 2^43), cost_4 >= 2^-1774 t^16
(t >= 2^127), key_5 >= 2^-3055 t^16 (t > 2^346); helper upper
key_5(c) < 2^37023 c^16 from C_0(c) < 2^2121 c, no-offer stages.
Consumer: final-rank Below r >= 15 / S-cover helper pricing. -/

namespace IteratedBidderFiveStage

theorem half_le_sub_one {K : ℝ} (hK : 2 ≤ K) : K / 2 ≤ K - 1 := by
  linarith

/-- One-stage key lower bound.  `hkey` says the key is one of
the two bids (stay or offer); both bids dominate the halved
raw bound, the offer via the -1 absorption. -/
theorem key_lower {M F c x v key : ℝ} {d : ℕ} {C : ℝ → ℝ}
    (hM : 0 < M) (hF : 1 ≤ F) (hc : 0 < c) (hx : 0 < x)
    (hv : x / F ≤ v)
    (hCx : c * x ^ d ≤ C x) (hCv : c * v ^ d ≤ C v)
    (hraw : 2 ≤ M * c * (x / F) ^ d)
    (hkey : key = M * C x ∨ key = M * C v - 1) :
    (M * c * (x / F) ^ d) / 2 ≤ key := by
  have hFpos : 0 < F := lt_of_lt_of_le one_pos hF
  have hxF : 0 < x / F := div_pos hx hFpos
  have hpow_v : (x / F) ^ d ≤ v ^ d :=
    pow_le_pow_left₀ hxF.le hv d
  have hxF_le_x : x / F ≤ x := by
    rw [div_le_iff₀ hFpos]
    nlinarith [hx.le, hF]
  have hpow_x : (x / F) ^ d ≤ x ^ d :=
    pow_le_pow_left₀ hxF.le hxF_le_x d
  have hstay : (M * c * (x / F) ^ d) / 2 ≤ M * C x := by
    have h1 : M * c * (x / F) ^ d ≤ M * C x := by
      have h2 : c * (x / F) ^ d ≤ C x :=
        le_trans (mul_le_mul_of_nonneg_left hpow_x hc.le) hCx
      calc M * c * (x / F) ^ d = M * (c * (x / F) ^ d) := by ring
        _ ≤ M * C x := mul_le_mul_of_nonneg_left h2 hM.le
    linarith [h1, hraw]
  have hoffer : (M * c * (x / F) ^ d) / 2 ≤ M * C v - 1 := by
    have h1 : M * c * (x / F) ^ d ≤ M * C v := by
      have h2 : c * (x / F) ^ d ≤ C v :=
        le_trans (mul_le_mul_of_nonneg_left hpow_v hc.le) hCv
      calc M * c * (x / F) ^ d = M * (c * (x / F) ^ d) := by ring
        _ ≤ M * C v := mul_le_mul_of_nonneg_left h2 hM.le
    have h2 : (M * c * (x / F) ^ d) / 2
        ≤ (M * c * (x / F) ^ d) - 1 := half_le_sub_one hraw
    linarith [h1, h2]
  rcases hkey with rfl | rfl
  · exact hstay
  · exact hoffer

/-- Cost form: cost = key^2 + min(x, key) dominates the
square of the halved raw bound. -/
theorem cost_lower {M F c x v key cost : ℝ} {d : ℕ} {C : ℝ → ℝ}
    (hM : 0 < M) (hF : 1 ≤ F) (hc : 0 < c) (hx : 0 < x)
    (hv : x / F ≤ v)
    (hCx : c * x ^ d ≤ C x) (hCv : c * v ^ d ≤ C v)
    (hraw : 2 ≤ M * c * (x / F) ^ d)
    (hkey : key = M * C x ∨ key = M * C v - 1)
    (hcost : cost = key ^ 2 + min x key) :
    ((M * c * (x / F) ^ d) / 2) ^ 2 ≤ cost := by
  have hkl := key_lower hM hF hc hx hv hCx hCv hraw hkey
  have hnonneg : 0 ≤ (M * c * (x / F) ^ d) / 2 := by linarith [hraw]
  have hsq : ((M * c * (x / F) ^ d) / 2) ^ 2 ≤ key ^ 2 :=
    pow_le_pow_left₀ hnonneg hkl 2
  rw [hcost]
  have hmin : 0 ≤ min x key := by
    apply le_min hx.le
    linarith [hkl, hnonneg]
  linarith [hsq, hmin]

/-- Helper-upper stage step: with no offer, key = M * Cprev
and cost = key^2 + min(c0, key) <= key^2 + c0; a previous
upper bound Cprev < c * c0^d with 0 <= Cprev gives cost < (M*c)^2 * c0^(2d)
+ c0.  Exponent bookkeeping for the five stages is the
consumer's arithmetic on top of this. -/
theorem cost_upper {M c c0 key cost Cprev : ℝ} {d : ℕ}
    (hM : 0 < M) (hc : 0 < c) (hc0 : 0 ≤ c0)
    (hCprev : 0 ≤ Cprev)
    (hprev : Cprev < c * c0 ^ d)
    (hkey : key = M * Cprev)
    (hcost : cost = key ^ 2 + min c0 key) :
    cost < (M * c) ^ 2 * c0 ^ (2 * d) + c0 := by
  have hkey_lt : key < M * (c * c0 ^ d) := by
    rw [hkey]
    exact mul_lt_mul_of_pos_left hprev hM
  have hkey_nonneg : 0 ≤ key := by
    rw [hkey]
    exact mul_nonneg hM.le hCprev
  have hsq : key ^ 2 < (M * (c * c0 ^ d)) ^ 2 := by
    apply pow_lt_pow_left₀ hkey_lt hkey_nonneg (by norm_num : (2:ℕ) ≠ 0)
  have hrewrite : (M * (c * c0 ^ d)) ^ 2
      = (M * c) ^ 2 * c0 ^ (2 * d) := by
    rw [mul_pow M (c * c0 ^ d) 2, mul_pow c (c0 ^ d) 2,
      mul_pow M c 2, ← pow_mul c0 d 2, mul_comm d 2]
    ring
  rw [hcost]
  have hmin : min c0 key ≤ c0 := min_le_left _ _
  linarith [hsq, hmin, hrewrite.le]


theorem raw_eq {me fe : ℕ} {ce : ℤ} {d : ℕ} {t : ℝ} :
    (2 : ℝ) ^ me * (2 : ℝ) ^ ce * (t / (2 : ℝ) ^ fe) ^ d
      = (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ)) * t ^ d := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hne : (2 : ℝ) ^ (fe * d) ≠ 0 := pow_ne_zero _ h2
  have hsplit : (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ))
      = (2 : ℝ) ^ me * (2 : ℝ) ^ ce * ((2 : ℝ) ^ (fe * d))⁻¹ := by
    rw [show (me : ℤ) + ce - (fe : ℤ) * (d : ℤ)
        = (me : ℤ) + ce + (-((fe * d : ℕ) : ℤ)) by push_cast; ring,
      zpow_add₀ h2, zpow_add₀ h2, zpow_natCast, zpow_neg, zpow_natCast]
  rw [hsplit, div_pow, ← pow_mul, div_eq_mul_inv]
  ring

theorem half_raw_eq {me fe : ℕ} {ce : ℤ} {d : ℕ} {t : ℝ} :
    ((2 : ℝ) ^ me * (2 : ℝ) ^ ce * (t / (2 : ℝ) ^ fe) ^ d) / 2
      = (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1) * t ^ d := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [raw_eq]
  have hhalf : (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1)
      = (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ)) / 2 := by
    rw [show (me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1
        = ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ)) + (-1) by ring,
      zpow_add₀ h2]
    norm_num [zpow_neg]
    ring
  rw [hhalf]
  ring

theorem stage_key {me fe : ℕ} {ce : ℤ} {d : ℕ} {C : ℝ → ℝ}
    {t v key : ℝ} (ht : 0 < t) (hv : t / (2 : ℝ) ^ fe ≤ v)
    (hCt : (2 : ℝ) ^ ce * t ^ d ≤ C t)
    (hCv : (2 : ℝ) ^ ce * v ^ d ≤ C v)
    (hraw : 2 ≤ (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ)) * t ^ d)
    (hkey : key = (2 : ℝ) ^ me * C t ∨ key = (2 : ℝ) ^ me * C v - 1) :
    (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1) * t ^ d ≤ key := by
  have hraw' : 2 ≤ (2 : ℝ) ^ me * (2 : ℝ) ^ ce * (t / (2 : ℝ) ^ fe) ^ d := by
    rw [raw_eq]; exact hraw
  have h := key_lower (M := (2 : ℝ) ^ me) (F := (2 : ℝ) ^ fe)
    (c := (2 : ℝ) ^ ce) (pow_pos (by norm_num) me)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (zpow_pos (by norm_num) ce) ht hv hCt hCv hraw' hkey
  rwa [half_raw_eq] at h

theorem stage_cost {me fe : ℕ} {ce : ℤ} {d : ℕ} {C : ℝ → ℝ}
    {t v key cost : ℝ} (ht : 0 < t) (hv : t / (2 : ℝ) ^ fe ≤ v)
    (hCt : (2 : ℝ) ^ ce * t ^ d ≤ C t)
    (hCv : (2 : ℝ) ^ ce * v ^ d ≤ C v)
    (hraw : 2 ≤ (2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ)) * t ^ d)
    (hkey : key = (2 : ℝ) ^ me * C t ∨ key = (2 : ℝ) ^ me * C v - 1)
    (hcost : cost = key ^ 2 + min t key) :
    (2 : ℝ) ^ (2 * ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1)) * t ^ (2 * d)
      ≤ cost := by
  have hraw' : 2 ≤ (2 : ℝ) ^ me * (2 : ℝ) ^ ce * (t / (2 : ℝ) ^ fe) ^ d := by
    rw [raw_eq]; exact hraw
  have h := cost_lower (M := (2 : ℝ) ^ me) (F := (2 : ℝ) ^ fe)
    (c := (2 : ℝ) ^ ce) (pow_pos (by norm_num) me)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (zpow_pos (by norm_num) ce) ht hv hCt hCv hraw' hkey hcost
  rw [half_raw_eq, mul_pow, ← zpow_natCast ((2 : ℝ) ^ ((me : ℤ) + ce - (fe : ℤ) * (d : ℤ) - 1)) 2,
    ← zpow_mul, ← pow_mul] at h
  convert h using 3 <;> ring

theorem raw_ge_two {E : ℤ} {d L : ℕ} {t : ℝ}
    (ht : (2 : ℝ) ^ L ≤ t) (h : 1 ≤ E + (L : ℤ) * (d : ℤ)) :
    2 ≤ (2 : ℝ) ^ E * t ^ d := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : (2 : ℝ) ^ (L * d) ≤ t ^ d := by
    calc (2 : ℝ) ^ (L * d) = ((2 : ℝ) ^ L) ^ d := by rw [pow_mul]
      _ ≤ t ^ d := pow_le_pow_left₀ (pow_pos (by norm_num) L).le ht d
  have hprod : (2 : ℝ) ^ (E + (L : ℤ) * (d : ℤ)) ≤ (2 : ℝ) ^ E * t ^ d := by
    have heq : (2 : ℝ) ^ (E + (L : ℤ) * (d : ℤ))
        = (2 : ℝ) ^ E * (2 : ℝ) ^ (L * d) := by
      rw [zpow_add₀ h2, ← zpow_natCast]
      congr 1
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpow (zpow_pos (by norm_num) E).le
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (E + (L : ℤ) * (d : ℤ)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (E + (L : ℤ) * (d : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) h
  linarith

theorem stage_cost_upper {me : ℕ} {ce : ℤ} {d : ℕ}
    {t key cost Cprev : ℝ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hce : 0 ≤ (me : ℤ) + ce) (hCprev : 0 ≤ Cprev)
    (hprev : Cprev < (2 : ℝ) ^ ce * t ^ d)
    (hkey : key = (2 : ℝ) ^ me * Cprev)
    (hcost : cost = key ^ 2 + min t key) :
    cost < (2 : ℝ) ^ (2 * ((me : ℤ) + ce) + 1) * t ^ (2 * d) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h := cost_upper (M := (2 : ℝ) ^ me) (c := (2 : ℝ) ^ ce) (c0 := t)
    (pow_pos (by norm_num) me) (zpow_pos (by norm_num) ce)
    (by linarith) hCprev hprev hkey hcost
  have hX : ((2 : ℝ) ^ me * (2 : ℝ) ^ ce) ^ 2
      = (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) := by
    rw [← zpow_natCast (2 : ℝ) me, ← zpow_add₀ h2,
      ← zpow_natCast ((2 : ℝ) ^ ((me : ℤ) + ce)) 2, ← zpow_mul]
    congr 1
    ring
  rw [hX] at h
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) :=
    one_le_zpow₀ (by norm_num) (by linarith)
  have htpow : t ≤ t ^ (2 * d) := by
    calc t = t ^ 1 := by ring
      _ ≤ t ^ (2 * d) := pow_le_pow_right₀ ht (by omega)
  have htX : t ≤ (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) * t ^ (2 * d) := by
    calc t = 1 * t := by ring
      _ ≤ (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) * t ^ (2 * d) :=
        mul_le_mul hone htpow (by linarith)
          (le_trans zero_le_one hone)
  have hdouble : (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) * t ^ (2 * d)
      + (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) * t ^ (2 * d)
      = (2 : ℝ) ^ (2 * ((me : ℤ) + ce) + 1) * t ^ (2 * d) := by
    rw [show (2 : ℝ) ^ (2 * ((me : ℤ) + ce) + 1)
        = (2 : ℝ) ^ (2 * ((me : ℤ) + ce)) * 2 by
      rw [zpow_add₀ h2]; norm_num]
    ring
  linarith [h, htX, hdouble.le]

/-- Five-stage lower bound, identification as explicit hypotheses. -/
theorem five_stage_lower {P : ℝ → Prop}
    {C0 C1 C2 C3 C4 key1 key2 key3 key4 key5
      cost1 cost2 cost3 cost4 v1 v2 v3 v4 v5 : ℝ → ℝ}
    (hC0 : ∀ t, P t → t ≤ C0 t)
    (h1 : ∀ t, P t → 1 ≤ t → P (v1 t) ∧ 1 ≤ v1 t
      ∧ t / (2 : ℝ) ^ 54 ≤ v1 t
      ∧ (key1 t = (2 : ℝ) ^ 72 * C0 t ∨ key1 t = (2 : ℝ) ^ 72 * C0 (v1 t) - 1)
      ∧ cost1 t = key1 t ^ 2 + min t (key1 t))
    (h2 : ∀ t, P t → 1 ≤ t → P (v2 t) ∧ 1 ≤ v2 t
      ∧ t / (2 : ℝ) ^ 68 ≤ v2 t
      ∧ (key2 t = (2 : ℝ) ^ 128 * C1 t ∨ key2 t = (2 : ℝ) ^ 128 * C1 (v2 t) - 1)
      ∧ cost2 t = key2 t ^ 2 + min t (key2 t))
    (h3 : ∀ t, P t → (2 : ℝ) ^ 43 ≤ t → P (v3 t) ∧ 1 ≤ v3 t
      ∧ t / (2 : ℝ) ^ 87 ≤ v3 t
      ∧ (key3 t = (2 : ℝ) ^ 128 * C2 t ∨ key3 t = (2 : ℝ) ^ 128 * C2 (v3 t) - 1)
      ∧ cost3 t = key3 t ^ 2 + min t (key3 t))
    (h4 : ∀ t, P t → (2 : ℝ) ^ 127 ≤ t → P (v4 t) ∧ (2 : ℝ) ^ 43 ≤ v4 t
      ∧ t / (2 : ℝ) ^ 84 ≤ v4 t
      ∧ (key4 t = (2 : ℝ) ^ 128 * C3 t ∨ key4 t = (2 : ℝ) ^ 128 * C3 (v4 t) - 1)
      ∧ cost4 t = key4 t ^ 2 + min t (key4 t))
    (h5 : ∀ t, P t → (2 : ℝ) ^ 346 < t → P (v5 t) ∧ (2 : ℝ) ^ 127 ≤ v5 t
      ∧ t / (2 : ℝ) ^ 88 ≤ v5 t
      ∧ (key5 t = (2 : ℝ) ^ 128 * C4 t ∨ key5 t = (2 : ℝ) ^ 128 * C4 (v5 t) - 1))
    (hC1 : C1 = cost1) (hC2 : C2 = cost2) (hC3 : C3 = cost3) (hC4 : C4 = cost4) :
    (∀ t, P t → 1 ≤ t → (2 : ℝ) ^ (34 : ℤ) * t ^ 2 ≤ cost1 t)
    ∧ (∀ t, P t → 1 ≤ t → (2 : ℝ) ^ (50 : ℤ) * t ^ 4 ≤ cost2 t)
    ∧ (∀ t, P t → (2 : ℝ) ^ 43 ≤ t → (2 : ℝ) ^ (-342 : ℤ) * t ^ 8 ≤ cost3 t)
    ∧ (∀ t, P t → (2 : ℝ) ^ 127 ≤ t → (2 : ℝ) ^ (-1774 : ℤ) * t ^ 16 ≤ cost4 t)
    ∧ (∀ t, P t → (2 : ℝ) ^ 346 < t → (2 : ℝ) ^ (-3055 : ℤ) * t ^ 16 ≤ key5 t) := by
  have hb1 : ∀ t, P t → 1 ≤ t → (2 : ℝ) ^ (34 : ℤ) * t ^ 2 ≤ cost1 t := by
    intro t hPt ht
    obtain ⟨hPv, hv1, hv, hkey, hcost⟩ := h1 t hPt ht
    have h := stage_cost (me := 72) (fe := 54) (ce := 0) (d := 1)
      (C := C0) (by linarith) hv
      (by simpa using hC0 t hPt) (by simpa using hC0 (v1 t) hPv)
      (raw_ge_two (L := 0) (by simpa using ht) (by norm_num)) hkey hcost
    have he : (2 : ℝ) ^ (2 * (((72 : ℕ) : ℤ) + 0 - ((54 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 1))
        = (2 : ℝ) ^ (34 : ℤ) := by congr 1
    rw [he] at h
    exact h
  have hb2 : ∀ t, P t → 1 ≤ t → (2 : ℝ) ^ (50 : ℤ) * t ^ 4 ≤ cost2 t := by
    intro t hPt ht
    obtain ⟨hPv, hv1, hv, hkey, hcost⟩ := h2 t hPt ht
    have h := stage_cost (me := 128) (fe := 68) (ce := 34) (d := 2)
      (C := C1) (by linarith) hv (by rw [hC1]; exact hb1 t hPt ht) (by rw [hC1]; exact hb1 (v2 t) hPv hv1)
      (raw_ge_two (L := 0) (by simpa using ht) (by norm_num)) hkey hcost
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + 34 - ((68 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) - 1))
        = (2 : ℝ) ^ (50 : ℤ) := by congr 1
    rw [he] at h
    exact h
  have hb3 : ∀ t, P t → (2 : ℝ) ^ 43 ≤ t
      → (2 : ℝ) ^ (-342 : ℤ) * t ^ 8 ≤ cost3 t := by
    intro t hPt ht
    obtain ⟨hPv, hv1, hv, hkey, hcost⟩ := h3 t hPt ht
    have ht1 : 1 ≤ t := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) ht
    have h := stage_cost (me := 128) (fe := 87) (ce := 50) (d := 4)
      (C := C2) (by linarith) hv (by rw [hC2]; exact hb2 t hPt ht1) (by rw [hC2]; exact hb2 (v3 t) hPv hv1)
      (raw_ge_two (L := 43) ht (by norm_num)) hkey hcost
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + 50 - ((87 : ℕ) : ℤ) * ((4 : ℕ) : ℤ) - 1))
        = (2 : ℝ) ^ (-342 : ℤ) := by congr 1
    rw [he] at h
    exact h
  have hb4 : ∀ t, P t → (2 : ℝ) ^ 127 ≤ t
      → (2 : ℝ) ^ (-1774 : ℤ) * t ^ 16 ≤ cost4 t := by
    intro t hPt ht
    obtain ⟨hPv, hv43, hv, hkey, hcost⟩ := h4 t hPt ht
    have ht43 : (2 : ℝ) ^ 43 ≤ t :=
      le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) ht
    have h := stage_cost (me := 128) (fe := 84) (ce := -342) (d := 8)
      (C := C3) (lt_of_lt_of_le (pow_pos (by norm_num) 127) ht) hv (by rw [hC3]; exact hb3 t hPt ht43) (by rw [hC3]; exact hb3 (v4 t) hPv hv43)
      (raw_ge_two (L := 127) ht (by norm_num)) hkey hcost
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + (-342) - ((84 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) - 1))
        = (2 : ℝ) ^ (-1774 : ℤ) := by congr 1
    rw [he] at h
    exact h
  refine ⟨hb1, hb2, hb3, hb4, ?_⟩
  intro t hPt ht
  obtain ⟨hPv, hv127, hv, hkey⟩ := h5 t hPt ht
  have ht127 : (2 : ℝ) ^ 127 ≤ t :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) ht.le
  have h := stage_key (me := 128) (fe := 88) (ce := -1774) (d := 16)
    (C := C4) (lt_trans (pow_pos (by norm_num) 346) ht) hv (by rw [hC4]; exact hb4 t hPt ht127) (by rw [hC4]; exact hb4 (v5 t) hPv hv127)
    (raw_ge_two (L := 346) ht.le (by norm_num)) hkey
  have he : (2 : ℝ) ^ (((128 : ℕ) : ℤ) + (-1774) - ((88 : ℕ) : ℤ) * ((16 : ℕ) : ℤ) - 1)
      = (2 : ℝ) ^ (-3055 : ℤ) := by congr 1
  rwa [he] at h

/-- Helper upper bound, no-offer stages as explicit hypotheses. -/
theorem five_stage_upper {C0 C1 C2 C3 C4 key1 key2 key3 key4 key5
      cost1 cost2 cost3 cost4 : ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hC0 : C0 < (2 : ℝ) ^ (2121 : ℤ) * c ^ 1)
    (h0 : 0 ≤ C0) (h1n : 0 ≤ C1) (h2n : 0 ≤ C2) (h3n : 0 ≤ C3) (h4n : 0 ≤ C4)
    (hk1 : key1 = (2 : ℝ) ^ 72 * C0) (hc1 : cost1 = key1 ^ 2 + min c key1)
    (hk2 : key2 = (2 : ℝ) ^ 128 * C1) (hc2 : cost2 = key2 ^ 2 + min c key2)
    (hk3 : key3 = (2 : ℝ) ^ 128 * C2) (hc3 : cost3 = key3 ^ 2 + min c key3)
    (hk4 : key4 = (2 : ℝ) ^ 128 * C3) (hc4 : cost4 = key4 ^ 2 + min c key4)
    (hk5 : key5 = (2 : ℝ) ^ 128 * C4)
    (hC1 : C1 = cost1) (hC2 : C2 = cost2) (hC3 : C3 = cost3) (hC4 : C4 = cost4) :
    key5 < (2 : ℝ) ^ (37023 : ℤ) * c ^ 16 := by
  have hb1 : cost1 < (2 : ℝ) ^ (4387 : ℤ) * c ^ 2 := by
    have h := stage_cost_upper (me := 72) (ce := 2121) (d := 1) hc (by norm_num)
      (by norm_num) h0 hC0 hk1 hc1
    have he : (2 : ℝ) ^ (2 * (((72 : ℕ) : ℤ) + 2121) + 1) = (2 : ℝ) ^ (4387 : ℤ) := by
      congr 1
    rw [he] at h
    exact h
  have hb2 : cost2 < (2 : ℝ) ^ (9031 : ℤ) * c ^ 4 := by
    have h := stage_cost_upper (me := 128) (ce := 4387) (d := 2) hc (by norm_num)
      (by norm_num) h1n (by rw [hC1]; exact hb1) hk2 hc2
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + 4387) + 1) = (2 : ℝ) ^ (9031 : ℤ) := by
      congr 1
    rw [he] at h
    exact h
  have hb3 : cost3 < (2 : ℝ) ^ (18319 : ℤ) * c ^ 8 := by
    have h := stage_cost_upper (me := 128) (ce := 9031) (d := 4) hc (by norm_num)
      (by norm_num) h2n (by rw [hC2]; exact hb2) hk3 hc3
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + 9031) + 1) = (2 : ℝ) ^ (18319 : ℤ) := by
      congr 1
    rw [he] at h
    exact h
  have hb4 : cost4 < (2 : ℝ) ^ (36895 : ℤ) * c ^ 16 := by
    have h := stage_cost_upper (me := 128) (ce := 18319) (d := 8) hc (by norm_num)
      (by norm_num) h3n (by rw [hC3]; exact hb3) hk4 hc4
    have he : (2 : ℝ) ^ (2 * (((128 : ℕ) : ℤ) + 18319) + 1) = (2 : ℝ) ^ (36895 : ℤ) := by
      congr 1
    rw [he] at h
    exact h
  have h := mul_lt_mul_of_pos_left (show C4 < (2 : ℝ) ^ (36895 : ℤ) * c ^ 16 by rw [hC4]; exact hb4) (pow_pos (by norm_num : (0 : ℝ) < 2) 128)
  rw [← hk5] at h
  have heq : (2 : ℝ) ^ 128 * ((2 : ℝ) ^ (36895 : ℤ) * c ^ 16)
      = (2 : ℝ) ^ (37023 : ℤ) * c ^ 16 := by
    rw [← zpow_natCast (2 : ℝ) 128, ← mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
  rwa [heq] at h

#print axioms five_stage_lower
#print axioms five_stage_upper

end IteratedBidderFiveStage
