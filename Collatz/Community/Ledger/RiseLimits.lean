import Collatz.Community.Ledger.RiseSpacing

namespace CollatzConjecture.RiseStop

open RiseShadow RiseSpacing

private theorem excess {q : ℕ} {w : List Bool}
    (gain : (2:ℝ)^w.length * 3^q < 3^w.count true * 2^q) :
    q < w.count true := by
  by_contra! low
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le low
  rw [pow_add, pow_add] at gain
  apply gain.not_ge
  have count : w.count true ≤ w.length := by
    rw [← List.count_false_add_count_true w]
    omega
  calc
    _ ≤ (3:ℝ)^w.count true * (2^w.length * 3^d) := by
      gcongr <;> norm_num
    _ = _ := by ring

private theorem extend {q : ℕ} {A : ℝ} {w : List Bool} (b : Bool)
    (prev : Before q A w)
    (last : (3:ℝ)^w.count true * 2^q ≤ 2^w.length * 3^q * A) :
    Before q A (w ++ [b]) := by
  intro u v eq
  rcases List.eq_nil_or_concat v with rfl | ⟨t,a,rfl⟩
  · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
    exact last
  rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
  exact prev _ _ (List.append_singleton_inj.mp eq).1

private theorem dichotomy {mq q y : ℕ} {w : List Bool} {A : ℝ}
    (hA : 1 ≤ A) (path : Run mq w y) :
    (Before q A w ∧ (3:ℝ)^w.count true * 2^q ≤ 2^w.length * 3^q * A) ∨
    ∃ p t x, w = p ++ t ∧ Run mq p x ∧ q < p.count true ∧
      (2:ℝ)^p.length * 3^q * A < 3^p.count true * 2^q ∧
      (2:ℝ) * (3^p.count true * 2^q) ≤ 3 * (2^p.length * 3^q * A) ∧
      Before q A p := by
  induction path with
  | nil =>
    left
    refine ⟨by simp [Before], ?_⟩
    simp only [List.count_nil, List.length_nil, pow_zero, one_mul]
    exact (show (2:ℝ)^q ≤ 3^q by gcongr; norm_num).trans
      (le_mul_of_one_le_right (by positivity) hA)
  | @double w x _ ih =>
    rcases ih with ⟨prev, last⟩ | ⟨p, t, z, eq, rest⟩
    · left
      refine ⟨extend _ prev last, ?_⟩
      simp only [List.count_append, List.length_append, List.length_singleton,
        show [false].count true = 0 by decide, Nat.add_zero, pow_succ]
      linarith only [last, show (0:ℝ) ≤ 3^w.count true * 2^q by positivity]
    · exact .inr ⟨p, t ++ [false], z, by simp [eq], rest⟩
  | @inverseOdd w x y prior edge ih =>
    rcases ih with ⟨prev, last⟩ | ⟨p, t, z, eq, rest⟩
    · have cap := extend true prev last
      rcases le_or_gt ((3:ℝ)^(w ++ [true]).count true * 2^q)
          (2^(w ++ [true]).length * 3^q * A) with le | gt
      · exact .inl ⟨cap, le⟩
      right
      refine ⟨w ++ [true], [], y, by simp, .inverseOdd prior edge,
        excess ((le_mul_of_one_le_right (by positivity) hA).trans_lt gt), gt, ?_, cap⟩
      simp only [List.count_append, List.length_append, List.length_singleton,
        show [true].count true = 1 by decide, pow_succ]
      linarith only [last]
    · exact .inr ⟨p, t ++ [true], z, by simp [eq], rest⟩

theorem crossing {mq m q y : ℕ} {w : List Bool} {A : ℝ}
    (hA : 1 ≤ A) (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (room : A * (2*y + w.count true) < 2*m) :
    ∃ p t x, w = p ++ t ∧ Run mq p x ∧ q < p.count true ∧
      (2:ℝ)^p.length * 3^q * A < 3^p.count true * 2^q ∧
      (2:ℝ) * (3^p.count true * 2^q) ≤ 3 * (2^p.length * 3^q * A) ∧
      Before q A p := by
  rcases dichotomy (q := q) hA path with ⟨prev, last⟩ | done
  · have cost := (budget rise path prev).2
    push_cast at cost
    have bound := mul_le_mul_of_nonneg_right last (show (0:ℝ) ≤ y by positivity)
    have lt := mul_lt_mul_of_pos_left room (show (0:ℝ) < 2^w.length * 3^q by positivity)
    linarith only [cost, bound, lt]
  · exact done

theorem stop {mq m q y : ℕ} {w : List Bool}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (room : 2*y + w.count true < 2*m) :
    ∃ p t x, w = p ++ t ∧ Run mq p x ∧ q < p.count true ∧
      2^p.length * 3^q ≤ 3^p.count true * 2^q ∧
      3^p.count true * 2^q ≤ 2 * 2^p.length * 3^q ∧ Before q 1 p := by
  obtain ⟨p,t,x,eq,run,cnt,lo,hi,cap⟩ :=
    crossing (A := 1) le_rfl rise path (by rw [one_mul]; exact_mod_cast room)
  rw [mul_one] at lo hi
  refine ⟨p,t,x,eq,run,cnt,?_,?_,cap⟩
  · exact_mod_cast lo.le
  · suffices (3:ℝ)^p.count true * 2^q ≤ 2 * 2^p.length * 3^q by exact_mod_cast this
    linarith only [hi, show (0:ℝ) ≤ 2^p.length * 3^q by positivity]

theorem fits {M m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u) (hq : q ≤ 4*M+82)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cap : 10*w.count true ≤ 10*q + 11*M) :
    ∃ p t x, w = p ++ t ∧ Run mq p x ∧ q < p.count true ∧
      2^p.length * 3^q ≤ 3^p.count true * 2^q ∧
      3^p.count true * 2^q ≤ 2 * 2^p.length * 3^q ∧ Before q 1 p := by
  apply stop rise path
  have big := (show 4*M+82 < 2^(4*M+82) from Nat.lt_two_pow_self).trans_le
    (Nat.le_mul_of_pos_right _ hu)
  omega

end CollatzConjecture.RiseStop

namespace CollatzConjecture.RiseHeightRate

open Real

noncomputable section

def mu : ℝ := 1.641794
def v : ℝ := 0.088193
def lam : ℝ := log 3 / log 2
def beta : ℝ := lam - 1
def U : ℝ := log (mu / (mu-1))
def V : ℝ := log (1+v)
def W : ℝ := log ((1+v)/v)
def L : ℝ := V + beta * W

private theorem log_bounds {x a b : ℝ} (z : ℝ) (hz : |z| < 1)
    (eq : x = (1+z)/(1-z))
    (lo : a/2 ≤ z + z^3/3 + z^5/5 - |z|^7/(1-z^2))
    (hi : z + z^3/3 + z^5/5 + |z|^7/(1-z^2) ≤ b/2) :
    a ≤ log x ∧ log x ≤ b := by
  have h := abs_le.mp (sum_range_sub_log_div_le hz 3)
  rw [← eq] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1, h.2, lo, hi]

private theorem log_mu : 0.49578954 ≤ log mu ∧ log mu ≤ 0.49578955 := by
  have h : 0.027458597 ≤ log (3^3/(2^4*mu)) ∧ log (3^3/(2^4*mu)) ≤ 0.027458598 := by
    apply log_bounds (22853/1664647) <;> norm_num [mu]
  have hm : mu ≠ 0 := by norm_num [mu]
  rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) hm, log_pow, log_pow] at h
  norm_num at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

private theorem U_bounds : 0.93927744 ≤ U ∧ U ≤ 0.93927745 := by
  have h : 0.041551807 ≤ log (2^3/(3*(mu/(mu-1)))) ∧
      log (2^3/(3*(mu/(mu-1)))) ≤ 0.041551808 := by
    apply log_bounds (104485/5029867) <;> norm_num [mu]
  have hm : mu/(mu-1) ≠ 0 := by norm_num [mu]
  rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) hm, log_pow] at h
  norm_num at h
  unfold U
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

private theorem V_bounds : 0.08451852 ≤ V ∧ V ≤ 0.08451853 := by
  unfold V
  apply log_bounds (88193/2088193) <;> norm_num [v]

private theorem W_bounds : 2.51274620 ≤ W ∧ W ≤ 2.51274621 := by
  have h : 0.027839556 ≤ log (((1+v)/v)/(3*2^2)) ∧
      log (((1+v)/v)/(3*2^2)) ≤ 0.027839557 := by
    apply log_bounds (9959/715503) <;> norm_num [v]
  rw [log_div (by norm_num [v]) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num at h
  unfold W
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

theorem lam_bounds : 1.58496249 ≤ lam ∧ lam ≤ 1.58496251 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold lam
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

theorem entropy : log mu + (mu-1) * U < log 3 := by
  have h := log_mu.2
  unfold mu at h ⊢
  linarith only [h, U_bounds.2, log_three_gt_d9]

theorem root_lower {x : ℝ} (hx : 1 < x)
    (he : log x + (x-1)*log (x/(x-1)) = log 3) : mu ≤ x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hm0 : 0 < mu := by norm_num [mu]
  have hm1 : 0 < mu-1 := by norm_num [mu]
  have h₁ := log_le_sub_one_of_pos (show 0 < x/mu by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < x/(x-1)/(mu/(mu-1)) by positivity)) hx1.le
  rw [log_div hx0.ne' hm0.ne'] at h₁
  rw [log_div (by positivity) (by positivity)] at h₂
  have h₃ : x/mu - 1 + (x-1)*(x/(x-1)/(mu/(mu-1)) - 1) = 0 := by
    field_simp
    ring
  by_contra! h
  have h₄ := mul_lt_mul_of_pos_right h (show 0 < U by linarith [U_bounds.1])
  have h₅ := entropy
  unfold U at h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,he]

private theorem L_bounds : 1.55438078 ≤ L ∧ L ≤ 1.55438087 := by
  have hb : 0.58496249 ≤ beta ∧ beta ≤ 0.58496251 := by
    unfold beta
    constructor <;> linarith [lam_bounds.1,lam_bounds.2]
  have h₁ := mul_le_mul hb.1 W_bounds.1 (by norm_num) (by linarith [hb.1])
  have h₂ := mul_le_mul hb.2 W_bounds.2 (by linarith [W_bounds.1]) (by norm_num)
  unfold L
  constructor <;> linarith only [V_bounds.1,V_bounds.2,h₁,h₂]

private theorem denom_eq (x : ℝ) : L + (x-lam)*W = V + (x-1)*W := by
  unfold L beta
  ring

private theorem denom {x : ℝ} (hx : mu ≤ x) : 1 ≤ L + (x-lam)*W := by
  unfold mu at hx
  have h := mul_nonneg (show 0 ≤ x-1.641794 by linarith) (show 0 ≤ W by linarith [W_bounds.1])
  rw [denom_eq]
  linarith only [h,V_bounds.1,W_bounds.1]

private theorem slope {x : ℝ} (hx : mu ≤ x) : lam*(log 3/x) ≤ L := by
  unfold mu at hx
  have hx0 : 0 < x := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hx0]
  have h₁ := mul_le_mul lam_bounds.2 log_three_lt_d9.le (log_pos (by norm_num)).le (by norm_num)
  have h₂ := mul_le_mul L_bounds.1 hx (by norm_num) (by linarith [L_bounds.1])
  linarith only [h₁,h₂]

private theorem endpoint {x : ℝ} (hx : mu ≤ x) :
    1.1*L - beta/10*W - (log 3/x)/10 ≤ 0.8814116*(L + (x-lam)*W) := by
  have hm : 0 < mu := by norm_num [mu]
  have hx0 : 0 < x := hm.trans_le hx
  have bound : log 3 ≤ x*mu := by
    have h := mul_le_mul_of_nonneg_right hx hm.le
    unfold mu at h ⊢
    linarith only [h,log_three_lt_d9]
  have inverse : log 3/mu - log 3/x ≤ x-mu := by
    rw [div_sub_div _ _ hm.ne' hx0.ne', div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hx)]
  have step := mul_le_mul_of_nonneg_left W_bounds.1 (sub_nonneg.mpr hx)
  rw [denom_eq]
  have hb : 0.58496249 ≤ beta := by unfold beta; linarith only [lam_bounds.1]
  have hw := mul_le_mul hb W_bounds.1 (by norm_num) (by linarith [hb])
  have hll : 0.66915355 ≤ log 3/mu := by
    rw [le_div_iff₀ hm]
    unfold mu
    linarith only [log_three_gt_d9]
  unfold mu at hx step inverse hll
  linarith only [hx, inverse, step, hw, hll, L_bounds.2,V_bounds.1,W_bounds.1]

theorem equation {x M t d ε : ℝ} (hx : mu ≤ x) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (ht : t ≤ M/10)
    (cost : d*(L + (x-lam)*W) ≤
      (M+t)*L - t*(lam*(log 3/x)) - beta*M/10*(W-log 3/x) + ε) :
    d ≤ 0.8814116*M + ε := by
  have h₁ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (slope hx))
  have h₂ := mul_le_mul_of_nonneg_left (endpoint hx) hM
  have h₃ := mul_le_mul_of_nonneg_left (denom hx) hε
  apply le_of_mul_le_mul_right _ (show 0 < L + (x-lam)*W by linarith [denom hx])
  unfold beta at cost h₂
  linarith only [h₁,h₂,h₃,cost]

theorem from_second {x t δ : ℝ} (hx : 1 < x)
    (he : log x + (x-1)*log (x/(x-1)) = log 3) (ht : t ≤ 0.1)
    (cost : δ*(L + (x-lam)*W) ≤
      (1+t)*L - t*(lam*log 3/x) - beta/10*(W-log 3/x)) :
    δ ≤ 0.881412 := by
  have h := equation (root_lower hx he) (M := 1) (t := t) (d := δ) (ε := 0)
    (by norm_num) (by norm_num) (by linarith)
    (by rw [← mul_div_assoc, mul_one, add_zero]; exact cost)
  linarith only [h]

theorem chunks {M t d a J b p ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (ht : t ≤ M/10)
    (ha : d - (lam*t - beta*M/10)/mu - ε ≤ a)
    (hJ : mu*d + beta*M/10 - lam*t - ε ≤ J)
    (hb : M+t-d-ε ≤ b) (hp : p ≤ lam*M+ε)
    (cost : d*log 3 ≤ a*log mu + (J-a)*U + b*V + (p-J-b)*W + ε) :
    d ≤ 0.8814116*M + 8*ε := by
  have hm : 0 < mu := by norm_num [mu]
  have hlam : 0 ≤ lam := by linarith [lam_bounds.1]
  by_cases h : d ≤ 0.1*M
  · linarith only [h,hM,hε]
  have hcut : 0 ≤ d - (lam*t - beta*M/10)/mu := by
    rw [sub_nonneg,div_le_iff₀ hm]
    unfold beta
    have adv := mul_le_mul_of_nonneg_left ht hlam
    have h' := mul_le_mul_of_nonneg_right (le_of_not_ge h) hm.le
    unfold mu at h' ⊢
    linarith only [adv,h',hM]
  have ha' := mul_le_mul_of_nonpos_right ha
    (show log mu - U ≤ 0 by linarith only [log_mu.2,U_bounds.1])
  have hJ' := mul_le_mul_of_nonpos_right hJ
    (show U-W ≤ 0 by linarith only [U_bounds.2,W_bounds.1])
  have hb' := mul_le_mul_of_nonpos_right hb
    (show V-W ≤ 0 by linarith only [V_bounds.2,W_bounds.1])
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ W by linarith only [W_bounds.1])
  have herr := mul_le_mul_of_nonneg_left
    (show 1 - log mu - V + 3*W ≤ 8 by linarith only [log_mu.1,V_bounds.1,W_bounds.2]) hε
  have he := mul_le_mul_of_nonneg_left entropy.le hcut
  have heq : (lam*t - beta*M/10)/mu * mu * U = (lam*t - beta*M/10)*U := by
    rw [div_mul_cancel₀ _ hm.ne']
  have hg : (lam*t - beta*M/10)/mu * log 3 = (lam*t - beta*M/10)*(log 3/mu) := by ring
  apply equation (x := mu) le_rfl hM (by positivity) ht
  unfold L
  unfold beta at ha' hJ' he heq hg ⊢
  linarith only [cost,ha',hJ',hb',hp',herr,he,heq,hg]

theorem binomial {M t d ε : ℝ} {r₁ b₁ r₂ b₂ : ℕ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (ht : t ≤ M/10)
    (ha : d - (lam*t - beta*M/10)/mu - ε ≤ r₁)
    (hJ : mu*d + beta*M/10 - lam*t - ε ≤ (r₁:ℝ)+b₁)
    (hb : M+t-d-ε ≤ r₂) (hp : (r₁:ℝ)+b₁+r₂+b₂ ≤ lam*M+ε)
    (hcost : d*log 3 ≤ log ((r₁+b₁).choose r₁ : ℝ) + log ((r₂+b₂).choose r₂ : ℝ) + ε) :
    d ≤ 0.8814116*M + 8*ε := by
  have h₁ := RiseBinomial.tangent r₁ b₁ (μ := mu) (by norm_num [mu])
  have h₂ := RiseBinomial.tangent r₂ b₂ (μ := 1+v) (by norm_num [v])
  rw [add_sub_cancel_left] at h₂
  apply chunks hM hε ht ha hJ hb hp
  unfold U V W
  linarith only [h₁,h₂,hcost]

end

end CollatzConjecture.RiseHeightRate

namespace CollatzConjecture.RiseChunks

open RiseHeightRate Real

def Price (q l : ℕ) (ε : ℝ) (w : List Bool) : Prop :=
  ∀ c t : List Bool, w = c ++ t → c.count true ≤ q+l →
    mu*((c.count true:ℝ)-q) + beta*q ≤ (c.length:ℝ)-q + ε

def Good (M r l : ℕ) (ε : ℝ) (a c b f : ℕ) : Prop :=
  (l:ℝ) - (lam*((r:ℝ)-M) - beta*M/10)/mu - ε ≤ a ∧
  mu*l + beta*M/10 - lam*((r:ℝ)-M) - ε ≤ (a:ℝ)+c ∧
  (r:ℝ)-l-ε ≤ b ∧ (a:ℝ)+c+b+f ≤ lam*M+ε

theorem Good.bound {M r l a c b f : ℕ} {ε : ℝ}
    (good : Good M r l ε a c b f) (small : 1000*ε ≤ M) : a+c+b+f ≤ 2*M := by
  suffices (a:ℝ)+c+b+f ≤ 2*M by exact_mod_cast this
  have m := Nat.cast_nonneg (α := ℝ) M
  linarith only [good.2.2.2, small, mul_le_mul_of_nonneg_right lam_bounds.2 m, m]

theorem Good.binomial {M r l a c b f : ℕ} {ε : ℝ}
    (good : Good M r l ε a c b f) (hε : 0 ≤ ε) (cap : 10*r ≤ 11*M)
    (cost : l*log 3 ≤ log ((a+c).choose a:ℝ) + log ((b+f).choose b:ℝ) + ε) :
    (l:ℝ) ≤ 0.8814116*M + 8*ε := by
  have bound : 10*(r:ℝ) ≤ 11*M := by exact_mod_cast cap
  exact RiseHeightRate.binomial (M := M) (t := (r:ℝ)-M) (Nat.cast_nonneg M) hε
    (by linarith only [bound]) good.1 good.2.1 (by linarith only [good.2.2.1])
    good.2.2.2 cost

theorem length_bound {q r : ℕ} {w : List Bool}
    (cnt : w.count true = q+r) (gain : 2^w.length*3^q ≤ 3^w.count true*2^q) :
    (w.length:ℝ)-q ≤ lam*r := by
  rw [cnt] at gain
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := log_le_log (by positivity)
    (show (2:ℝ)^w.length*3^q ≤ 3^(q+r)*2^q by exact_mod_cast gain)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, Nat.cast_add] at h
  unfold lam
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith only [h]

theorem length_nat {M q r : ℕ} {w : List Bool}
    (cnt : w.count true = q+r) (cap : 10*r ≤ 11*M)
    (gain : 2^w.length*3^q ≤ 3^w.count true*2^q) : w.length ≤ q+2*M := by
  suffices (w.length:ℝ) ≤ q+2*(M:ℝ) by exact_mod_cast this
  have hr : 10*(r:ℝ) ≤ 11*M := by exact_mod_cast cap
  have m := Nat.cast_nonneg (α := ℝ) M
  have bound := mul_le_mul_of_nonneg_right lam_bounds.2 (Nat.cast_nonneg r)
  linarith only [length_bound cnt gain, hr, m, bound]

private theorem cut_odd {w : List Bool} {n : ℕ} (enough : n ≤ w.count true) :
    ∃ u b : List Bool, w = u ++ b ∧ u.count true = n := by
  induction w generalizing n with
  | nil => exact ⟨[], [], rfl, by symm; simpa using enough⟩
  | cons e w ih =>
    cases n with
    | zero => exact ⟨[], _, rfl, rfl⟩
    | succ n =>
      cases e with
      | false =>
        simp at enough
        obtain ⟨u, b, rfl, hu⟩ := ih enough
        exact ⟨false :: u, b, rfl, by simp [hu]⟩
      | true =>
        simp at enough
        obtain ⟨u, b, rfl, hu⟩ := ih enough
        exact ⟨true :: u, b, rfl, by simp [hu]⟩

private theorem count_cast (w : List Bool) :
    (w.count true:ℝ) + w.count false = w.length := by
  exact_mod_cast List.count_true_add_count_false w

theorem split {M q r l : ℕ} {ε : ℝ} {w : List Bool}
    (hq : M ≤ 10*q) (cnt : w.count true = q+r) (cap : 10*r ≤ 11*M)
    (gain : 2^w.length*3^q ≤ 3^w.count true*2^q) (price : Price q l ε w)
    (deep : 0.8814116*(M:ℝ) < l) (_hl : l ≤ M) (one : 1 ≤ ε) (small : 1000*ε ≤ M) :
    M < r ∧ ∃ f a b : List Bool, w = f ++ a ++ b ∧
      f.length = q+⌊lam*((r:ℝ)-M)⌋₊ ∧
      Good M r l ε (a.count true) (a.count false) (b.count true) (b.count false) := by
  have len := length_bound cnt gain
  have budget : lam * r ≤ 1.59*(r:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [lam_bounds.2]) (Nat.cast_nonneg r)
  have shift : beta*M/10 ≤ beta*q := by
    have hq' : (M:ℝ) ≤ 10*q := by exact_mod_cast hq
    have pos : 0 ≤ beta := by unfold beta; linarith only [lam_bounds.1]
    linarith only [mul_le_mul_of_nonneg_left hq' pos]
  have lo : 0.058 * M ≤ beta*q := by
    apply le_trans _ shift
    have bound : 0.58 ≤ beta := by unfold beta; linarith only [lam_bounds.1]
    linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg M)]
  have reach : l ≤ r := by
    by_contra! h
    have hw := price w [] (by simp) (by omega)
    rw [cnt, Nat.cast_add] at hw
    unfold mu at hw
    linarith only [hw, len, budget, lo, one, small, Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨u,b,rfl,cu⟩ := cut_odd (w := w) (n := q+l) (by omega)
  have upper := price u b rfl cu.le
  rw [cu, Nat.cast_add] at upper
  rw [List.length_append, Nat.cast_add] at len
  rw [List.count_append, cu] at cnt
  have tail : (l:ℝ) + b.count true = r := by
    exact_mod_cast (show l + b.count true = r by omega)
  have hr : M < r := by
    by_contra! bad
    have bad' : (r:ℝ) ≤ M := by exact_mod_cast bad
    have short : (b.count true:ℝ) ≤ b.length := by
      exact_mod_cast (show b.count true ≤ b.length by
        have := List.count_true_add_count_false b
        omega)
    unfold mu at upper
    linarith only [upper, len, budget, lo, deep, small, bad', short, tail, one]
  refine ⟨hr, ?_⟩
  let P := ⌊lam*((r:ℝ)-M)⌋₊
  have rat : (M:ℝ) < r := by exact_mod_cast hr
  have pos : 0 < lam := by linarith only [lam_bounds.1]
  have below : (P:ℝ) ≤ lam*((r:ℝ)-M) :=
    Nat.floor_le (mul_nonneg pos.le (sub_nonneg.mpr rat.le))
  have above : lam*((r:ℝ)-M) < (P:ℝ)+1 := Nat.lt_floor_add_one _
  have enough : q+P ≤ u.length := by
    have rate : 10*(r:ℝ) ≤ 11*M := by exact_mod_cast cap
    have bound := mul_le_mul_of_nonneg_right lam_bounds.2 (sub_nonneg.mpr rat.le)
    unfold mu at upper
    suffices (q:ℝ) + P ≤ u.length by exact_mod_cast this
    linarith only [upper, lo, below, rate, bound, deep, small, one]
  obtain ⟨f,a,rfl,flen⟩ : ∃ f a : List Bool, u = f ++ a ∧ f.length = q+P :=
    ⟨u.take (q+P), u.drop (q+P), (List.take_append_drop _ _).symm,
      List.length_take.trans (min_eq_left enough)⟩
  refine ⟨f,a,b,rfl,flen,?_⟩
  rw [List.count_append] at cu
  have fc : (f.count true:ℝ) + a.count true = (q:ℝ) + l := by exact_mod_cast cu
  have front := price f (a ++ b) (List.append_assoc _ _ _) (by omega)
  rw [flen, Nat.cast_add] at front
  rw [List.length_append, flen, Nat.cast_add, Nat.cast_add] at upper len
  refine ⟨?_,?_,?_,?_⟩
  · rw [sub_right_comm, sub_le_comm, le_div_iff₀ (by norm_num [mu] : 0 < mu)]
    unfold mu at front ⊢
    linarith only [front, below, shift, fc, one]
  · linarith only [upper, below, shift, count_cast a]
  · linarith only [tail, one]
  · linarith only [len, above, count_cast a, count_cast b, one]

end CollatzConjecture.RiseChunks

namespace CollatzConjecture.RiseRegularPrice

open Real RiseShadow RiseEntropy RiseHeightRate

private theorem head_left {c t : List Bool} (h : (c ++ t).head? ≠ some true) :
    c.head? ≠ some true := by
  cases c <;> simp_all

private theorem initial {q mq X x : ℕ} {c : List Bool}
    (rise : 2^q*(mq+1) = 3^q*X) (path : Run mq c x)
    (hd : c.head? ≠ some true) (hc : c.count true ≤ q) : Valid c := by
  have cop := ((show Nat.Coprime 3 2 by decide).pow_left q).pow_right q
  have dv : 3^q ∣ mq+1 := cop.dvd_of_dvd_mul_left ⟨X,rise⟩
  obtain ⟨v,hv⟩ := dvd_trans (Nat.pow_dvd_pow 3 hc) dv
  exact (path.project hd hv).1

private theorem at_split {l q mq X x z : ℕ} {p s : List Bool}
    (rise : 2^q*(mq+1) = 3^q*X) (pre : Run mq p x) (post : Run x s z)
    (pos : 1 ≤ q) (hd : p.head? ≠ some true) (hp : p.count true = q) :
    Cloud l (p.count false) (s.count true) (s.count false) q (X%3^l) := by
  cases X with
  | zero => simp at rise
  | succ m =>
    obtain ⟨valid,eq⟩ := (transfer_cleared (m := m) hd (by rw [hp]; exact rise)).mp pre
    have ne : p ≠ [] := by rintro rfl; simp at hp; omega
    exact ⟨_,s,valid.positive ne,RisePolynomial.dist_bound valid rfl hp.ge,rfl,rfl,
      Nat.mod_lt _ (by positivity),m+1,x,z,rfl,eq,post⟩

theorem all_prefixes {H l C q mq y u : ℕ} {w : List Bool} {ε E : ℝ}
    (rise : 2^q*(mq+1) = 3^q*(2^H*u)) (path : Run mq w y)
    (pos : 1 ≤ q) (hd : w.head? = some false) (hlen : w.length ≤ C) (_hq : q ≤ C)
    (e0 : 0 ≤ E)
    (slack : E/log (mu/(mu-1)) + log (C+1:ℝ)/log 2 ≤ ε)
    (large : ∀ a r b : ℕ, a ≤ C → r ≤ C → b ≤ C →
      Cloud l a r b q ((2^H*u)%3^l) → ∃ V : Finset ℕ, V.Nonempty ∧
        (∀ v ∈ V, Cloud l a r b q v) ∧ l*log 3 ≤ log (V.card:ℝ) + E) :
    RiseChunks.Price q l ε w := by
  have allowance (a : ℕ) (ha : a ≤ C) :
      E/log (mu/(mu-1)) + log (a+1:ℝ)/log 2 ≤ ε := by
    refine le_trans (add_le_add le_rfl ?_) slack
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ha 1)) (log_pos (by norm_num)).le
  rintro c t rfl hc
  obtain ⟨z, pc, _⟩ := RiseSpacing.split_at path
  have head : c.head? ≠ some true := head_left (t := t) (by simp [hd])
  rw [List.length_append] at hlen
  by_cases low : c.count true ≤ q
  · have hμ : lam ≤ mu := lam_bounds.2.trans (by norm_num [mu])
    have h := before_split hμ (initial rise pc head low) low
    have nonneg : 0 ≤ E/log (mu/(mu-1)) :=
      div_nonneg e0 (log_pos (by norm_num [mu])).le
    have ha : c.count false ≤ C := by
      have := List.count_false_add_count_true c
      omega
    unfold beta lam
    linarith only [h, nonneg, allowance _ ha]
  obtain ⟨p,s,x,rfl,hp,pre,post⟩ := RiseCount.split_run pc (le_of_not_ge low)
  rw [List.count_append, hp] at hc
  rw [List.length_append] at hlen
  have ha : p.count false ≤ C := by have := List.count_false_add_count_true p; omega
  have hs := List.count_true_add_count_false s
  obtain ⟨V,hV,mem,mass⟩ := large _ _ _ ha (by omega) (by omega)
    (at_split rise pre post pos (head_left head) hp)
  have h := price (μ := mu) (E := E) (by norm_num [mu]) (by norm_num [mu]) entropy.le
    (by omega) mem hV (by linarith only [mass])
  rw [List.count_append, hp, List.length_append,
    ← List.count_false_add_count_true p, hp, ← hs]
  push_cast
  unfold beta lam
  linarith only [h, allowance _ ha]

end CollatzConjecture.RiseRegularPrice

namespace CollatzConjecture.RiseType

open Finset Real RiseShadow RiseSpacing RiseEntropy

def Group (M H r P r₁ b₁ r₂ b₂ w : ℕ) : Prop :=
  0 < w ∧ w < 3^M ∧ ∃ (q mq y : ℕ) (p a b : List Bool),
    q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*w) ∧ Run mq (p++a++b) y ∧
    p.length = q+P ∧ (p++a++b).count true = q+r ∧ Before q 1 (p++a++b) ∧
    a.count true = r₁ ∧ a.count false = b₁ ∧ b.count true = r₂ ∧ b.count false = b₂

theorem count {M H r P g r₁ b₁ r₂ b₂ : ℕ} {U : Finset ℕ}
    (hg : 0 < g)
    (gap : Spacing M H r P g (1 + 1/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, Group M H r P r₁ b₁ r₂ b₂ w) :
    U.card ≤ (r₁+b₁).choose r₁ * (r₂+b₂).choose r₂ * (1 + 3^M/g) := by
  classical
  let I := words r₁ b₁ ×ˢ words r₂ b₂
  let F (s : List Bool × List Bool) := U.filter fun w =>
    0 < w ∧ w < 3^M ∧ ∃ (q mq y : ℕ) (a : List Bool),
      q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*w) ∧ Run mq a y ∧
      q+P ≤ a.length ∧ a.drop (q+P) = s.1 ++ s.2 ∧
      a.count true = q+r ∧ Before q 1 a
  have cover : U ⊆ I.biUnion F := by
    intro w hw
    obtain ⟨pos,lt,q,mq,y,p,a,b,qH,rise,run,len,cnt,cap,at',af,bt,bf⟩ := hU w hw
    refine mem_biUnion.mpr ⟨(a,b), mem_product.mpr
      ⟨mem_words.mpr ⟨at',af⟩, mem_words.mpr ⟨bt,bf⟩⟩, mem_filter.mpr
      ⟨hw,pos,lt,q,mq,y,p++a++b,qH,rise,run,?_,?_,cnt,cap⟩⟩
    · simp only [List.length_append]
      omega
    · rw [List.append_assoc]
      exact List.drop_left' len
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  refine (sum_le_card_nsmul _ _ (1 + 3^M/g) ?_).trans ?_
  · intro s _
    exact count_stopped (A := 1) (t := s.1++s.2) hg (by norm_num) gap
      (fun w hw => (mem_filter.mp hw).2)
  · unfold I
    rw [card_product,card_words,card_words,smul_eq_mul]

theorem log_cost {M H r P g r₁ b₁ r₂ b₂ : ℕ} {U : Finset ℕ} {l E ε : ℝ}
    (hg : 0 < g)
    (gap : Spacing M H r P g (1 + 1/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, Group M H r P r₁ b₁ r₂ b₂ w)
    (hne : U.Nonempty) (hl : l*log 3 ≤ log (U.card:ℝ) + E)
    (he : E + log ((1 + 3^M/g : ℕ):ℝ) ≤ ε) :
    l*log 3 ≤ log ((r₁+b₁).choose r₁ : ℝ) + log ((r₂+b₂).choose r₂ : ℝ) + ε := by
  have h₁ : 0 < ((r₁+b₁).choose r₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h₂ : 0 < ((r₂+b₂).choose r₂ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h₃ : 0 < ((1 + 3^M/g : ℕ):ℝ) := by positivity
  have hu : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have h := log_le_log hu (show (U.card:ℝ) ≤
      ((r₁+b₁).choose r₁ : ℝ) * ((r₂+b₂).choose r₂ : ℝ) * ((1 + 3^M/g : ℕ):ℝ)
    by exact_mod_cast count hg gap hU)
  rw [log_mul (by positivity) h₃.ne', log_mul h₁.ne' h₂.ne'] at h
  linarith only [h,hl,he]

end CollatzConjecture.RiseType

namespace CollatzConjecture.RiseSlack

open Real Filter RiseHeightRate

noncomputable section

def budget (M : ℕ) : ℝ := 16*log 3 + log (2*(10*(M:ℝ)+1)^5)

def toll (M : ℕ) : ℝ := (M:ℝ)/20000000

private theorem double_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 1/2 ≤ y) :
    x / y ≤ 2*x := by
  rw [div_le_iff₀ (by linarith : 0 < y)]
  linarith only [mul_le_mul_of_nonneg_left hy hx]

theorem room {M : ℕ} (hM : 20000000000 ≤ M) :
    16 ≤ M ∧ 1 ≤ toll M ∧ 0 ≤ budget M ∧
      budget M / log (mu/(mu-1)) + log (10*(M:ℝ)+1) / log 2 ≤ toll M ∧
      budget M ≤ toll M / 2 := by
  have hm : 20000000000 ≤ (M:ℝ) := by exact_mod_cast hM
  have h₂ : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hu : 1/2 ≤ log (mu/(mu-1)) :=
    h₂.trans (log_le_log (by norm_num) (by norm_num [mu]))
  have hn : 0 ≤ log (10*(M:ℝ)+1) := log_nonneg (by linarith only [hm])
  have hb : budget M = 16*log 3 + log 2 + 5*log (10*(M:ℝ)+1) := by
    unfold budget
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    ring
  have hp : 0 ≤ budget M := by linarith only [hb,hn,h₂,log_three_gt_d9]
  have ht := log_le_sub_one_of_pos (show 0 < (10*(M:ℝ)+1)/2^40 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at ht
  norm_num at ht
  refine ⟨by omega, ?_, hp, ?_, ?_⟩
  · unfold toll
    linarith only [hm]
  · unfold toll
    linarith only [double_bound hp hu,double_bound hn h₂,hb,hm,ht,log_two_lt_d9,log_three_lt_d9]
  · unfold toll
    linarith only [hb,hm,ht,log_two_lt_d9,log_three_lt_d9]

theorem eventually_room : ∀ᶠ M : ℕ in Filter.atTop,
    16 ≤ M ∧ 1 ≤ toll M ∧ 0 ≤ budget M ∧
      budget M / log (mu/(mu-1)) + log (10*(M:ℝ)+1) / log 2 ≤ toll M ∧
      budget M ≤ toll M / 2 :=
  (eventually_ge_atTop 20000000000).mono fun _ h => room h

end

end CollatzConjecture.RiseSlack

namespace CollatzConjecture.RisePopular

open Finset Real RiseSlack RiseHeightRate
noncomputable section

theorem popular {α ι : Type} {U : Finset α} {I : Finset ι} (hu : U.Nonempty)
    (p : ι → α → Prop) [∀ i, DecidablePred (p i)] :
    ∃ u ∈ U, ∀ i ∈ I, p i u → U.card ≤ I.card * (U.filter (p i)).card := by
  classical
  by_contra! h
  let A := I.filter fun i => I.card * (U.filter (p i)).card < U.card
  have sub : U ⊆ A.biUnion (fun i => U.filter (p i)) := by
    intro u hU
    obtain ⟨i,hi,ok,small⟩ := h u hU
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,small⟩,mem_filter.mpr ⟨hU,ok⟩⟩
  obtain ⟨u,hU⟩ := hu
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp (sub hU)
  have sep : I.card * U.card < I.card * U.card := calc
    _ ≤ I.card * ∑ j ∈ A, (U.filter (p j)).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ A, I.card * (U.filter (p j)).card := Finset.mul_sum ..
    _ < ∑ _ ∈ A, U.card := sum_lt_sum_of_nonempty ⟨i,hi⟩ (fun j hj => (mem_filter.mp hj).2)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  exact sep.false

abbrev Key := Bool × ℕ × ℕ × ℕ × ℕ × ℕ

def keys (M : ℕ) : Finset Key :=
  let I := range (10*M+1)
  univ ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I

theorem keys_card (M : ℕ) : (keys M).card = 2*(10*M+1)^5 := by
  simp [keys]
  ring

theorem key {M a b c d e : ℕ} {t : Bool}
    (ha : a ≤ 10*M) (hb : b ≤ 10*M) (hc : c ≤ 10*M)
    (hd : d ≤ 10*M) (he : e ≤ 10*M) : (t,a,b,c,d,e) ∈ keys M := by
  simp [keys]
  omega

def test (M H l : ℕ) : Key → ℕ → Prop
  | (false,a,r,b,q,_),u => RiseEntropy.Cloud l a r b q ((2^H*u)%3^l)
  | (true,r,j,k,m,n),u =>
    RiseType.Group M H r ⌊lam*((r:ℝ)-M)⌋₊ j k m n u

def Large (l M : ℕ) (p : ℕ → Prop) : Prop :=
  ∃ V : Finset ℕ, V.Nonempty ∧ (∀ v ∈ V, p v) ∧ l*log 3 ≤ log (V.card:ℝ) + budget M

theorem select {M H l : ℕ} {U : Finset ℕ}
    (hl : 16 ≤ l) (size : U.card = 3^(l-16))
    (inj : Set.InjOn (fun u => (2^H*u)%3^l) U) :
    ∃ u ∈ U,
    (∀ a r b q : ℕ, a ≤ 10*M → r ≤ 10*M → b ≤ 10*M → q ≤ 10*M →
      RiseEntropy.Cloud l a r b q ((2^H*u)%3^l) → Large l M (RiseEntropy.Cloud l a r b q)) ∧
    (∀ r j k m n : ℕ, r ≤ 10*M → j ≤ 10*M → k ≤ 10*M → m ≤ 10*M → n ≤ 10*M →
      RiseType.Group M H r ⌊lam*((r:ℝ)-M)⌋₊ j k m n u →
      Large l M (RiseType.Group M H r ⌊lam*((r:ℝ)-M)⌋₊ j k m n)) := by
  classical
  have ne : U.Nonempty := card_pos.mp (by rw [size]; positivity)
  obtain ⟨u,hu,ok⟩ := popular (I := keys M) ne (test M H l)
  have good (i : Key) (hi : i ∈ keys M) (hh : test M H l i u) :
      ∃ V : Finset ℕ, V ⊆ U ∧ V.Nonempty ∧ (∀ v ∈ V, test M H l i v) ∧
        l*log 3 ≤ log (V.card:ℝ) + budget M := by
    let V := U.filter (test M H l i)
    have nv : V.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hh⟩⟩
    refine ⟨V,filter_subset _ _,nv,fun v hv => (mem_filter.mp hv).2,?_⟩
    have hp : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr nv
    have bound := ok i hi hh
    rw [keys_card,size] at bound
    have cast : (3:ℝ)^(l-16) ≤ 2*(10*(M:ℝ)+1)^5 * (V.card:ℝ) := by exact_mod_cast bound
    have logs := log_le_log (by positivity) cast
    rw [log_mul (by positivity) hp.ne', log_pow, Nat.cast_sub hl] at logs
    unfold budget
    push_cast at logs
    linarith
  refine ⟨u,hu,?_,?_⟩
  · intro a r b q ha hr hb hq cl
    obtain ⟨V,sub,nv,mem,bd⟩ := good (false,a,r,b,q,0) (key ha hr hb hq (by omega)) cl
    let f := fun u : ℕ => (2^H*u)%3^l
    refine ⟨V.image f,nv.image _,?_,?_⟩
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact mem v hv
    · rw [card_image_of_injOn (inj.mono (show (V : Set ℕ) ⊆ U from sub))]
      exact bd
  · intro r j k m n hr hj hk hm hn tt
    obtain ⟨V,_,nv,mem,bd⟩ := good (true,r,j,k,m,n) (key hr hj hk hm hn) tt
    exact ⟨V,nv,mem,bd⟩

end
end CollatzConjecture.RisePopular

namespace CollatzConjecture.RiseTall

open Finset Function RiseShadow SparseCylinderFitsCount

def Tall (M H u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ (q mq y : ℕ) (w : List Bool),
    M ≤ 10*q ∧ q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*u) ∧
    Run mq w y ∧ w.head? = some false ∧ 10*w.count true ≤ 10*q+11*M ∧
    q < w.count true ∧ 2^w.length*3^q ≤ 3^w.count true*2^q ∧ RiseSpacing.Before q 1 w

def Contact (N k : ℕ) : Prop :=
  Fits N k ∧ ∃ q mq j y : ℕ, N+5 ≤ 10*q ∧ q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j+1] y = mq ∧ Even (shortcutStep^[j] y) ∧
    10*shortcutOddCount (j+1) y ≤ 10*q+11*(N+5)

def Full (N d : ℕ) : Prop :=
  ∀ a < 3^d, a % 3^11 = 1 → ∃ k, k % 3^d = a ∧ Contact N k

theorem tall {N k : ℕ} (h : Contact N k) :
    Tall (N+5) (4*(N+5)+82) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,lo,hi,rise,_,cash,hit,ev,cap⟩ := h
  obtain ⟨height,pos,lt⟩ := RiseCount.data fit
  obtain ⟨w,run,head,cnt⟩ := RiseCount.Dfirst hit ev
  obtain ⟨p,t,x,rfl,pre,excess,gain,_,before⟩ :=
    RiseStop.fits height pos (by omega) rise run (by omega) (by omega)
  have first : p.head? = some false := by
    cases p with
    | nil => simp at excess
    | cons b p => simpa using head
  rw [List.count_append] at cnt
  rw [height] at rise
  exact ⟨pos,lt,q,mq,x,p,lo,by omega,rise,pre,first,by omega,excess,gain,before⟩

theorem representatives {N d : ℕ} (hd : 11 ≤ d) (full : Full N d) :
    ∃ U : Finset ℕ, U.card = 3^(d-11) ∧
      Set.InjOn (fun u => (2^(4*(N+5)+82)*u)%3^(d+5)) (↑U) ∧
      ∀ u ∈ U, Tall (N+5) (4*(N+5)+82) u := by
  let I := range (3^(d-11))
  have ex (i : ℕ) (hi : i ∈ I) : ∃ k, k%3^d = 1+3^11*i ∧ Contact N k := by
    have h := mem_range.mp hi
    have h' := Nat.mul_le_mul_left (3^11) (Nat.succ_le_of_lt h)
    rw [← pow_add, Nat.add_sub_of_le hd, Nat.mul_succ] at h'
    exact full _ (by omega) (by rw [Nat.add_mul_mod_self_left]; decide)
  choose! k hk using ex
  let f := fun i => RiseCount.number N (k i)
  let addr := fun u : ℕ => (2^(4*(N+5)+82)*u)%3^(d+5)
  have inj : Set.InjOn (fun i => addr (f i)) I := by
    intro i hi j hj eq
    dsimp only [addr,f] at eq
    rw [← (RiseCount.data (hk i hi).2.1).1, ← (RiseCount.data (hk j hj).2.1).1] at eq
    have ht : 972*k i+67 ≡ 972*k j+67 [MOD 3^(d+5)] :=
      Nat.ModEq.add_right_cancel' 1 eq
    have hm := (FitsInverseCount.target_mod_iff d (k i) (k j)).mp ht
    unfold Nat.ModEq at hm
    rw [(hk i hi).1, (hk j hj).1] at hm
    omega
  have fi : Set.InjOn f I := fun _ hi _ hj eq => inj hi hj (congrArg addr eq)
  refine ⟨I.image f, (card_image_of_injOn fi).trans (card_range _), ?_, ?_⟩
  · intro u hu v hv eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact congrArg f (inj hi hj eq)
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact tall (hk i hi).2

end CollatzConjecture.RiseTall

namespace CollatzConjecture.RiseTen

open Finset Real RiseHeightRate RiseSlack RiseTall
noncomputable section

def Gaps (M : ℕ) : Prop :=
  ∀ r : ℕ, M < r → 10*r ≤ 11*M → ∃ g : ℕ, 0 < g ∧
    RiseSpacing.Spacing M (4*M+82) r ⌊lam*((r:ℝ)-M)⌋₊ g
      (1 + 1/2*((↑(4*M+82 : ℕ):ℝ)+r)) ∧
    log ((1+3^M/g : ℕ):ℝ) ≤ toll M / 2

theorem depth {M l : ℕ} {U : Finset ℕ} (large : 20000000000 ≤ M)
    (hl : 16 ≤ l) (le : l ≤ M)
    (size : U.card = 3^(l-16))
    (inj : Set.InjOn (fun u => (2^(4*M+82)*u)%3^l) U)
    (cells : ∀ u ∈ U, Tall M (4*M+82) u)
    (gaps : Gaps M) :
    (l:ℝ) ≤ 0.881412*M := by
  by_contra! exceed
  have hm := Nat.cast_nonneg (α := ℝ) M
  have deep : 0.8814116*(M:ℝ) < l := by linarith only [exceed,hm]
  obtain ⟨_,one,e0,slack,budget_le⟩ := room large
  have small : 1000*toll M ≤ M := by unfold toll; linarith only [hm]
  obtain ⟨u,hu,reg,reg'⟩ := RisePopular.select hl size inj
  obtain ⟨pos,lt,q,mq,y,w,hq,qH,rise,path,head,upper,lo,gain,before⟩ := cells u hu
  let r := w.count true-q
  have cnt : w.count true = q+r := (Nat.add_sub_of_le lo.le).symm
  have cap : 10*r ≤ 11*M := by omega
  have len := RiseChunks.length_nat cnt cap gain
  have cost := RiseRegularPrice.all_prefixes (l := l) (C := 10*M) (ε := toll M)
    rise path (by omega) head (by omega) (by omega) e0 (by push_cast; exact slack)
    (fun a r b ha hr hb cl => reg a r b q ha hr hb (by omega) cl)
  obtain ⟨late, f, a, b, eq, cut, good⟩ :=
    RiseChunks.split hq cnt cap gain cost deep le one small
  have lengths := good.bound small
  have gp : RiseType.Group M (4*M+82) r ⌊lam*((r:ℝ)-M)⌋₊ (a.count true)
      (a.count false) (b.count true) (b.count false) u := by
    rw [eq] at path cnt before
    exact ⟨pos,lt,q,mq,y,f,a,b,qH,rise,path,cut,cnt,before,rfl,rfl,rfl,rfl⟩
  obtain ⟨W,nw,mem,bd⟩ := reg' r (a.count true) (a.count false) (b.count true)
    (b.count false) (by omega) (by omega) (by omega) (by omega) (by omega) gp
  obtain ⟨g,hg,gap,mult⟩ := gaps r late cap
  have pay := RiseType.log_cost (ε := toll M) hg gap mem nw bd
    (by linarith only [budget_le,mult])
  have out := good.binomial (by linarith only [one]) cap pay
  unfold toll at out
  linarith only [out,exceed]

theorem ceiling {N d : ℕ} (large : 20000000000 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (full : RiseTall.Full N d) (gaps : Gaps (N+5)) :
    ((d+5:ℕ):ℝ) ≤ 0.881412*((N+5:ℕ):ℝ) := by
  obtain ⟨U,n,inj,mem⟩ := representatives hd full
  apply depth large (by omega) (by omega) _ inj mem gaps
  rwa [show d+5-16 = d-11 by omega]

end
end CollatzConjecture.RiseTen

namespace CollatzConjecture.RiseBeyondType
open Real RiseHeightRate
private theorem log_upper {x b : ℝ} (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1)
    (eq : x = (1+z)/(1-z))
    (hi : z + z^3/3 + z^5/5 + z^7/(1-z^2) ≤ b/2) :
    log x ≤ b := by
  have h := log_div_le_sum_range_add hz hz' 3
  rw [← eq] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,hi]

private theorem tangent {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    log x + (x-1)*log (x/(x-1)) ≤ log y + (x-1)*log (y/(y-1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < x/y by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < x/(x-1)/(y/(y-1)) by positivity)) hx1.le
  rw [log_div hx0.ne' hy0.ne'] at h₁
  rw [log_div (by positivity) (by positivity)] at h₂
  have h₃ : x/y - 1 + (x-1)*(x/(x-1)/(y/(y-1)) - 1) = 0 := by
    field_simp
    ring
  linarith only [h₁,h₂,h₃]

theorem entropy_le :
    log lam + (lam-1)*log (lam/(lam-1)) ≤ 0.949955528*log 3 := by
  let y : ℝ := 1.584962501
  have hl : 1 < lam := by linarith only [lam_bounds.1]
  have hy : 1 < y := by norm_num [y]
  have hly : lam ≤ y := by
    unfold lam
    rw [div_le_iff₀ (log_pos (by norm_num))]
    unfold y
    have h : log (3^12 / 2^19) ≤ 0.013551034 := by
      apply log_upper (7153/1055729) <;> norm_num
    rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
    norm_num at h
    linarith only [h,log_two_gt_d9]
  have h₁ : log (y/(3/2)) ≤ 0.05509564029 := by
    apply log_upper (84962501/3084962501) <;> norm_num [y]
  have h₂ : log ((y/(y-1))/(2^3/3)) ≤ 0.01593903003 := by
    apply log_upper (75187495/9434587511) <;> norm_num [y]
  rw [log_div (by norm_num [y]) (by norm_num), log_div (by norm_num) (by norm_num)] at h₁
  rw [log_div (by norm_num [y]) (by norm_num),
    log_div (show (2:ℝ)^3 ≠ 0 by norm_num) (by norm_num),log_pow] at h₂
  rw [show ((3:ℕ):ℝ) = 3 by norm_num] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hly
    (log_nonneg (show 1 ≤ y/(y-1) by norm_num [y]))
  refine (tangent hl hy).trans ?_
  unfold y at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,log_two_lt_d9,log_three_gt_d9]
end CollatzConjecture.RiseBeyondType

namespace CollatzConjecture.RiseHighType

open Real RiseShadow RiseSpacing RiseHeightRate Finset

def Group (M H r P s c w : ℕ) : Prop :=
  0 < w ∧ w < 3^M ∧ ∃ (q mq y : ℕ) (p a : List Bool),
    q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*w) ∧ Run mq (p++a) y ∧
    p.length = q+P ∧ (p++a).count true = q+r ∧ Before q (2^20) (p++a) ∧
    a.count true = s ∧ a.count false = c

theorem count {M H r P g s c : ℕ} {U : Finset ℕ}
    (hg : 0 < g)
    (gap : Spacing M H r P g (1 + 2^20/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, Group M H r P s c w) :
    U.card ≤ (s+c).choose s * (1 + 3^M/g) := by
  classical
  let F (a : List Bool) := U.filter fun w =>
    0 < w ∧ w < 3^M ∧ ∃ (q mq y : ℕ) (t : List Bool),
      q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*w) ∧ Run mq t y ∧
      q+P ≤ t.length ∧ t.drop (q+P) = a ∧
      t.count true = q+r ∧ Before q (2^20) t
  have cover : U ⊆ (RiseEntropy.words s c).biUnion F := by
    intro w hw
    obtain ⟨pos,lt,q,mq,y,p,a,qH,rise,run,len,cnt,cap,sa,ca⟩ := hU w hw
    refine mem_biUnion.mpr ⟨a,RiseEntropy.mem_words.mpr ⟨sa,ca⟩,mem_filter.mpr
      ⟨hw,pos,lt,q,mq,y,p++a,qH,rise,run,?_,List.drop_left' len,cnt,cap⟩⟩
    rw [List.length_append,len]
    omega
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  refine (sum_le_card_nsmul _ _ (1 + 3^M/g) ?_).trans ?_
  · intro a _
    exact count_stopped (A := 2^20) (t := a) hg (by positivity) gap
      (fun w hw => (mem_filter.mp hw).2)
  · rw [RiseEntropy.card_words,smul_eq_mul]

theorem suffix {s c M : ℕ} (hs : M ≤ s+14) (hlen : (s:ℝ)+c ≤ lam*M+1) :
    log ((s+c).choose s : ℝ) ≤ M*(log lam + (lam-1)*log (lam/(lam-1))) + 20 := by
  have hl : 1 < lam := by linarith only [lam_bounds.1]
  have hl' : 0 < lam-1 := by linarith
  have hp : 0 ≤ log lam := log_nonneg hl.le
  have h₁ : log lam ≤ log (lam/(lam-1)) := by
    apply log_le_log (by linarith)
    rw [le_div_iff₀ hl']
    exact mul_le_of_le_one_right (by linarith) (by linarith only [lam_bounds.2])
  have h₂ : log (lam/(lam-1)) ≤ log 3 := by
    apply log_le_log (div_pos (by linarith) hl')
    rw [div_le_iff₀ hl']
    linarith only [lam_bounds.1]
  have hs' : (M:ℝ) ≤ (s:ℝ)+14 := by exact_mod_cast hs
  have h₃ := mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr h₁)
  have h₄ := mul_le_mul_of_nonneg_right hlen (hp.trans h₁)
  linarith only [RiseBinomial.tangent s c hl,hp,h₂,h₃,h₄,log_three_lt_d9]

theorem log_count {M H r P g s c : ℕ} {U : Finset ℕ}
    (hg : 0 < g)
    (gap : Spacing M H r P g (1 + 2^20/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, Group M H r P s c w)
    (hs : M ≤ s+14) (hlen : (s:ℝ)+c ≤ lam*M+1) :
    log (U.card:ℝ) ≤ M*(log lam + (lam-1)*log (lam/(lam-1))) + 20 +
      log ((1 + 3^M/g : ℕ):ℝ) := by
  have h₁ : 0 < (s+c).choose s := Nat.choose_pos (by omega)
  have h₂ : 0 < ((1 + 3^M/g : ℕ):ℝ) := by positivity
  have h : log (U.card:ℝ) ≤ log (((s+c).choose s : ℝ) * ((1 + 3^M/g : ℕ):ℝ)) := by
    by_cases hne : 0 < U.card
    · apply log_le_log (by exact_mod_cast hne)
      exact_mod_cast count hg gap hU
    · rw [show U.card = 0 by omega,Nat.cast_zero,log_zero]
      apply log_nonneg
      exact_mod_cast (show 1 ≤ (s+c).choose s * (1 + 3^M/g) from
        Nat.succ_le_of_lt (by positivity))
  rw [log_mul (by positivity) h₂.ne'] at h
  exact h.trans (add_le_add_left (suffix hs hlen) _)

theorem log_count_numeric {M H r P g s c : ℕ} {U : Finset ℕ}
    (hg : 0 < g)
    (gap : Spacing M H r P g (1 + 2^20/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, Group M H r P s c w)
    (hs : M ≤ s+14) (hlen : (s:ℝ)+c ≤ lam*M+1) :
    log (U.card:ℝ) ≤ M*(0.949955528*log 3) + 20 + log ((1 + 3^M/g : ℕ):ℝ) := by
  linarith only [log_count hg gap hU hs hlen,
    mul_le_mul_of_nonneg_left RiseBeyondType.entropy_le (Nat.cast_nonneg M)]

namespace Early

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => insert [] ((words n).image (true :: ·) ∪ (words n).image (false :: ·))

private theorem words_mem {t : List Bool} {n : ℕ} (h : t.length ≤ n) :
    t ∈ words n := by
  induction n generalizing t with
  | zero => simpa [words] using h
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons b t =>
      have ht := ih (t := t) (by simpa using h)
      rw [words]
      apply mem_insert_of_mem
      cases b
      · exact mem_union_right _ (mem_image_of_mem _ ht)
      · exact mem_union_left _ (mem_image_of_mem _ ht)

def Codes (M : ℕ) : Finset (ℕ × List Bool) :=
  ((range (2*M+1)) ×ˢ (words (2*M))).filter fun p =>
    p.2.count true ≤ M ∧ 2^20 * 2^(p.1+p.2.length) ≤ 3^(p.2.count true)

@[simp] theorem mem_Codes {M a : ℕ} {t : List Bool} :
    (a,t) ∈ Codes M ↔ t.count true ≤ M ∧ 2^20 * 2^(a+t.length) ≤ 3^(t.count true) := by
  rw [Codes, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have len : a+t.length ≤ 2*M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    have small : 2^(a+t.length) ≤ 3^(t.count true) :=
      (Nat.le_mul_of_pos_left _ (show 0 < 2^20 by positivity)).trans h.2
    exact small.trans ((Nat.pow_le_pow_right (by decide) h.1).trans
      (Nat.pow_le_pow_left (by decide) _))
  exact mem_product.mpr ⟨mem_range.mpr (by omega), words_mem (t := t) (by omega)⟩

theorem mem_Codes_iff {M : ℕ} {p : ℕ × List Bool} :
    p ∈ Codes M ↔ p.2.count true ≤ M ∧ 2^20 * 2^(p.1+p.2.length) ≤ 3^(p.2.count true) :=
  mem_Codes

noncomputable section

private def wt (t : List Bool) : ℝ :=
  (17/25:ℝ)^(t.count true) * (3/10:ℝ)^(t.count false)

private theorem word_mass (n : ℕ) : ∑ t ∈ words n, wt t ≤ 50 := by
  induction n with
  | zero => norm_num [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [disjoint_left]
      simp
    have inj (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have one (t : List Bool) : wt (true :: t) = (17/25) * wt t := by
      simp [wt, pow_succ]
      ring
    have two (t : List Bool) : wt (false :: t) = (3/10) * wt t := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_insert (by simp), sum_union sep, sum_image (inj true), sum_image (inj false)]
    simp only [one, two, ← Finset.mul_sum, show wt [] = 1 by simp [wt]]
    linarith

private theorem prefix_mass (n : ℕ) : ∑ a ∈ range n, (3/5:ℝ)^a ≤ 5/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

private theorem charge {d r : ℕ} (growth : 2^20 * 2^(d+r) ≤ 3^r) :
    (2:ℝ)^35 ≤ (3 * (17/25):ℝ)^r * (3/10:ℝ)^d := by
  have gain : (2:ℝ)^20 ≤ (3/2:ℝ)^r * (1/2:ℝ)^d := by
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, mul_comm ((2:ℝ)^r),
      ← pow_add, le_div_iff₀ (by positivity)]
    exact_mod_cast growth
  have fourth : ((2:ℝ)^35)^4 ≤ ((3 * (17/25):ℝ)^r * (3/10:ℝ)^d)^4 := by
    calc
      _ = ((2:ℝ)^20)^7 := by rw [← pow_mul, ← pow_mul]
      _ ≤ ((3/2:ℝ)^r * (1/2:ℝ)^d)^7 := pow_le_pow_left₀ (by positivity) gain _
      _ ≤ _ := by
        rw [mul_pow, mul_pow, pow_right_comm _ r 7, pow_right_comm _ d 7,
          pow_right_comm _ r 4, pow_right_comm _ d 4]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
          (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by positivity)
  exact le_of_not_gt fun bad => (not_lt_of_ge fourth)
    (pow_lt_pow_left₀ bad (by positivity) (by decide))

private theorem point {a M : ℕ} {t : List Bool} (h : (a,t) ∈ Codes M) :
    (2:ℝ)^35 * (2^a * 3^(M-t.count true)) ≤ 3^M * ((3/5:ℝ)^a * wt t) := by
  obtain ⟨le, gain⟩ := mem_Codes.mp h
  rw [← List.count_false_add_count_true, ← Nat.add_assoc] at gain
  calc
    _ ≤ ((3 * (17/25):ℝ)^t.count true * (3/10:ℝ)^(a+t.count false)) *
        (2^a * 3^(M-t.count true)) := mul_le_mul_of_nonneg_right (charge gain) (by positivity)
    _ = _ := by
      have eq : (3:ℝ)^M = 3^(M-t.count true) * 3^t.count true := by
        rw [← pow_add, Nat.sub_add_cancel le]
      unfold wt
      rw [eq, show (3/5:ℝ) = 2 * (3/10) by norm_num, pow_add, mul_pow, mul_pow]
      ring

theorem total (M : ℕ) :
    (∑ p ∈ Codes M, (2:ℝ)^p.1 * 3^(M-p.2.count true)) ≤ (125/2^35:ℝ) * (3:ℝ)^M := by
  let f := fun p : ℕ × List Bool => (3/5:ℝ)^p.1 * wt p.2
  have sub : Codes M ⊆ (range (2*M+1)) ×ˢ words (2*M) := filter_subset _ _
  have mass : ∑ p ∈ Codes M, f p ≤ 125 := by
    refine (sum_le_sum_of_subset_of_nonneg (f := f) sub ?_).trans ?_
    · intros; dsimp [f, wt]; positivity
    · simp only [sum_product, f, ← Finset.mul_sum, ← Finset.sum_mul]
      exact (mul_le_mul (prefix_mass _) (word_mass _)
        (sum_nonneg (by intros; unfold wt; positivity)) (by norm_num)).trans (by norm_num)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^35)).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ Codes M, (3:ℝ)^M * f p := sum_le_sum fun p hp => point hp
    _ = (3:ℝ)^M * ∑ p ∈ Codes M, f p := (Finset.mul_sum ..).symm
    _ ≤ (3:ℝ)^M * 125 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

end
end Early

end CollatzConjecture.RiseHighType

namespace CollatzConjecture.RiseHigh

open Finset RiseShadow RiseSpacing RiseHeightRate Real

theorem quadratic {M m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u) (hq : q ≤ 4*M+82)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cap : w.count true ≤ q+M*M) :
    ∃ p t x, w = p ++ t ∧ Run mq p x ∧ q < p.count true ∧
      2^20*(2^p.length*3^q) ≤ 3^p.count true*2^q ∧
      3^p.count true*2^q ≤ 2^21*(2^p.length*3^q) ∧ Before q (2^20) p := by
  have large : 2^24*(w.count true + 1) < m+1 := by
    rw [height]
    calc
      _ < 2^34*(M+1)^2 := by nlinarith
      _ ≤ 2^34*(2^M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
      _ ≤ 2^82*2^(4*M) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2^(4*M+82) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.le_mul_of_pos_right _ hu
  have room : 2^20*(2*y + w.count true) < 2*m := by
    norm_num at large ⊢
    omega
  obtain ⟨p,t,x,eq,run,cnt,lo,hi,before⟩ :=
    RiseStop.crossing (A := 2^20) (by norm_num) rise path (by exact_mod_cast room)
  refine ⟨p,t,x,eq,run,cnt,?_,?_,before⟩
  · rw [mul_comm (2^20)]
    exact_mod_cast lo.le
  · suffices (3:ℝ)^p.count true*2^q ≤ 2^21*(2^p.length*3^q) by exact_mod_cast this
    linarith only [hi, show (0:ℝ) ≤ 2^p.length*3^q by positivity]

theorem gain_cap {q : ℕ} {w : List Bool} (cap : Before q (2^20) w) :
    3^w.count true*2^q ≤ 2^21*(2^w.length*3^q) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.count_nil, List.length_nil, pow_zero, one_mul]
    have h : (2:ℕ)^q ≤ 3^q := Nat.pow_le_pow_left (by decide) _
    norm_num
    omega
  | append_singleton w e ih =>
    cases e with
    | false =>
      have h := ih cap.take
      simp only [List.count_append, List.length_append, List.length_singleton,
        show [false].count true = 0 by decide, Nat.add_zero, pow_succ]
      linarith only [h, show (0:ℕ) ≤ 2^w.length*3^q from Nat.zero_le _]
    | true =>
      have bound := cap w [] rfl
      have h : 3^w.count true*2^q ≤ 2^w.length*3^q*2^20 := by exact_mod_cast bound
      simp only [List.count_append, List.length_append, List.length_singleton,
        show [true].count true = 1 by decide, pow_succ]
      linarith only [h, show (0:ℕ) ≤ 2^w.length*3^q from Nat.zero_le _]

theorem length_lower {q : ℕ} {w : List Bool}
    (hi : 3^w.count true*2^q ≤ 2^21*(2^w.length*3^q)) :
    lam*((w.count true:ℝ)-q) ≤ (w.length:ℝ)-q+21 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := log_le_log (by positivity)
    (show (3:ℝ)^w.count true*2^q ≤ 2^21*(2^w.length*3^q) by exact_mod_cast hi)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow] at h
  norm_num at h
  unfold lam
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith only [h]

private theorem floor_bound {M r : ℕ} (hr : M ≤ r) :
    (⌊lam*((r:ℝ)-M)⌋₊:ℝ) ≤ lam*((r:ℝ)-M) := by
  have pos : 0 < lam := by linarith only [lam_bounds.1]
  exact Nat.floor_le (mul_nonneg pos.le (sub_nonneg.mpr (by exact_mod_cast hr)))

theorem cut_le {M q r : ℕ} {w : List Bool}
    (hm : 16 ≤ M) (hr : M ≤ r) (cnt : w.count true = q+r)
    (hi : 3^w.count true*2^q ≤ 2^21*(2^w.length*3^q)) :
    q + ⌊lam*((r:ℝ)-M)⌋₊ ≤ w.length := by
  have len := length_lower hi
  rw [cnt, Nat.cast_add] at len
  have m : (16:ℝ) ≤ M := by exact_mod_cast hm
  have big := mul_le_mul lam_bounds.1 m (by norm_num) (by linarith only [lam_bounds.1])
  suffices (q:ℝ) + ⌊lam*((r:ℝ)-M)⌋₊ ≤ w.length by exact_mod_cast this
  linarith only [len, big, floor_bound hr]

theorem suffix_odds {M q r : ℕ} {w : List Bool}
    (hr : M ≤ r) (cnt : w.count true = q+r) (cap : Before q (2^20) w) :
    M ≤ (w.drop (q + ⌊lam*((r:ℝ)-M)⌋₊)).count true + 14 := by
  let n := q + ⌊lam*((r:ℝ)-M)⌋₊
  have path : Before q (2^20) (w.take n ++ w.drop n) := by simpa using cap
  have front := length_lower (gain_cap path.take)
  have size : ((w.take n).length:ℝ) ≤ (q:ℝ) + ⌊lam*((r:ℝ)-M)⌋₊ := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (List.length_take_le n w)
  have exactCounts : (w.take n).count true + (w.drop n).count true = q+r := by
    rw [← List.count_append, List.take_append_drop, cnt]
  change M ≤ (w.drop n).count true + 14
  by_contra! bad
  have extra : (q:ℝ) + r + 15 ≤ (w.take n).count true + (M:ℝ) := by
    exact_mod_cast (show q+r+15 ≤ (w.take n).count true + M by omega)
  have more := mul_le_mul_of_nonneg_left extra (show 0 ≤ lam by linarith only [lam_bounds.1])
  linarith only [front, size, floor_bound hr, more, lam_bounds.1]

theorem suffix {M q r : ℕ} {w : List Bool}
    (hr : M ≤ r) (cnt : w.count true = q+r)
    (gain : 2^20*(2^w.length*3^q) ≤ 3^w.count true*2^q) (cap : Before q (2^20) w) :
    let P := ⌊lam*((r:ℝ)-M)⌋₊
    let t := w.drop (q+P)
    (t.length:ℝ) ≤ lam*M+1 ∧ M ≤ t.count true + 14 := by
  have unit : 2^w.length*3^q ≤ 3^w.count true*2^q :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^20)).trans gain
  let P := ⌊lam*((r:ℝ)-M)⌋₊
  refine ⟨?_, suffix_odds hr cnt cap⟩
  change ((w.drop (q+P)).length:ℝ) ≤ lam*M+1
  rw [List.length_drop]
  rcases le_total (q+P) w.length with h | h
  · rw [Nat.cast_sub h, Nat.cast_add]
    have floor : lam*((r:ℝ)-M) < (P:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [RiseChunks.length_bound cnt unit, floor]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have pos : 0 < lam := by linarith only [lam_bounds.1]
    positivity

def Extra (M H K u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ (q mq y r : ℕ) (w : List Bool),
    q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*u) ∧ Run mq w y ∧
    M ≤ r ∧ r ≤ K ∧ w.count true = q+r ∧
    2^20*(2^w.length*3^q) ≤ 3^w.count true*2^q ∧
    3^w.count true*2^q ≤ 2^21*(2^w.length*3^q) ∧ Before q (2^20) w

theorem classify {M H K u : ℕ} (hm : 16 ≤ M) (h : Extra M H K u) :
    ∃ r s c : ℕ, M ≤ r ∧ r ≤ K ∧ M ≤ s+14 ∧ (s:ℝ)+c ≤ lam*M+1 ∧
      RiseHighType.Group M H r ⌊lam*((r:ℝ)-M)⌋₊ s c u := by
  obtain ⟨pos,lt,q,mq,y,r,w,hq,rise,path,hr,hk,cnt,gain,hi,cap⟩ := h
  let n := q + ⌊lam*((r:ℝ)-M)⌋₊
  let t := w.drop n
  have enough : n ≤ w.length := cut_le hm hr cnt hi
  have tail : (t.length:ℝ) ≤ lam*M+1 ∧ M ≤ t.count true + 14 :=
    suffix hr cnt gain cap
  have eq : w.take n ++ t = w := List.take_append_drop _ _
  refine ⟨r,t.count true,t.count false,hr,hk,tail.2,?_,
    pos,lt,q,mq,y,w.take n,t,hq,rise,eq.symm ▸ path,?_,?_,?_,rfl,rfl⟩
  · rw [← Nat.cast_add, List.count_true_add_count_false]
    exact tail.1
  · exact List.length_take.trans (min_eq_left enough)
  · rw [eq, cnt]
  · rwa [eq]

theorem log_count {M H K g : ℕ} {U : Finset ℕ}
    (hm : 16 ≤ M) (hg : 0 < g)
    (gap : ∀ r : ℕ, M ≤ r → r ≤ K →
      Spacing M H r ⌊lam*((r:ℝ)-M)⌋₊ g (1 + 2^20/2*((H:ℝ)+r)))
    (hU : ∀ u ∈ U, Extra M H K u) :
    log (U.card:ℝ) ≤ M*(log lam + (lam-1)*log (lam/(lam-1))) + 20 +
      log ((1 + 3^M/g : ℕ):ℝ) + log (((K:ℝ)+1)*(2*M+2)^2) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ne
  · rw [card_empty, Nat.cast_zero, log_zero]
    have one : 1 < lam := by linarith only [lam_bounds.1]
    have hp : 0 < lam-1 := sub_pos.mpr one
    have h₁ := log_nonneg one.le
    have h₂ := log_nonneg (show 1 ≤ lam/(lam-1) by rw [le_div_iff₀ hp]; linarith)
    have h₃ := log_nonneg (show (1:ℝ) ≤ ((1 + 3^M/g : ℕ):ℝ) by
      exact_mod_cast Nat.le_add_right 1 (3^M/g))
    have h₄ := log_nonneg (show (1:ℝ) ≤ ((K:ℝ)+1)*(2*M+2)^2 from
      one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by linarith)))
    positivity
  let I := range (K+1) ×ˢ range (2*M+2) ×ˢ range (2*M+2)
  let p := fun i : ℕ × ℕ × ℕ =>
    RiseHighType.Group M H i.1 ⌊lam*((i.1:ℝ)-M)⌋₊ i.2.1 i.2.2
  obtain ⟨u,hu,large⟩ := RisePopular.popular (I := I) ne p
  obtain ⟨r,s,c,hr,hk,hs,len,mem⟩ := classify hm (hU u hu)
  have size : s+c ≤ 2*M+1 := by
    suffices (s:ℝ)+c ≤ 2*M+1 by exact_mod_cast this
    exact len.trans (by
      have bd := mul_le_mul_of_nonneg_right (show lam ≤ 2 by linarith only [lam_bounds.2])
        (Nat.cast_nonneg M)
      linarith only [bd])
  have key : (r,s,c) ∈ I := by simp [I]; omega
  let V := U.filter (p (r,s,c))
  have v : 0 < (V.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨u,mem_filter.mpr ⟨hu,mem⟩⟩)
  have group : ∀ u ∈ V, RiseHighType.Group M H r ⌊lam*((r:ℝ)-M)⌋₊ s c u :=
    fun u h => (mem_filter.mp h).2
  have cost := RiseHighType.log_count hg (gap r hr hk) group hs len
  have card : I.card = (K+1)*(2*M+2)^2 := by simp [I, pow_two]
  have le : U.card ≤ I.card * V.card := large _ key mem
  rw [card] at le
  have logs := log_le_log (by exact_mod_cast card_pos.mpr ne)
    (show (U.card:ℝ) ≤ ((K:ℝ)+1)*(2*M+2)^2 * V.card by exact_mod_cast le)
  rw [log_mul (by positivity) v.ne'] at logs
  linarith only [cost, logs]

theorem log_count_numeric {M H K g : ℕ} {U : Finset ℕ}
    (hm : 16 ≤ M) (hg : 0 < g)
    (gap : ∀ r : ℕ, M ≤ r → r ≤ K →
      Spacing M H r ⌊lam*((r:ℝ)-M)⌋₊ g (1 + 2^20/2*((H:ℝ)+r)))
    (hU : ∀ u ∈ U, Extra M H K u) :
    log (U.card:ℝ) ≤ M*(0.949955528*log 3) + 20 +
      log ((1 + 3^M/g : ℕ):ℝ) + log (((K:ℝ)+1)*(2*M+2)^2) := by
  linarith only [log_count hm hg gap hU,
    mul_le_mul_of_nonneg_left RiseBeyondType.entropy_le (Nat.cast_nonneg M)]

end CollatzConjecture.RiseHigh

namespace CollatzConjecture.RiseAllPayment

open Function Finset RiseShadow RiseCount RiseResidue SparseCylinderFitsCount

def Pay (N K k : ℕ) : Prop :=
  Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ shortcutOddCount j y ≤ q+K

def Full (N K d : ℕ) : Prop :=
  ∀ a < 3^d, a % 3^11 = 1 → ∃ k, k % 3^d = a ∧ Pay N K k

def Bought (M l u : ℕ) : Prop :=
  ∃ (a d : ℕ) (t : List Bool), d < 2^a ∧ Witness l a d t u ∧
    t.count true ≤ M ∧ 2^20 * 2^(a+t.length) ≤ 3^t.count true

private theorem fee {q : ℕ} {v t : List Bool} (cv : v.count true = q)
    (gain : 2^20*(2^(v++t).length*3^q) ≤ 3^(v++t).count true*2^q) :
    2^20 * 2^(v.count false+t.length) ≤ 3^t.count true := by
  rw [List.length_append, List.count_append, ← List.count_false_add_count_true v,
    cv, show v.count false+q+t.length = q+(v.count false+t.length) by omega,
    pow_add 2 q, pow_add 3 q] at gain
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^q*3^q)
  calc
    _ = 2^20*(2^q*2^(v.count false+t.length)*3^q) := by ring
    _ ≤ 3^q*3^t.count true*2^q := gain
    _ = _ := by ring

theorem project {M m mq q y : ℕ} {w : List Bool} (l : ℕ)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (enough : q ≤ w.count true) (cap : w.count true ≤ q+M)
    (gain : 2^20*(2^w.length*3^q) ≤ 3^w.count true*2^q) :
    Bought M l ((m+1) % 3^l) := by
  obtain ⟨v,t,x,rfl,cv,p,s⟩ := split_run path enough
  rw [List.count_append,cv] at cap
  have cop := (show Nat.Coprime 2 3 by decide).pow_left q
  obtain ⟨z,hz⟩ := (cop.pow_right q).dvd_of_dvd_mul_left
    (show 2^q ∣ 3^q*(m+1) from ⟨mq+1,rise.symm⟩)
  have hq : mq+1 = 3^v.count true * z := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2^q)
    rw [cv,rise,hz,mul_left_comm]
  obtain ⟨v',pv,hd,hx⟩ := RiseProjection.normalize p hq
  have start : x+1+dist v' = 2^v'.count false * (m+1) := by
    rw [hx,hd,hz,← mul_assoc,← pow_add,← cv,List.count_false_add_count_true]
  refine ⟨_,_,t,pv.bound,⟨Nat.mod_lt _ (by positivity),m+1,x,y,rfl,start,s⟩,by omega,?_⟩
  rw [hd]
  exact fee cv gain

theorem classify {N K k : ℕ} (l : ℕ) (hk : K ≤ (N+5)*(N+5)) (h : Pay N K k) :
    Bought (N+5) l ((972*k+68) % 3^l) ∨
      RiseHigh.Extra (N+5) (4*(N+5)+82) K (number N k) := by
  obtain ⟨fit,q,mq,j,y,hq,rise,_,cash,hit,cap⟩ := h
  obtain ⟨height,hu,lt⟩ := RiseCount.data fit
  obtain ⟨w,run,cnt⟩ := reversePath j y
  rw [hit] at run
  obtain ⟨p,t,x,rfl,path,excess,gain,hi,before⟩ :=
    RiseHigh.quadratic height hu (by omega) rise run (by omega) (by omega)
  rw [List.count_append] at cnt
  by_cases early : p.count true ≤ q+(N+5)
  · exact .inl (project l rise path excess.le early gain)
  rw [height] at rise
  exact .inr ⟨hu,lt,q,mq,x,p.count true-q,p,by omega,rise,path,by omega,
    by omega,by omega,gain,hi,before⟩

theorem represent_eq {N d K : ℕ} (hd : 11 ≤ d) (hk : K ≤ (N+5)*(N+5))
    (full : Full N K d) :
    ∃ V W : Finset ℕ, 3^(d-11) = V.card + W.card ∧
      (∀ u ∈ V, Bought (N+5) (d+5) u) ∧
      (∀ u ∈ W, RiseHigh.Extra (N+5) (4*(N+5)+82) K u) := by
  classical
  let I := range (3^(d-11))
  have ex (i : ℕ) (hi : i ∈ I) : ∃ k, k%3^d = 1+3^11*i ∧ Pay N K k := by
    have h := mem_range.mp hi
    have h' := Nat.mul_le_mul_left (3^11) (Nat.succ_le_of_lt h)
    rw [← pow_add,Nat.add_sub_of_le hd,Nat.mul_succ] at h'
    exact full _ (by omega) (by rw [Nat.add_mul_mod_self_left]; decide)
  choose! k pay using ex
  let f := fun i => (972*k i+68) % 3^(d+5)
  let g := fun i => number N (k i)
  have fi : Set.InjOn f I := by
    intro i hi j hj eq
    have ht : 972*k i+67 ≡ 972*k j+67 [MOD 3^(d+5)] :=
      Nat.ModEq.add_right_cancel' 1 eq
    have same := (FitsInverseCount.target_mod_iff d (k i) (k j)).mp ht
    unfold Nat.ModEq at same
    rw [(pay i hi).1,(pay j hj).1] at same
    omega
  have gi : Set.InjOn g I := by
    intro i hi j hj eq
    have eq' := number_inj (pay i hi).2.1 (pay j hj).2.1 eq
    exact fi hi hj (by unfold f; rw [eq'])
  let early := fun i => Bought (N+5) (d+5) (f i)
  let A := I.filter early
  let B := I.filter fun i => ¬ early i
  refine ⟨A.image f,B.image g,?_,?_,?_⟩
  · have fa : Set.InjOn f A := fun _ hi _ hj => fi (mem_filter.mp hi).1 (mem_filter.mp hj).1
    have gb : Set.InjOn g B := fun _ hi _ hj => gi (mem_filter.mp hi).1 (mem_filter.mp hj).1
    rw [card_image_of_injOn fa,card_image_of_injOn gb]
    unfold A B
    rw [card_filter_add_card_filter_not]
    exact (card_range _).symm
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hi).2
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨inI,late⟩ := mem_filter.mp hi
    exact (classify (d+5) hk (pay i inI).2).resolve_left late

theorem represent {N d K : ℕ} (hd : 11 ≤ d) (hk : K ≤ (N+5)*(N+5))
    (full : Full N K d) :
    ∃ V W : Finset ℕ, 3^(d-11) ≤ V.card + W.card ∧
      (∀ u ∈ V, Bought (N+5) (d+5) u) ∧
      (∀ u ∈ W, RiseHigh.Extra (N+5) (4*(N+5)+82) K u) := by
  obtain ⟨V,W,eq,ok⟩ := represent_eq hd hk full
  exact ⟨V,W,eq.le,ok⟩

end CollatzConjecture.RiseAllPayment

namespace CollatzConjecture.RiseAllCeiling

open RiseResidue Finset Real RiseHeightRate

open RiseAllPayment

theorem split {l M b u : ℕ} (hb : 3^M < 2^(M+b+1)) (h : Bought M l u) :
    (∃ p ∈ RiseHighType.Early.Codes l, RiseProjection.short l p u) ∨
    (∃ p ∈ RisePrefixes.Codes l b, RiseProjection.long l p u) := by
  obtain ⟨a,d,t,hd,hw,ht,fee⟩ := h
  by_cases low : t.count true ≤ l
  · exact Or.inl ⟨(a,t),RiseHighType.Early.mem_Codes.mpr ⟨low,fee⟩,d,hd,hw⟩
  have clock : 2^(M+(a+t.count false)) ≤ 3^M := by
    have sm : 2^(a+t.length) ≤ 3^t.count true := by omega
    calc
      _ = 2^(a+t.length) * 2^(M-t.count true) := by
        rw [← pow_add, show M+(a+t.count false) = a+t.length+(M-t.count true) by
          have := List.count_true_add_count_false t; omega]
      _ ≤ 3^t.count true * 3^(M-t.count true) :=
        Nat.mul_le_mul sm (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le ht]
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (clock.trans_lt hb)
  obtain ⟨lt,X,x,y,hX,eq,path⟩ := hw
  obtain ⟨v,z,code,run⟩ := RisePrefixes.grab (l := l) (b := b) path (by omega) (by omega) hd
  exact Or.inr ⟨(a,d,v),code,lt,X,x,z,hX,eq,run⟩

private theorem cover {α β : Type} {U : Finset ℕ} {C : Finset α} {D : Finset β}
    (f : α → ℕ → Prop) (g : β → ℕ → Prop)
    [∀ i, DecidablePred (f i)] [∀ i, DecidablePred (g i)]
    (cv : ∀ u ∈ U, (∃ p ∈ C, f p u) ∨ (∃ p ∈ D, g p u)) :
    (U.card:ℝ) ≤ (∑ p ∈ C, ((U.filter (f p)).card:ℝ)) +
        ∑ p ∈ D, ((U.filter (g p)).card:ℝ) := by
  classical
  have h : U ⊆ (C.biUnion fun p => U.filter (f p)) ∪ (D.biUnion fun p => U.filter (g p)) := by
    intro u hu
    rcases cv u hu with ⟨p,hp,ok⟩|⟨p,hp,ok⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))

theorem projected {l M b : ℕ} {U : Finset ℕ}
    (hb : 3^M < 2^(M+b+1)) (ratio : 3*b ≤ 2*l)
    (hu : ∀ u ∈ U, Bought M l u) :
    (U.card:ℝ) ≤ (125/2^35:ℝ)*3^l + 5*((l+b).choose l:ℝ) := by
  classical
  have cv := cover (RiseProjection.short l) (RiseProjection.long l) (fun u (h : u ∈ U) => split hb (hu u h))
  refine cv.trans (add_le_add (le_trans ?_ (RiseHighType.Early.total l)) ?_)
  · refine sum_le_sum fun p hp => ?_
    exact_mod_cast RiseResidue.card rfl (RiseHighType.Early.mem_Codes_iff.mp hp).1
      (U := U.filter (RiseProjection.short l p)) (a := p.1) (fun u h => (mem_filter.mp h).2)
  · refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
    · rintro ⟨a,d,t⟩ hp
      have cc := RisePrefixes.odds hp
      exact_mod_cast (Finset.card_le_one.mpr (fun u hu v hv =>
        RiseResidue.unique cc (mem_filter.mp hu).2 (mem_filter.mp hv).2) :
        (U.filter (RiseProjection.long l (a,d,t))).card ≤ 1)
    · rw [nsmul_eq_mul,mul_one]
      exact_mod_cast (RisePrefixes.card l b).trans (RiseBinomial.series ratio)

private theorem ratio₁ : log (5/3) ≤ 47/100 * log 3 := by
  have h := log_le_log (by positivity) (show (5/3:ℝ)^100 ≤ 3^47 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith

private theorem ratio₂ : log (5/2) ≤ 84/100 * log 3 := by
  have h := log_le_log (by positivity) (show (5/2:ℝ)^100 ≤ 3^84 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith

private theorem old {l b M : ℕ} (hl : 16 ≤ l) (hb : 17*b ≤ 10*M)
    (many : 3^(l-16) ≤ 15*(l+b).choose l) :
    l*log 3 ≤ M*(0.949955528*log 3) + 50 := by
  have hm : (3:ℝ)^(l-16) ≤ 3^3*((l+b).choose l:ℝ) := by
    exact_mod_cast many.trans (Nat.mul_le_mul_right _ (by decide : 15 ≤ 3^3))
  have hc : 0 < ((l+b).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have t := log_le_log (by positivity) hm
  rw [log_pow,log_mul (by positivity) hc.ne',log_pow,Nat.cast_sub hl] at t
  push_cast at t
  have tan := RiseBinomial.tangent l b (by norm_num : (1:ℝ)<5/3)
  rw [show (5/3:ℝ)/(5/3-1) = 5/2 by norm_num] at tan
  have bb : 17*(b:ℝ) ≤ 10*M := by exact_mod_cast hb
  have pos : 0 < log 3 := log_pos (by norm_num)
  linarith only [t,tan,mul_le_mul_of_nonneg_left ratio₁ (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_left ratio₂ (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right bb pos.le, mul_nonneg (Nat.cast_nonneg M) pos.le, log_three_lt_d9]

theorem estimate {M H K g l : ℕ} {V W : Finset ℕ}
    (hm : 16 ≤ M) (hg : 0 < g) (hl : 16 ≤ l) (le : l ≤ M)
    (gap : ∀ r : ℕ, M ≤ r → r ≤ K →
        RiseSpacing.Spacing M H r ⌊lam*((r:ℝ)-M)⌋₊ g (1 + 2^20/2*((H:ℝ)+r)))
    (size : 3^(l-16) ≤ V.card + W.card)
    (hV : ∀ u ∈ V, Bought M l u)
    (hW : ∀ u ∈ W, RiseHigh.Extra M H K u) :
    l*log 3 ≤ M*(0.949955528*log 3) + 50 +
      log ((1+3^M/g : ℕ):ℝ) + log (((K:ℝ)+1)*(2*M+2)^2) := by
  have pos : 0 < log 3 := log_pos (by norm_num)
  have h₁ : 0 ≤ log ((1+3^M/g : ℕ):ℝ) := log_nonneg (by exact_mod_cast
    (Nat.le_add_right 1 (3^M/g)))
  have h₂ : 0 ≤ log (((K:ℝ)+1)*(2*M+2)^2) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])))
  by_cases low : 100*l ≤ 89*M
  · have cs : 100*(l:ℝ) ≤ 89*M := by exact_mod_cast low
    linarith only [mul_le_mul_of_nonneg_right cs pos.le,
      mul_nonneg (Nat.cast_nonneg M) pos.le,h₁,h₂]
  obtain ⟨b,hb,hi,ratio,_⟩ := RiseDepth.choose_budget hm le (by omega)
  have small : 17*b ≤ 10*M := by
    have := (RiseDepth.budget hb).trans
      (mul_le_mul_of_nonneg_right RiseDepth.beta_bounds.2.le (Nat.cast_nonneg M))
    exact_mod_cast (show 17*(b:ℝ) ≤ 10*M by linarith)
  by_cases many : 3^(l-16) ≤ 15*(l+b).choose l
  · linarith only [old hl small many,h₁,h₂]
  have h := projected hi ratio hV
  have eq : (3:ℝ)^l = 3^(l-16)*3^16 := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [eq] at h
  have lv : (3:ℝ)^(l-16) ≤ V.card + (W.card:ℝ) := by exact_mod_cast size
  have few : 15*((l+b).choose l:ℝ) < 3^(l-16) := by exact_mod_cast (Nat.lt_of_not_ge many)
  have need : (3:ℝ)^(l-16) ≤ 3*(W.card:ℝ) := by
    linarith only [h,lv,few,show 0 < (3:ℝ)^(l-16) by positivity]
  have wp : 0 < (W.card:ℝ) := by linarith only [need,show 0 < (3:ℝ)^(l-16) by positivity]
  have bd := log_le_log (by positivity) need
  rw [log_pow, Nat.cast_sub hl, log_mul (by norm_num) wp.ne'] at bd
  push_cast at bd
  linarith only [bd, RiseHigh.log_count_numeric hm hg gap hW, log_three_lt_d9]

theorem ceiling {N d K g : ℕ} (hd : 11 ≤ d) (hn : d ≤ N)
    (hk : K ≤ (N+5)*(N+5)) (full : RiseAllPayment.Full N K d)
    (hg : 0 < g)
    (gap : ∀ r : ℕ, N+5 ≤ r → r ≤ K →
      RiseSpacing.Spacing (N+5) (4*(N+5)+82) r ⌊lam*((r:ℝ)-((N+5:ℕ):ℝ))⌋₊ g
        (1 + 2^20/2*((↑(4*(N+5)+82:ℕ):ℝ)+r))) :
    ((d+5:ℕ):ℝ)*log 3 ≤ ((N+5:ℕ):ℝ)*(0.949955528*log 3) + 50 +
      log ((1+3^(N+5)/g : ℕ):ℝ) + log (((K:ℝ)+1)*(2*((N+5:ℕ):ℝ)+2)^2) := by
  obtain ⟨V,W,size,hV,hW⟩ := RiseAllPayment.represent hd hk full
  apply estimate (by omega) hg (by omega) (by omega) gap _ hV hW
  rwa [show d+5-16 = d-11 by omega]

#print axioms CollatzConjecture.RiseTen.ceiling
#print axioms ceiling
end CollatzConjecture.RiseAllCeiling

/-!
# Uniform spacing implies eventual depth bounds

Use M = N+5 and H = 4M+82. At each scale the lower gap may depend on
the excess r and on the requested loss η. Only the onset of the inequality
is uniform over the indicated range of r. All spacing claims are hypotheses.
-/

namespace CollatzConjecture.RiseLimits

open Real Filter RiseHeightRate

/-- The integer difference condition at the cut P = ⌊λ(r−M)⌋,
with the explicit error allowance for stopping threshold A. -/
def Gap (A : ℝ) (M r g : ℕ) : Prop :=
  RiseSpacing.Spacing M (4*M+82) r ⌊lam*((r:ℝ)-M)⌋₊ g
    (1 + A/2*((↑(4*M+82 : ℕ):ℝ)+r))

/-- A gap at least 3^M exp(−η M) for this single excess. -/
def AtExcess (A η : ℝ) (M r : ℕ) : Prop :=
  ∃ g : ℕ, 0 < g ∧ Gap A M r g ∧ (3:ℝ)^M * exp (-(η*M)) ≤ g

/-- Uniform subexponential loss for any of the excesses M ≤ r ≤ CM. -/
def Uniform (C : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ M : ℕ in atTop,
    ∀ r : ℕ, M ≤ r → r ≤ C*M → AtExcess (2^20) η M r

/-- The tenth-height estimate uses a smaller error and a shorter range. -/
def UniformTen : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ M : ℕ in atTop,
    ∀ r : ℕ, M < r → 10*r ≤ 11*M → AtExcess 1 η M r

/-- Equivalently, every admissible positive integer difference must
itself be at least 3^M exp(−η M). No gap sequence has to be supplied. -/
theorem atExcess_iff {A η : ℝ} {M r : ℕ} :
    AtExcess A η M r ↔
      let H := 4*M+82
      let P := ⌊lam*((r:ℝ)-M)⌋₊
      ∀ u v : ℤ, 0 < u → u < 3^M →
        (|2^(H+P)*u - 3^r*v| : ℤ) ≤ (2:ℝ)^P*(1 + A/2*((H:ℝ)+r)) →
        (3:ℝ)^M * exp (-(η*M)) ≤ u := by
  dsimp only
  constructor
  · rintro ⟨g,_,gap,low⟩ u v hu hm diff
    exact low.trans (by exact_mod_cast gap u v hu hm diff)
  · intro h
    let x := (3:ℝ)^M * exp (-(η*M))
    refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by unfold x; positivity), ?_, Nat.le_ceil _⟩
    intro u v hu hm diff
    have low : x ≤ (u.toNat:ℝ) := by
      rw [show (u.toNat:ℝ) = (u:ℝ) by exact_mod_cast Int.toNat_of_nonneg hu.le]
      exact h u v hu hm diff
    have le := Nat.ceil_le.mpr low
    exact (Int.ofNat_le.mpr le).trans_eq (Int.toNat_of_nonneg hu.le)

/-- The all-height input at any integer cap factor at least two also
supplies the weaker spacing needed for the tenth-height bound. -/
theorem Uniform.tenth {C : ℕ} (gap : Uniform C) (hc : 2 ≤ C) : UniformTen := by
  intro η hη
  filter_upwards [gap η hη] with M h
  intro r hr cap
  have h' := h r hr.le ((show r ≤ 2*M by omega).trans (Nat.mul_le_mul_right _ hc))
  obtain ⟨g,pos,s,low⟩ := h'
  refine ⟨g,pos,?_,low⟩
  intro u v hu hm diff
  apply s u v hu hm
  exact diff.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/2 ≤ 2^20/2)
      (by positivity)) _) (by positivity))

/-- Reduce the individual gaps to the worst one at this scale. -/
theorem common {A η : ℝ} {M K : ℕ} (hη : 0 < η)
    (h : ∀ r : ℕ, M ≤ r → r ≤ K → AtExcess A η M r) :
    ∃ g : ℕ, 0 < g ∧ (3:ℝ)^M * exp (-(η*M)) ≤ g ∧
      ∀ r : ℕ, M ≤ r → r ≤ K → Gap A M r g := by
  classical
  let I := Finset.Icc M K
  by_cases ne : I.Nonempty
  · have ex : ∀ r ∈ I, ∃ g : ℕ, 0 < g ∧ Gap A M r g ∧ (3:ℝ)^M * exp (-(η*M)) ≤ g :=
      fun r hr => h r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
    choose! g pos gap low using ex
    obtain ⟨r₀, h₀, least⟩ := Finset.exists_min_image I g ne
    refine ⟨g r₀, pos _ h₀, low _ h₀, ?_⟩
    intro r hr hk u v hu hm diff
    have mem : r ∈ I := Finset.mem_Icc.mpr ⟨hr,hk⟩
    exact (Int.ofNat_le.mpr (least _ mem)).trans (gap r mem u v hu hm diff)
  · refine ⟨3^M, by positivity, ?_, fun r hr hk => (ne ⟨r,Finset.mem_Icc.mpr ⟨hr,hk⟩⟩).elim⟩
    push_cast
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- Natural division in the multiplicity factor only lowers its logarithm. -/
theorem multiplicity {η : ℝ} {M g : ℕ} (hη : 0 < η) (hg : 0 < g)
    (low : (3:ℝ)^M * exp (-(η*M)) ≤ g) :
    log ((1 + 3^M/g : ℕ):ℝ) ≤ log 2 + η*M := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at low
  have q : ((3^M/g : ℕ):ℝ) ≤ exp (η*M) := by
    apply le_of_mul_le_mul_right _ (show 0 < (g:ℝ) by positivity)
    have h : ((3^M/g : ℕ):ℝ) * g ≤ (3:ℝ)^M := by exact_mod_cast Nat.div_mul_le_self (3^M) g
    exact (h.trans low).trans_eq (mul_comm _ _)
  have sum : ((1 + 3^M/g : ℕ):ℝ) ≤ 2 * exp (η*M) := by
    push_cast
    linarith only [q, one_le_exp_iff.mpr (show 0 ≤ η*M by positivity)]
  have logs := log_le_log (by positivity) sum
  rwa [log_mul (by norm_num) (by positivity), log_exp] at logs

private theorem types {M K : ℕ} (hm : 1 ≤ M) (hk : K ≤ M*M) :
    log (((K:ℝ)+1)*(2*M+2)^2) ≤ 6*log 2 + 4*log M := by
  have one : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have cap : (K:ℝ) ≤ M*(M:ℝ) := by exact_mod_cast hk
  have cost : ((K:ℝ)+1)*(2*M+2)^2 ≤ 2^6 * (M:ℝ)^4 := by
    calc
      _ ≤ (4*(M:ℝ)^2)*(4*M)^2 := by
        apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (by linarith only [one]) _)
          (by positivity) (by positivity)
        nlinarith only [one,cap]
      _ = _ := by ring
  have logs := log_le_log (by positivity) cost
  rw [log_mul (by positivity : (2:ℝ)^6 ≠ 0) (by positivity), log_pow, log_pow] at logs
  norm_num at logs
  exact logs

private theorem room {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, 60 ≤ η*M ∧ log M ≤ η*M := by
  have rise : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [rise.eventually (eventually_ge_atTop (60/η)),
    rise.eventually (Real.isLittleO_log_id_atTop.bound hη)] with M hm hlog
  have m := (div_le_iff₀ hη).mp hm
  change ‖log (M:ℝ)‖ ≤ η * ‖(M:ℝ)‖ at hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)] at hlog
  exact ⟨m.trans_eq (mul_comm _ _), (le_abs_self _).trans hlog⟩

/-- Simultaneously for all caps through C times the number of available
trits, and all fully occupied depths in C(1,11). -/
theorem all_heights {C : ℕ} (gap : Uniform C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K d : ℕ, K ≤ C*(N+5) → 11 ≤ d → d ≤ N →
      RiseAllPayment.Full N K d →
      ((d+5:ℕ):ℝ) ≤ (0.949955528 + ε)*((N+5:ℕ):ℝ) := by
  let η := ε * log 3 / 6
  have pos : 0 < log 3 := log_pos (by norm_num)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [(tendsto_add_atTop_nat 5).eventually (gap η hη),
    (tendsto_add_atTop_nat 5).eventually (room hη), eventually_ge_atTop C] with N hs hr hn
  intro K d hk hd hd' full
  have cap := hk.trans (Nat.mul_le_mul_right (N+5) (show C ≤ N+5 by omega))
  obtain ⟨g,hg,low,s⟩ := common (K := K) (M := N+5) (A := 2^20) hη
    (fun r h₁ h₂ => hs r h₁ (h₂.trans hk))
  have out := RiseAllCeiling.ceiling hd hd' cap full hg s
  have cost := multiplicity hη hg low
  have t := types (by omega : 1 ≤ N+5) cap
  obtain ⟨h₁,h₂⟩ := hr
  apply (mul_le_mul_iff_left₀ pos).mp
  unfold η at cost h₁ h₂
  linarith only [out, cost, t, h₁, h₂, log_two_lt_d9]

/-- For q ≥ M/10 after cancellation and excess at most 11M/10, the
fixed numerical bound absorbs both logarithmic losses eventually. -/
theorem tenth (gap : UniformTen) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 11 ≤ d → d ≤ N → RiseTall.Full N d →
      ((d+5:ℕ):ℝ) ≤ 0.881412*((N+5:ℕ):ℝ) := by
  let η : ℝ := 1/80000000
  have hη : 0 < η := by unfold η; norm_num
  filter_upwards [(tendsto_add_atTop_nat 5).eventually (gap η hη),
    (tendsto_add_atTop_nat 5).eventually (room hη),
    eventually_ge_atTop 20000000000] with N hs hr hn
  intro d hd hd' full
  apply RiseTen.ceiling (by omega) hd hd' full
  intro r late cap
  obtain ⟨g,hg,s,low⟩ := hs r late cap
  refine ⟨g,hg,s,?_⟩
  have cost := multiplicity hη hg low
  have h := hr.1
  unfold RiseSlack.toll
  unfold η at cost h
  linarith only [cost,h,log_two_lt_d9]

#print axioms atExcess_iff
#print axioms Uniform.tenth
#print axioms all_heights
#print axioms tenth

end CollatzConjecture.RiseLimits

/-!
# Binary scale of the excess and separation from exact equality

For M ≤ r ≤ CM the binary scale P replaces the additional r−M ternary
digits. The factor 2^H contributes at most 2^(5M) once M ≥ 82.
-/
namespace CollatzConjecture.GapScale

open Real Filter RiseHeightRate

theorem scale (C : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop,
    ∀ r : ℕ, M ≤ r → r ≤ C*M →
    let H := 4*M+82
    let P := ⌊lam*((r:ℝ)-M)⌋₊
    (2:ℝ)^P * 3^M ≤ 3^r ∧ (2:ℝ)^(H+P)*3^M ≤ exp (B*M) := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  refine ⟨5*log 2 + C*log 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (82 : ℕ)] with M hM
  intro r hr hc H P
  have diff : 0 ≤ (r:ℝ)-M := sub_nonneg.mpr (by exact_mod_cast hr)
  have hp : (P:ℝ) * log 2 ≤ log 3 * ((r:ℝ)-M) := by
    rw [← le_div_iff₀ l2, ← div_mul_eq_mul_div]
    exact Nat.floor_le (mul_nonneg (div_nonneg l3.le l2.le) diff)
  have hh : (H:ℝ) ≤ 5 * M := by
    exact_mod_cast (show H ≤ 5 * M by unfold H; omega)
  have hrc : (r:ℝ) ≤ C * (M:ℝ) := by exact_mod_cast hc
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    linarith only [hp]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, Nat.cast_add]
    linarith only [hp, mul_le_mul_of_nonneg_right hh l2.le,
      mul_le_mul_of_nonneg_right hrc l3.le]

theorem unequal {M r H P : ℕ} {u v : ℤ} (hr : M ≤ r) (hu : 0 < u) (hm : u < 3^M) :
    2^(H+P)*u ≠ 3^r*v := by
  intro he
  have hd : (3:ℤ)^M ∣ 2^(H+P)*u := by
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hr) v
  have dv : (3:ℤ)^M ∣ u := Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) hd
  exact hm.not_ge (Int.le_of_dvd hu dv)

end CollatzConjecture.GapScale

/-!
# Reduction to a two-dimensional finite slope statement

For X = 2^a u and Y = 3^b v, the local product from the forms
(X, X-Y) at infinity and (X,Y) at 2 and 3 is at most |X-Y| u / 3^b.
The external finite-slope theorem for this product is a hypothesis.
-/
namespace CollatzConjecture.SlopeCover
open Filter Real RiseLimits RiseHeightRate
open scoped Topology

def Cover : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℝ, ∀ (a b : ℕ) (u v : ℤ) (t : ℝ),
    let X := (2:ℝ)^a * u
    let Y := (3:ℝ)^b * v
    0 < u → X ≤ exp t → |Y| ≤ exp t →
    |X-Y| * u < 3^b * exp (-(ε*t)) → ∃ c ∈ S, |X-Y| = c*X

theorem separate (S : Finset ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ c ∈ S, 0 < c → ρ ≤ c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num, le_rfl,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨ρ,p,l,h⟩ := ih
    by_cases pos : 0 < a
    · refine ⟨min ρ a,lt_min p pos,(min_le_left ..).trans l,?_⟩
      intro c hc pc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact min_le_right ..
      · exact (min_le_left ..).trans (h _ hc pc)
    · refine ⟨ρ,p,l,?_⟩
      intro c hc pc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · contradiction
      · exact h _ hc pc

private theorem grow (A x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, A*n < c*exp (x*n) := by
  have hf := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (exp_pos (-x)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hx))).const_mul A
  rw [mul_zero] at hf
  filter_upwards [hf.eventually (gt_mem_nhds hc)] with n hn
  change A*((n:ℝ)^1*exp (-x)^n) < c at hn
  rw [pow_one, ← exp_nat_mul, mul_neg, mul_comm (n:ℝ) x, exp_neg, ← mul_assoc,
    ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)] at hn
  exact hn

set_option maxRecDepth 4096 in
private theorem budget (C : ℕ) {η ρ : ℝ} (he : 0 < η) (hp : 0 < ρ) :
    ∀ᶠ M : ℕ in atTop, ∀ r : ℕ, r ≤ C*M →
      let H := 4*M+82
      let E : ℝ := 1 + (2:ℝ)^20/2*((H:ℝ)+r)
      E < exp (η/2*M) ∧ E < ρ*2^H := by
  let A : ℝ := 1 + 2^20/2*(86+C)
  filter_upwards [eventually_ge_atTop 1,
    grow A (η/2) 1 (by positivity) one_pos, grow A (log 2) ρ (log_pos (by norm_num)) hp]
    with M hm h₁ h₂
  intro r hr
  dsimp only
  have bound : (1:ℝ)+2^20/2*(((4*M+82:ℕ):ℝ)+r) ≤ A*M := by
    have op : (1:ℝ) ≤ M := by exact_mod_cast hm
    have limit : (r:ℝ) ≤ (C:ℝ)*M := by exact_mod_cast hr
    unfold A
    push_cast
    linarith only [op,limit]
  rw [one_mul] at h₁
  rw [mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at h₂
  have mono : ρ*(2:ℝ)^M ≤ ρ*2^(4*M+82) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : M ≤ 4*M+82)) hp.le
  constructor
  · exact bound.trans_lt h₁
  · apply lt_of_le_of_lt bound
    apply lt_of_lt_of_le h₂
    exact mono

private theorem small {η B E M : ℝ} {a b m : ℕ} {u x : ℝ}
    (hB : 0 < B) (hE : E < exp (η/2*M)) (hs : (2:ℝ)^a*3^m ≤ 3^b)
    (hu : u < (3:ℝ)^m*exp (-(η*M))) (hp : 0 < u) (hx : x ≤ 2^a*E) :
    x*u < 3^b * exp (-(η/(2*(B+1))*((B+1)*M))) := by
  have high := (mul_lt_mul_of_pos_left hE (show (0:ℝ) < 2^a by positivity))
  calc
    _ < (2^a*exp (η/2*M)) * ((3:ℝ)^m*exp (-(η*M))) :=
      (mul_lt_mul_of_pos_right (hx.trans_lt high) hp).trans
        (mul_lt_mul_of_pos_left hu (by positivity))
    _ = ((2:ℝ)^a*3^m) * (exp (η/2*M) * exp (-(η*M))) := by ring
    _ ≤ 3^b * (exp (η/2*M) * exp (-(η*M))) := by gcongr
    _ = _ := by
      rw [← exp_add]
      congr 2
      field_simp
      ring

private theorem height {X Y B M : ℝ} (hm : 1 ≤ M)
    (hi : X ≤ exp (B*M)) (tiny : |X-Y| < X) :
    X ≤ exp ((B+1)*M) ∧ |Y| ≤ exp ((B+1)*M) := by
  have hx : 0 < X := (abs_nonneg _).trans_lt tiny
  have abs : |Y| ≤ 2*X := by
    obtain ⟨l,u⟩ := abs_lt.mp tiny
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have big : 2 * X ≤ exp ((B+1)*M) := by
    rw [add_mul,one_mul,exp_add,mul_comm]
    exact mul_le_mul hi (by linarith only [hm, add_one_le_exp M]) (by norm_num) (exp_pos _).le
  exact ⟨(by linarith only [hx,big]),abs.trans big⟩

set_option maxRecDepth 4096 in
theorem uniform (cover : Cover) (C : ℕ) : RiseLimits.Uniform C := by
  intro η he
  obtain ⟨B,hB,sc⟩ := GapScale.scale C
  let ε := η/(2*(B+1))
  obtain ⟨S,lines⟩ := cover ε (by unfold ε; positivity)
  obtain ⟨ρ,hρ,rho,sep⟩ := separate S
  filter_upwards [sc, budget C he hρ, eventually_ge_atTop 1] with M scale fees hm
  intro r hr cap
  apply atExcess_iff.mpr
  intro H P u v hu hmu diff
  let X := (2:ℝ)^(H+P)*(u:ℝ)
  let Y := (3:ℝ)^r*(v:ℝ)
  let E := 1+(2:ℝ)^20/2*((H:ℝ)+r)
  have err : |X-Y| ≤ 2^P * E := by
    unfold X Y E
    push_cast at diff
    exact diff
  have up : (0:ℝ) < u := by exact_mod_cast hu
  have lo : (1:ℝ) ≤ u := by exact_mod_cast (by omega : (1:ℤ) ≤ u)
  have um : (u:ℝ) < 3^M := by exact_mod_cast hmu
  have xp : 0 < X := by unfold X; positivity
  obtain ⟨cost,ht⟩ := scale r hr cap
  obtain ⟨paid,near⟩ := fees r cap
  have high : X ≤ exp (B*M) :=
    (mul_le_mul_of_nonneg_left um.le (by positivity : (0:ℝ) ≤ 2^(H+P))).trans ht
  have close : |X-Y| < ρ * X := by
    calc
      _ < 2^P*(ρ*(2:ℝ)^H) := err.trans_lt (mul_lt_mul_of_pos_left near (by positivity))
      _ = ρ*(2:ℝ)^(H+P) := by rw [pow_add]; ring
      _ ≤ ρ*X := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) lo) hρ.le
  have mx := height (by exact_mod_cast hm) high
    (close.trans_le (mul_le_of_le_one_left xp.le rho))
  by_contra! fail
  have product : |X-Y| * u < 3^r * exp (-(ε*((B+1)*M))) :=
    small hB paid cost fail up err
  obtain ⟨c,hc,eq⟩ := lines (H+P) r u v ((B+1)*M) hu mx.1 mx.2 product
  change |X-Y| = c*X at eq
  have ne : X ≠ Y := by
    unfold X Y
    exact_mod_cast GapScale.unequal (H:=H) (P:=P) (v:=v) hr hu hmu
  have pos : 0 < c*X := eq ▸ (abs_pos.mpr (sub_ne_zero.mpr ne))
  have cp := pos_of_mul_pos_left pos xp.le
  exact close.not_ge (eq.symm ▸ mul_le_mul_of_nonneg_right (sep c hc cp) xp.le :
    ρ * X ≤ |X-Y|)

theorem all_heights (cover : Cover) (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K d : ℕ, K ≤ C*(N+5) → 11 ≤ d → d ≤ N →
      RiseAllPayment.Full N K d →
      ((d+5:ℕ):ℝ) ≤ (0.949955528 + ε)*((N+5:ℕ):ℝ) :=
  RiseLimits.all_heights (uniform cover C) ε hε

theorem tenth (cover : Cover) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 11 ≤ d → d ≤ N → RiseTall.Full N d →
      ((d+5:ℕ):ℝ) ≤ 0.881412*((N+5:ℕ):ℝ) :=
  RiseLimits.tenth ((uniform cover 2).tenth le_rfl)

#print axioms uniform
#print axioms all_heights
#print axioms tenth
end CollatzConjecture.SlopeCover
