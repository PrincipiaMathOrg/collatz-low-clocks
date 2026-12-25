import Mathlib

/-!
# Two-level cycles: `5000 K Λ ≥ 1` on `[10^200, 10^500]`, kernel-checked

Same certificate as `TwoLevelKLambda` (n-acc02076a7) at 1100 digits: `log 2`, `log 3 - log 2` from
3656 and 2307 floored series terms, and a 13513-step Stern–Brocot walk for `log₂ 3` with the
coverage check `s P ≤ 5000 a² (r L2lo - s L3hi)`. Result `klam`: for `10^200 ≤ K ≤ 10^500`
and `3^K < 2^S`, `5000 K (S log 2 - K log 3) ≥ 1`.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.TwoLevelKLambda2

open Finset

/-- The precision `10^1100`. -/
@[irreducible] def P : ℕ := 10 ^ 1100

/-- `ser b n = ∑_{i<n} ⌊10^1100 / ((i+1) b^(i+1))⌋`. -/
def ser (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ser b i + P / ((i + 1) * b ^ (i + 1))

theorem ser_bounds (b : ℕ) (hb : 0 < b) (n : ℕ) :
    (ser b n : ℝ) ≤ P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ∧
    P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ≤ ser b n + n := by
  induction n with
  | zero => simp [ser]
  | succ i ih =>
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hm : 0 < (i + 1) * b ^ (i + 1) := by positivity
    have hmr : (0 : ℝ) < (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    have ht : (1 / (b : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) =
        1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
      rw [div_pow, one_pow, div_div]; push_cast; ring
    have h1 : ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) ≤
        (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) := by
      rw [mul_one_div]; exact Nat.cast_div_le
    have h2 : (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) ≤
        ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) + 1 := by
      rw [mul_one_div, div_le_iff₀ hmr]
      have h3 := Nat.lt_div_mul_add (a := P) hm
      have h4 : (P : ℝ) < ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) *
          (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) + (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast h3
      linarith
    have e : ser b (i + 1) = ser b i + P / ((i + 1) * b ^ (i + 1)) := rfl
    rw [sum_range_succ, mul_add, ht, e, Nat.cast_add, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- `ser 2 3656`, checked by the kernel. -/
@[irreducible] def A : ℕ := 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449795523912047517268157493206515552473413952588295045300709532636664265410423915781495204374043038550080194417064167151864471283996817178454695702627163106454615025720740248163777338963855069526066834113727387372292895649354702576265209885969320196505855476470330679365443254763274495125040606943814710468994650622016772042452452961268794654619316517468139267250410380254625965686914419287160829380317271436778265487756648508567407764845146443994046142260319309673540257444607030809608504748663852313818167675143866747664789088143714198549423151997354880375165861275352916610007105355824987941472950929311389715599820565439287170007218085761025236889213244971389320378439353088774825970171559107088236836275898425891853530243634214367061189236789192372314672321720534016492568727477823445353476481149418642386776774406069562657379600867076257199184734022651462837904883062033061144630073717697

/-- `ser 3 2307`, checked by the kernel. -/
@[irreducible] def B : ℕ := 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243519835500993198906666022046928643261922020143141356590647144257798977212287501125084608267728730249389046536373987885153862898022136532955814739686618971062149014663037531726385545833770169572192659492655130223368905557182923545632653505318345067771981377377193812311953880364895006726149079944476695962724546210002541688259282820228256246509137804123144114324842553585491712608146988068484235171192881917448494019176005416865942945381667420501050956569563173620112284005996967337199369831625303597560850106183865096172981978941613833228705844563725380276213263074105386724277509315508678480727301008997329787916499512997959736990645705830899575621508931067739459993489244298723733240303557854954761723250913937276235980029455370522581016884233941677258003948937789864781826528091188157431872026442050593332574893659612486050476405894379757530588013297359021695779525922283215182672362152906844573600270818474170010001412279108147253135638

theorem ser2 : ser 2 3656 = A := by decide +kernel

theorem ser3 : ser 3 2307 = B := by decide +kernel

theorem P_le2 : P ≤ 2 ^ 3656 := by decide +kernel

theorem P_le3 : P ≤ 2 * 3 ^ 2307 := by decide +kernel

theorem P_pos : (0 : ℝ) < P := by unfold P; positivity

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 4000 in
theorem log2_bounds : (A : ℝ) - 1 ≤ P * Real.log 2 ∧ (P : ℝ) * Real.log 2 ≤ A + 3657 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num) 3656
  have hb := ser_bounds 2 (by norm_num) 3656
  rw [ser2] at hb
  try simp only [Nat.cast_ofNat] at hb
  have e : Real.log (1 - 1 / 2) = - Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have ea : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  have h3 : (1 / 2 : ℝ) ^ (3656 + 1) / (1 - 1 / 2) = 1 / (2 ^ 3656) := by norm_num
  rw [e, ea, h3] at h
  have hT : (0 : ℝ) < 2 ^ 3656 := by positivity
  have h2 : (P : ℝ) ≤ 2 ^ 3656 := by exact_mod_cast P_le2
  generalize (∑ i ∈ range 3656, (1 / (2 : ℝ)) ^ (i + 1) / (i + 1)) = σ at h hb
  generalize (2 ^ 3656 : ℝ) = T at h hT h2
  have herr : (P : ℝ) * (1 / T) ≤ 1 := by
    rw [mul_one_div, div_le_one hT]; exact h2
  have hab := abs_le.1 h
  have hP0 : (0 : ℝ) ≤ P := P_pos.le
  have m1 : (P : ℝ) * σ - P * Real.log 2 ≤ P * (1 / T) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [hab.2]) hP0
  have m2 : -((P : ℝ) * (1 / T)) ≤ P * σ - P * Real.log 2 := by
    rw [← mul_sub, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hab.1]) hP0
  constructor <;> linarith [hb.1, hb.2]

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 4000 in
theorem log32_bounds : (B : ℝ) - 1 ≤ P * (Real.log 3 - Real.log 2) ∧
    (P : ℝ) * (Real.log 3 - Real.log 2) ≤ B + 2308 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num) 2307
  have hb := ser_bounds 3 (by norm_num) 2307
  rw [ser3] at hb
  try simp only [Nat.cast_ofNat] at hb
  have e : Real.log (1 - 1 / 3) = - (Real.log 3 - Real.log 2) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have ea : |(1 : ℝ) / 3| = 1 / 3 := by norm_num
  have h3 : (1 / 3 : ℝ) ^ (2307 + 1) / (1 - 1 / 3) = 1 / (2 * 3 ^ 2307) := by norm_num
  rw [e, ea, h3] at h
  have hT : (0 : ℝ) < 2 * 3 ^ 2307 := by positivity
  have h2 : (P : ℝ) ≤ 2 * 3 ^ 2307 := by exact_mod_cast P_le3
  generalize (∑ i ∈ range 2307, (1 / (3 : ℝ)) ^ (i + 1) / (i + 1)) = σ at h hb
  generalize (2 * 3 ^ 2307 : ℝ) = T at h hT h2
  have herr : (P : ℝ) * (1 / T) ≤ 1 := by
    rw [mul_one_div, div_le_one hT]; exact h2
  have hab := abs_le.1 h
  have hP0 : (0 : ℝ) ≤ P := P_pos.le
  have m1 : (P : ℝ) * σ - P * (Real.log 3 - Real.log 2) ≤ P * (1 / T) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [hab.2]) hP0
  have m2 : -((P : ℝ) * (1 / T)) ≤ P * σ - P * (Real.log 3 - Real.log 2) := by
    rw [← mul_sub, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hab.1]) hP0
  constructor <;> linarith [hb.1, hb.2]

@[irreducible] def L2lo : ℕ := A - 1
@[irreducible] def L2hi : ℕ := A + 3657
@[irreducible] def L3lo : ℕ := A + B - 2
@[irreducible] def L3hi : ℕ := A + B + 5965

theorem A_ge : 2 ≤ A := by decide +kernel

theorem logs : (L2lo : ℝ) ≤ P * Real.log 2 ∧ (P : ℝ) * Real.log 2 ≤ L2hi ∧
    (L3lo : ℝ) ≤ P * Real.log 3 ∧ (P : ℝ) * Real.log 3 ≤ L3hi := by
  have h2 := log2_bounds
  have h3 := log32_bounds
  have hA := A_ge
  unfold L2lo L2hi L3lo L3hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  refine ⟨by linarith [h2.1], by linarith [h2.2], ?_, ?_⟩
  · linarith [h2.1, h3.1]
  · linarith [h2.2, h3.2]

/-- The row factor `d(K) = 5000` on `[10^200, 10^500]`. -/
def dK (_K : ℕ) : ℕ := 5000

theorem dK_mono {a b : ℕ} (h : a ≤ b) : dK a ≤ dK b := by
  unfold dK; exact le_refl _

@[irreducible] def LO : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

@[irreducible] def H : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- The Stern–Brocot walk with coverage checks (fuel, bracket `p/q < β < r/s`, first uncovered
denominator `cur`). -/
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, cur => decide (H < cur)
  | f + 1, p, q, r, s, cur =>
    if H < cur then true else
      (decide (q + s ≤ cur) ||
        decide (s * P ≤ dK (max cur LO) * max cur LO * max cur LO * (r * L2lo - s * L3hi))) &&
      (if (p + r) * L2hi < (q + s) * L3lo then walk f (p + r) (q + s) r s (max cur (q + s))
       else if (q + s) * L3hi < (p + r) * L2lo then walk f p q (p + r) (q + s) (max cur (q + s))
       else false)

theorem walk_ok : walk 14000 1 1 2 1 1 = true := by decide +kernel

/-- Between `p/q` and `r/s` with `qr - ps = 1` only denominators `≥ q + s` occur. -/
theorem bracket {p q r s K S : ℕ} (hb : q * r = p * s + 1) (h1 : p * K < S * q)
    (hK : K < q + s) : r * K ≤ S * s := by
  by_contra hc
  push_neg at hc
  have e : (K : ℤ) = q * (r * K - S * s) + s * (S * q - p * K) := by
    have : ((q * r : ℕ) : ℤ) = ((p * s + 1 : ℕ) : ℤ) := by rw [hb]
    push_cast at this
    linear_combination (-(K : ℤ)) * this
  have a1 : (1 : ℤ) ≤ r * K - S * s := by
    have : ((S * s : ℕ) : ℤ) < ((r * K : ℕ) : ℤ) := by exact_mod_cast hc
    push_cast at this; linarith
  have a2 : (1 : ℤ) ≤ S * q - p * K := by
    have : ((p * K : ℕ) : ℤ) < ((S * q : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at this; linarith
  have hq : (0 : ℤ) ≤ q := by positivity
  have hs : (0 : ℤ) ≤ s := by positivity
  have : (K : ℤ) ≥ q + s := by nlinarith
  have : ((K : ℕ) : ℤ) < ((q + s : ℕ) : ℤ) := by exact_mod_cast hK
  push_cast at this
  linarith

theorem walk_sound (f : ℕ) : ∀ p q r s cur : ℕ, walk f p q r s cur = true → 0 < s →
    (p : ℝ) * Real.log 2 < q * Real.log 3 → (s : ℝ) * Real.log 3 < r * Real.log 2 →
    q * r = p * s + 1 →
    ∀ K S : ℕ, cur ≤ K → LO ≤ K → K ≤ H → (K : ℝ) * Real.log 3 < S * Real.log 2 →
    1 ≤ (dK K : ℝ) * K * (S * Real.log 2 - K * Real.log 3) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g2l, g2h, g3l, g3h⟩ := logs
  have hP := P_pos
  induction f with
  | zero =>
    intro p q r s cur hw _ _ _ _ K S hc _ hH _
    simp only [walk, decide_eq_true_eq] at hw
    omega
  | succ f ih =>
    intro p q r s cur hw hs0 hpq hrs hb K S hc hLO hH hΛ
    simp only [walk] at hw
    by_cases hHc : H < cur
    · omega
    rw [if_neg hHc, Bool.and_eq_true] at hw
    obtain ⟨hchk, hrest⟩ := hw
    by_cases hKq : K < q + s
    · -- covered here
      have hchk' : s * P ≤ dK (max cur LO) * max cur LO * max cur LO * (r * L2lo - s * L3hi) := by
        rcases Bool.or_eq_true_iff.1 hchk with h | h
        · simp only [decide_eq_true_eq] at h; omega
        · simpa using h
      set a := max cur LO with ha
      have haK : a ≤ K := max_le hc hLO
      -- S/K ≥ r/s
      have h1 : p * K < S * q := by
        have hK0 : (0 : ℝ) < K := by
          have : (0 : ℕ) < K := lt_of_lt_of_le (by unfold LO; norm_num) hLO
          exact_mod_cast this
        have : (p : ℝ) * K * Real.log 2 < S * q * Real.log 2 := by
          have e1 := mul_lt_mul_of_pos_right hpq hK0
          have e2 := mul_lt_mul_of_pos_left hΛ (show (0 : ℝ) < q by
            rcases Nat.eq_zero_or_pos q with h0 | h0
            · subst h0; simp at hb
            · exact_mod_cast h0)
          linarith
        have := lt_of_mul_lt_mul_right this hl2.le
        exact_mod_cast this
      have hrK := bracket hb h1 hKq
      -- positivity of the bracket gap
      have hsub : s * L3hi < r * L2lo := by
        by_contra hn
        push_neg at hn
        rw [Nat.sub_eq_zero_of_le hn, mul_zero] at hchk'
        have : 0 < s * P := Nat.mul_pos hs0 (by unfold P; positivity)
        omega
      have hgap : ((r * L2lo - s * L3hi : ℕ) : ℝ) ≤ P * (r * Real.log 2 - s * Real.log 3) := by
        rw [Nat.cast_sub hsub.le]
        push_cast
        have := mul_le_mul_of_nonneg_left g2l (Nat.cast_nonneg r)
        have := mul_le_mul_of_nonneg_left g3h (Nat.cast_nonneg s)
        linarith
      have hchkR : (s : ℝ) * P ≤ (dK a : ℝ) * a * a * ((r * L2lo - s * L3hi : ℕ) : ℝ) := by
        exact_mod_cast hchk'
      have hrKR : (r : ℝ) * K ≤ S * s := by exact_mod_cast hrK
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
      have hgap0 : (0 : ℝ) ≤ r * Real.log 2 - s * Real.log 3 := by
        have : (0 : ℝ) < ((r * L2lo - s * L3hi : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_pos_of_lt hsub
        exact (pos_of_mul_pos_right (lt_of_lt_of_le this hgap) hP.le).le
      -- s Λ ≥ K (r log 2 - s log 3)
      have hsΛ : (K : ℝ) * (r * Real.log 2 - s * Real.log 3) ≤
          s * (S * Real.log 2 - K * Real.log 3) := by
        have := mul_le_mul_of_nonneg_right hrKR hl2.le
        linarith
      have haR : (a : ℝ) ≤ K := by exact_mod_cast haK
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hdR : (dK a : ℝ) ≤ dK K := by exact_mod_cast dK_mono haK
      have hd0 : (0 : ℝ) ≤ dK a := Nat.cast_nonneg _
      set g := r * Real.log 2 - s * Real.log 3 with hg
      set Λ := (S : ℝ) * Real.log 2 - K * Real.log 3 with hΛd
      -- chain
      have c1 : (s : ℝ) * P ≤ dK a * a * a * (P * g) :=
        le_trans hchkR (mul_le_mul_of_nonneg_left hgap (by positivity))
      have c2 : (dK a : ℝ) * a * a * g ≤ dK K * K * (K * g) := by
        have h5 : (dK a : ℝ) * a * a ≤ dK K * K * K := by
          have := mul_le_mul hdR haR ha0 (by positivity)
          exact mul_le_mul this haR ha0 (by positivity)
        have := mul_le_mul_of_nonneg_right h5 hgap0
        linarith
      have c3 : (dK K : ℝ) * K * (K * g) ≤ dK K * K * (s * Λ) :=
        mul_le_mul_of_nonneg_left hsΛ (by positivity)
      have c23 := mul_le_mul_of_nonneg_left (le_trans c2 c3) hP.le
      have c4 : (s * P : ℝ) * 1 ≤ (s * P) * (dK K * K * Λ) := by linarith
      exact le_of_mul_le_mul_left c4 (by positivity)
    · push_neg at hKq
      have hc' : max cur (q + s) ≤ K := max_le hc hKq
      split_ifs at hrest with hA hB
      · apply ih (p + r) (q + s) r s _ hrest hs0 _ hrs _ K S hc' hLO hH hΛ
        · have : (((p + r) * L2hi : ℕ) : ℝ) < (((q + s) * L3lo : ℕ) : ℝ) := by exact_mod_cast hA
          push_cast at this
          have e1 := mul_le_mul_of_nonneg_left g2h (show (0 : ℝ) ≤ (p : ℝ) + r by positivity)
          have e2 := mul_le_mul_of_nonneg_left g3l (show (0 : ℝ) ≤ (q : ℝ) + s by positivity)
          have : ((p : ℝ) + r) * Real.log 2 * P < ((q : ℝ) + s) * Real.log 3 * P := by linarith
          push_cast
          exact lt_of_mul_lt_mul_right this hP.le
        · linarith [hb]
      · apply ih p q (p + r) (q + s) _ hrest (by omega) hpq _ _ K S hc' hLO hH hΛ
        · have : (((q + s) * L3hi : ℕ) : ℝ) < (((p + r) * L2lo : ℕ) : ℝ) := by exact_mod_cast hB
          push_cast at this
          have e1 := mul_le_mul_of_nonneg_left g2l (show (0 : ℝ) ≤ (p : ℝ) + r by positivity)
          have e2 := mul_le_mul_of_nonneg_left g3h (show (0 : ℝ) ≤ (q : ℝ) + s by positivity)
          have : ((q : ℝ) + s) * Real.log 3 * P < ((p : ℝ) + r) * Real.log 2 * P := by linarith
          push_cast
          exact lt_of_mul_lt_mul_right this hP.le
        · linarith [hb]

/-- **The `K Λ` table.** For `10^200 ≤ K ≤ 10^500` and `3^K < 2^S`: `5000 K Λ ≥ 1`. -/
theorem klam {K S : ℕ} (h1 : LO ≤ K) (h2 : K ≤ H)
    (hΛ : (K : ℝ) * Real.log 3 < S * Real.log 2) :
    1 ≤ (dK K : ℝ) * K * (S * Real.log 2 - K * Real.log 3) := by
  apply walk_sound 14000 1 1 2 1 1 walk_ok (by norm_num) _ _ (by norm_num) K S
    (le_trans (by unfold LO; norm_num) h1) h1 h2 hΛ
  · simp only [Nat.cast_one, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end CollatzConjecture.TwoLevelKLambda2
