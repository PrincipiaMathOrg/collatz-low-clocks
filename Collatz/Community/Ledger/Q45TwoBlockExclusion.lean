import Collatz.Community.Ledger.MerleFiniteBridge

/-!
A new finite two-block obstruction for the q45 shape in the m=169 census.
The finite arithmetic certificate is unconditional. The connection to an
actual cycle requires the published root/floor and prefix-budget bounds;
those analytic/computational inputs are not asserted as axioms here.
-/
namespace CollatzConjecture.Q45TwoBlockExclusion

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def rootLo : ℕ := 2505629421834653605942533
def rootHi : ℕ := 2505634374454258582968792
def qNumerator : ℕ := 46212775212597783410112896723777840634301805170722113
def dNumerator : ℕ := 46212775212597696719524546626291032322617623867717049
def lowerDenominator : ℕ := qNumerator * (2^131+1) + 2^256
def blockNumerator (k e : ℕ) : ℕ := 3^k + (2^e-1)*2^k
def windowLo (k e : ℕ) : ℕ :=
  max rootLo (blockNumerator k e * 2^387 / (3^k * lowerDenominator))
def windowHi (k e : ℕ) : ℕ :=
  min rootHi (blockNumerator k e * 2^256 / (3^k * dNumerator))
def rowOk (k e : ℕ) : Prop :=
  k=0 ∨ e=0 ∨ 3^k*(rootHi+1) ≤ 2^(k+e+100) ∨
  (windowLo k e + 2^k) / 2^(k+1) = (windowHi k e + 1 + 2^k) / 2^(k+1)

instance (k e : ℕ) : Decidable (rowOk k e) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Exact finite computation; kernel reduction only, no native evaluation. -/
theorem finite_certificate : ∀ k : Fin 82, ∀ e : Fin 29, rowOk k e := by
  decide

private theorem fall_cap_certificate : ∀ k : Fin 82,
    3^(k:ℕ)*(rootHi+1) ≤ 2^((k:ℕ)+129) := by
  decide

private theorem no_odd_multiple_in_window (lo hi n k a : ℕ)
    (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hodd : n+1 = 2^k*(2*a+1))
    (hgrid : (lo+2^k)/2^(k+1) = (hi+1+2^k)/2^(k+1)) : False := by
  have hm : 0 < 2^(k+1) := by positivity
  have heq : n+1+2^k = 2^(k+1)*(a+1) := by
    rw [pow_succ]
    nlinarith [hodd]
  have hlt : (lo+2^k)/2^(k+1) < a+1 := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    nlinarith
  have hle : a+1 ≤ (hi+1+2^k)/2^(k+1) := by
    apply (Nat.le_div_iff_mul_le hm).2
    nlinarith
  omega

/-- No integer root in the published interval can meet the first-block
residue, first-minimum floor, and the two derived rational budget bounds. -/
theorem no_feasible_prefix_window (n k e a : ℕ)
    (hnlo : rootLo ≤ n) (hnhi : n ≤ rootHi)
    (hkpos : 0 < k) (hk : k < 82) (hepos : 0 < e) (he : e < 29)
    (hfloor : 2^(k+e+100) < 3^k*(rootHi+1))
    (hodd : n+1 = 2^k*(2*a+1))
    (hlower : blockNumerator k e * 2^387 ≤ n*3^k*lowerDenominator)
    (hupper : n*3^k*dNumerator ≤ blockNumerator k e * 2^256) : False := by
  have hp : 0 < 3^k * lowerDenominator := by
    unfold lowerDenominator qNumerator
    positivity
  have hd : 0 < 3^k * dNumerator := by
    unfold dNumerator
    positivity
  have hlo : windowLo k e ≤ n := by
    apply max_le hnlo
    have h : blockNumerator k e * 2^387 / (3^k * lowerDenominator) < n+1 := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      nlinarith [hlower]
    omega
  have hhi : n ≤ windowHi k e := by
    apply le_min hnhi
    exact (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_assoc] using hupper)
  have hrow := finite_certificate ⟨k,hk⟩ ⟨e,he⟩
  change rowOk k e at hrow
  unfold rowOk at hrow
  rcases hrow with h | h | h | h
  · omega
  · omega
  · exact (not_le_of_gt hfloor) h
  · exact no_odd_multiple_in_window _ _ _ _ _ hlo hhi hodd h

private theorem scaled_window_bounds (n N P T R b Z n₂ : ℕ)
    (hT : 0 < T) (hB : b+R = N*T)
    (hstate : R*Z*n₂ = n*P*T+b) (hZ : 2 ≤ Z) (hn₂ : 2^130 ≤ n₂)
    (hlo : n*P*T*dNumerator ≤ b*2^256)
    (hhi : b*2^256 ≤ n*P*T*qNumerator) :
    N*2^387 ≤ n*P*lowerDenominator ∧ n*P*dNumerator ≤ N*2^256 := by
  have hsmall : 2^131 ≤ Z*n₂ := by
    calc
      2^131 = 2*2^130 := by norm_num
      _ ≤ Z*n₂ := Nat.mul_le_mul hZ hn₂
  have hR : R*2^131 ≤ n*P*T+b := by
    calc
      _ ≤ R*(Z*n₂) := Nat.mul_le_mul_left R hsmall
      _ = n*P*T+b := by nlinarith [hstate]
  have hRscaled : R*2^387 ≤ n*P*T*(2^256+qNumerator) := by
    calc
      _ = (R*2^131)*2^256 := by norm_num; ring
      _ ≤ (n*P*T+b)*2^256 := Nat.mul_le_mul_right _ hR
      _ ≤ n*P*T*(2^256+qNumerator) := by nlinarith [hhi]
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := T) _ hT
    calc
      _ = (b+R)*2^387 := by rw [hB]; ring
      _ = (b*2^256)*2^131+R*2^387 := by norm_num; ring
      _ ≤ (n*P*T*qNumerator)*2^131+n*P*T*(2^256+qNumerator) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hhi) hRscaled
      _ = (n*P*lowerDenominator)*T := by unfold lowerDenominator; ring
  · apply Nat.le_of_mul_le_mul_right (c := T) _ hT
    calc
      _ = n*P*T*dNumerator := by ring
      _ ≤ b*2^256 := hlo
      _ ≤ (N*T)*2^256 := Nat.mul_le_mul_right _ (by omega)
      _ = (N*2^256)*T := by ring

def clearedBeta (k e h : ℕ) : ℕ :=
  (3^k-2^k)*3^h+2^(k+e)*(3^h-2^h)

private theorem clearedBeta_identity (k e h : ℕ) :
    clearedBeta k e h+2^(k+e+h) = blockNumerator k e * 3^h := by
  have hk : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have hh : 2^h ≤ 3^h := Nat.pow_le_pow_left (by decide : 2 ≤ 3) h
  have he : 1 ≤ 2^e := Nat.one_le_pow _ _ (by decide)
  have hN : blockNumerator k e = (3^k-2^k)+2^(k+e) := by
    unfold blockNumerator
    calc
      _ = (3^k-2^k+2^k)+(2^e-1)*2^k := by rw [Nat.sub_add_cancel hk]
      _ = (3^k-2^k)+((2^e-1)+1)*2^k := by ring
      _ = (3^k-2^k)+2^(k+e) := by rw [Nat.sub_add_cancel he,pow_add]; ring
  unfold clearedBeta
  rw [pow_add (2:ℕ) (k+e) h]
  calc
    _ = (3^k-2^k)*3^h+2^(k+e)*((3^h-2^h)+2^h) := by ring
    _ = ((3^k-2^k)+2^(k+e))*3^h := by rw [Nat.sub_add_cancel hh]; ring
    _ = blockNumerator k e*3^h := by rw [hN]

/-- This rules out every two-block integer prefix satisfying the published
q45 root/floor bounds and the two exact, scaled prefix-budget inequalities.
There is no prescribed later profile or bounded second rise/fall. -/
theorem no_two_block_prefix (n n₁ n₂ k e h f a : ℕ)
    (hnlo : rootLo ≤ n) (hnhi : n ≤ rootHi)
    (hkpos : 0 < k) (hepos : 0 < e) (hfpos : 0 < f)
    (hodd : n+1 = 2^k*(2*a+1))
    (hfirst : 2^(k+e)*n₁+2^k = 3^k*(n+1))
    (hsecond : 2^(h+f)*n₂+2^h = 3^h*(n₁+1))
    (hn₁ : 2^100 ≤ n₁) (hn₂ : 2^130 ≤ n₂)
    (hbudgetLo : n*3^k*3^h*dNumerator ≤ clearedBeta k e h*2^256)
    (hbudgetHi : clearedBeta k e h*2^256 ≤ n*3^k*3^h*qNumerator) : False := by
  have hk : k < 82 := by
    have hroot : rootHi+1 < 2^82 := by norm_num [rootHi]
    have hpow : 2^k ≤ n+1 := by nlinarith [hodd]
    by_contra hk
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 82 ≤ k)
    omega
  have hfloor : 2^(k+e+100) < 3^k*(rootHi+1) := by
    have hp : 0 < 2^k := by positivity
    have h₁ := Nat.mul_le_mul_left (2^(k+e)) hn₁
    have h₂ := Nat.mul_le_mul_left (3^k) (by omega : n+1 ≤ rootHi+1)
    rw [pow_add (2:ℕ) (k+e) 100]
    nlinarith
  have he : e < 29 := by
    have hcap := fall_cap_certificate ⟨k,hk⟩
    change 3^k*(rootHi+1) ≤ 2^(k+129) at hcap
    by_contra he
    have h := Nat.pow_le_pow_right (n := 2) (by decide)
      (by omega : k+129 ≤ k+e+100)
    omega
  have hB := clearedBeta_identity k e h
  have hstate : 2^(k+e+h)*2^f*n₂ = n*3^k*3^h+clearedBeta k e h := by
    have h₁ := congrArg (fun z : ℕ => z*3^h) hfirst
    have h₂ := congrArg (fun z : ℕ => z*2^(k+e)) hsecond
    have he : 1 ≤ 2^e := Nat.one_le_pow _ _ (by decide)
    have hN : blockNumerator k e + 2^k = 3^k+2^(k+e) := by
      unfold blockNumerator
      calc
        _ = 3^k+((2^e-1)+1)*2^k := by ring
        _ = 3^k+2^(k+e) := by rw [Nat.sub_add_cancel he,pow_add]; ring
    have hBm := congrArg (fun z : ℕ => z*3^h) hN
    rw [pow_add (2:ℕ) h f] at h₂
    rw [pow_add (2:ℕ) (k+e) h] at hB ⊢
    nlinarith [hB,hBm,h₁,h₂]
  have hz : 2 ≤ 2^f := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ f)
  have hb := scaled_window_bounds n (blockNumerator k e) (3^k) (3^h)
    (2^(k+e+h)) (clearedBeta k e h) (2^f) n₂
    (by positivity) hB hstate hz hn₂ hbudgetLo hbudgetHi
  exact no_feasible_prefix_window n k e a hnlo hnhi hkpos hk hepos he hfloor hodd hb.1 hb.2

def oddCount : ℕ := 31150961018190238869556
def shortcutPeriod : ℕ := 49373105075258054570781
noncomputable def logDefect : ℝ :=
  (shortcutPeriod:ℝ)*Real.log 2-(oddCount:ℝ)*Real.log 3
def tailNumerator : ℕ :=
  10038084342269931957460429815093356815685431533159070188257612937054563145445841699238674448452466889649227057594519
def tailBudget : ℚ := tailNumerator/2^512
def qRat : ℚ := qNumerator/2^256
def dRat : ℚ := dNumerator/2^256
def defectLo : ℚ :=
  shortcutPeriod*Logs23.L2lo-oddCount*(Logs23.L2hi+Logs23.L32hi)
def defectHi : ℚ :=
  shortcutPeriod*Logs23.L2hi-oddCount*(Logs23.L2lo+Logs23.L32lo)
def smallLogLo (z : ℚ) : ℚ := 2*Logs23.atanhSum (z/(2+z)) 2
def smallLogHi (z : ℚ) : ℚ :=
  2*(Logs23.atanhSum (z/(2+z)) 2+(z/(2+z))^5/(1-(z/(2+z))^2))

private theorem numerical_log_certificate :
    defectHi ≤ smallLogLo qRat ∧ smallLogHi dRat ≤ defectLo-tailBudget := by
  decide +kernel

private theorem small_log_bounds (z : ℚ) (hz : 0 ≤ z) :
    (smallLogLo z:ℝ) ≤ Real.log (1+(z:ℝ)) ∧
    Real.log (1+(z:ℝ)) ≤ (smallLogHi z:ℝ) := by
  let x : ℚ := z/(2+z)
  have hden : 0 < 2+z := by linarith
  have hx₀ : 0 ≤ x := div_nonneg hz (le_of_lt hden)
  have hx₁ : x < 1 := by dsimp [x]; exact (div_lt_one hden).2 (by linarith)
  have heq : (1+x)/(1-x) = 1+z := by
    dsimp [x]
    field_simp
    ring
  have heqR : (1+(x:ℝ))/(1-(x:ℝ)) = 1+(z:ℝ) := by exact_mod_cast heq
  obtain ⟨hlo,hhi⟩ := Logs23.half_log_bounds hx₀ hx₁ 2
  rw [heqR] at hlo hhi
  unfold smallLogLo smallLogHi
  change ((2*Logs23.atanhSum x 2:ℚ):ℝ) ≤ _ ∧
    _ ≤ ((2*(Logs23.atanhSum x 2+x^5/(1-x^2)):ℚ):ℝ)
  push_cast at hlo hhi ⊢
  constructor <;> linarith

theorem logDefect_bounds : (defectLo:ℝ) ≤ logDefect ∧ logDefect ≤ (defectHi:ℝ) := by
  have hp : (0:ℝ) ≤ shortcutPeriod := by positivity
  have hk : (0:ℝ) ≤ oddCount := by positivity
  obtain ⟨h2lo,h2hi⟩ := Logs23.log_two_bounds
  obtain ⟨h3lo,h3hi⟩ := Logs23.log_three_bounds
  unfold defectLo defectHi logDefect
  push_cast at h3lo h3hi ⊢
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left h2lo hp) (mul_le_mul_of_nonneg_left h3hi hk),
    sub_le_sub (mul_le_mul_of_nonneg_left h2hi hp) (mul_le_mul_of_nonneg_left h3lo hk)⟩

/-- Both logarithmic budget constants are checked against the exact q45 defect.
The only later-cycle data here are the explicitly displayed tailBudget. -/
theorem logarithmic_parameter_bounds :
    logDefect ≤ Real.log (1+(qRat:ℝ)) ∧
    Real.log (1+(dRat:ℝ)) ≤ logDefect-(tailBudget:ℝ) := by
  obtain ⟨hlo,hhi⟩ := logDefect_bounds
  have hq := (Rat.cast_le (K:=ℝ)).mpr numerical_log_certificate.1
  have hd := (Rat.cast_le (K:=ℝ)).mpr numerical_log_certificate.2
  push_cast at hd
  have hqlog := (small_log_bounds qRat (by norm_num [qRat,qNumerator])).1
  have hdlog := (small_log_bounds dRat (by norm_num [dRat,dNumerator])).2
  exact ⟨hhi.trans (hq.trans hqlog), hdlog.trans (hd.trans (sub_le_sub_right hlo _))⟩

noncomputable def prefixRatio (n k e h : ℕ) : ℝ :=
  (clearedBeta k e h:ℝ)/((n:ℝ)*3^k*3^h)

/-- Complete finite obstruction with the actual q45 logarithmic defect.
External inputs are the root/minimum floors and the ordinary cycle prefix
log bounds. The numerical logarithmic enclosures are proved, not assumed. -/
theorem no_two_block_prefix_of_log_bounds (n n₁ n₂ k e h f a : ℕ)
    (hnlo : rootLo ≤ n) (hnhi : n ≤ rootHi)
    (hkpos : 0 < k) (hepos : 0 < e) (hfpos : 0 < f)
    (hodd : n+1 = 2^k*(2*a+1))
    (hfirst : 2^(k+e)*n₁+2^k = 3^k*(n+1))
    (hsecond : 2^(h+f)*n₂+2^h = 3^h*(n₁+1))
    (hn₁ : 2^100 ≤ n₁) (hn₂ : 2^130 ≤ n₂)
    (hprefixLo : logDefect-(tailBudget:ℝ) ≤ Real.log (1+prefixRatio n k e h))
    (hprefixHi : Real.log (1+prefixRatio n k e h) ≤ logDefect) : False := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num [rootLo]) hnlo
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n:ℝ)*3^k*3^h := by positivity
  have harg : 0 < 1+prefixRatio n k e h := by unfold prefixRatio; positivity
  obtain ⟨hq,hd⟩ := logarithmic_parameter_bounds
  have hu := Real.exp_le_exp.mpr (hprefixHi.trans hq)
  have hl := Real.exp_le_exp.mpr (hd.trans hprefixLo)
  have hqarg : (0:ℝ) < 1+(qRat:ℝ) := by norm_num [qRat,qNumerator]
  have hdarg : (0:ℝ) < 1+(dRat:ℝ) := by norm_num [dRat,dNumerator]
  rw [Real.exp_log harg,Real.exp_log hqarg] at hu
  rw [Real.exp_log hdarg,Real.exp_log harg] at hl
  have hup : prefixRatio n k e h ≤ (qRat:ℝ) := by linarith
  have hlow : (dRat:ℝ) ≤ prefixRatio n k e h := by linarith
  unfold prefixRatio qRat at hup
  unfold prefixRatio dRat at hlow
  push_cast at hup hlow
  have hup' := (div_le_div_iff₀ hden (by positivity : (0:ℝ)<2^256)).1 hup
  have hlo' := (div_le_div_iff₀ (by positivity : (0:ℝ)<2^256) hden).1 hlow
  have hbudgetLo : n*3^k*3^h*dNumerator ≤ clearedBeta k e h*2^256 := by
    have hr : (n:ℝ)*3^k*3^h*dNumerator ≤ (clearedBeta k e h:ℝ)*2^256 := by nlinarith [hlo']
    exact_mod_cast hr
  have hbudgetHi : clearedBeta k e h*2^256 ≤ n*3^k*3^h*qNumerator := by
    have hr : (clearedBeta k e h:ℝ)*2^256 ≤ (n:ℝ)*3^k*3^h*qNumerator := by nlinarith [hup']
    exact_mod_cast hr
  exact no_two_block_prefix n n₁ n₂ k e h f a hnlo hnhi hkpos hepos hfpos hodd hfirst hsecond
    hn₁ hn₂ hbudgetLo hbudgetHi

#print axioms finite_certificate
#print axioms no_two_block_prefix
#print axioms logarithmic_parameter_bounds
#print axioms no_two_block_prefix_of_log_bounds

end CollatzConjecture.Q45TwoBlockExclusion
