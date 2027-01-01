import Collatz.Community.Ledger.WeightedCentreRayEligibilityNow

namespace CollatzConjecture.WeightedCentreRayBoundNow
open WeightedCentreRayEligibilityNow
open WeightedCentreParetoMenuNow
open WeightedCentreParetoSourceNow (arm)
open WeightedCentreParetoTransportNow (source_bounds)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-- Frozen nine seed clock/odd-count metadata only, from v207.
These are not grade values, roots or computed repeat schedules. -/
def seedParams : List (ℕ×ℕ) :=
  [(22,8),(25,11),(22,8),(20,8),(21,8),(22,10),(30,12),(23,9),(27,11)]

/-- Exact read-only fixed coefficient bounds. Only frozen metadata
is used, never a grade or a new minimum-repeat computation. -/
theorem base_metadata (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (J P : ℕ) (hs : (J,P)∈seedParams) :
    lam c upper 2<(2:ℚ)^49*beta P J ∧
    (1/1024:ℚ)<lam c upper 2 ∧
    offset (routeAt c) (arm c upper) upper≤42 := by
  have e : allChoices.all (fun c=>seedParams.all (fun jp=>decide
      (lam c false 2<(2:ℚ)^49*beta jp.2 jp.1 ∧
       lam c true 2<(2:ℚ)^49*beta jp.2 jp.1 ∧
       (1/1024:ℚ)<lam c false 2 ∧ (1/1024:ℚ)<lam c true 2 ∧
       offset (routeAt c) (lowerAt c) false≤42 ∧
       offset (routeAt c) (upperAt c) true≤42)))=true := by
    decide +kernel
  have e' := (List.all_eq_true.mp e) c hc
  obtain ⟨bL,bU,lL,lU,aL,aU⟩ := of_decide_eq_true ((List.all_eq_true.mp e') (J,P) hs)
  cases upper
  · exact ⟨bL,lL,aL⟩
  · exact ⟨bU,lU,aU⟩

theorem seed_bounds (J P : ℕ) (hs : (J,P)∈seedParams) :
    20≤J ∧ J≤30 ∧ P≤12 ∧ (3:ℕ)^P≤2^J := by
  have h : seedParams.all (fun jp=>decide
      (20≤jp.1 ∧ jp.1≤30 ∧ jp.2≤12 ∧ (3:ℕ)^jp.2≤2^jp.1))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) (J,P) hs)

theorem steps (c : Choice) (upper : Bool) (n k : ℕ) (hn : 2≤n) :
    lam c upper (n+k)≤(8/9:ℚ)^k*lam c upper n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,pow_succ]
    calc
      _ ≤ (8/9:ℚ)*lam c upper (n+k) := lam_contract c upper (n+k) (by omega)
      _ ≤ (8/9:ℚ)*((8/9:ℚ)^k*lam c upper n) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

theorem block (c : Choice) (upper : Bool) (n : ℕ) (hn : 2≤n) :
    lam c upper (n+6)≤(1/2:ℚ)*lam c upper n :=
  (steps c upper n 6 hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (lam_pos c upper n).le)

theorem blocks (c : Choice) (upper : Bool) (k : ℕ) :
    lam c upper (2+6*k)≤lam c upper 2/(2:ℚ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2+6*(k+1)=2+6*k+6 := by omega
    rw [e,pow_succ]
    calc
      _ ≤ (1/2:ℚ)*lam c upper (2+6*k) := block c upper (2+6*k) (by omega)
      _ ≤ (1/2:ℚ)*(lam c upper 2/2^k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by field_simp <;> ring

theorem at_universal_index (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (J P D0 : ℕ) (hs : (J,P)∈seedParams) :
    lam c upper (2+6*(D0+50))<beta P J/(2:ℚ)^(D0+1) := by
  have h := (base_metadata c hc upper J P hs).1
  apply (blocks c upper (D0+50)).trans_lt
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have e : (2:ℚ)^(D0+50)=2^49*2^(D0+1) := by
    rw [show D0+50=49+(D0+1) by omega,pow_add]
  rw [e]
  nlinarith only [mul_lt_mul_of_pos_right h (by positivity : (0:ℚ)<2^(D0+1))]

theorem least_gt_two (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (J P d : ℕ) (hs : (J,P)∈seedParams) (hd : 101≤d) :
    2<leastLead c upper P J d := by
  obtain ⟨hm,hpay,_⟩ := least_lead_spec c upper P J d
  by_contra! h
  have eq : leastLead c upper P J d=2 := by omega
  rw [eq] at hpay
  unfold Lead at hpay
  have h1 := (base_metadata c hc upper J P hs).2.1
  have p : (1024:ℕ)≤2^d := (by decide : (1024:ℕ)≤2^10).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have p' : (1024:ℚ)≤2^d := by exact_mod_cast p
  have mul1 := mul_lt_mul_of_pos_left h1 (by positivity : (0:ℚ)<2^d)
  have mul2 := mul_le_mul_of_nonneg_right p' (by norm_num : (0:ℚ)≤1/1024)
  have hb : beta P J≤1 := by
    unfold beta
    rw [div_le_iff₀ (by positivity : (0:ℚ)<2^J),one_mul]
    exact_mod_cast (seed_bounds J P hs).2.2.2
  linarith only [mul1,mul2,hpay,hb]

/-- Uniform strict lower bound on the price at the first leading
index. The immediately preceding repeat fails, and either next
factor is at least 2/3. -/
theorem least_lower (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (J P d D0 : ℕ) (hs : (J,P)∈seedParams) (hd : 101≤d) (hD : d≤D0) :
    beta P J/(2:ℚ)^(D0+1)<lam c upper (leastLead c upper P J d) := by
  let m := leastLead c upper P J d
  have hm := least_gt_two c hc upper J P d hs hd
  change 2 < m at hm
  have fail : ¬Lead c upper P J d (m-1) := by
    intro pa
    have h := (least_lead_spec c upper P J d).2.2 _ (by omega) pa
    change m ≤ m-1 at h
    omega
  have pre : beta P J≤(2:ℚ)^d*lam c upper (m-1) := by
    unfold Lead at fail
    exact le_of_not_gt fail
  have h := lam_next c upper (m-1) (by omega)
  rw [show m-1+1=m by omega] at h
  have e : (2/3:ℚ)*lam c upper (m-1)≤lam c upper m := by
    rw [h]
    by_cases b : (arm c upper).b=1
    · simp [b]
    · simp only [b,if_false]
      exact mul_le_mul_of_nonneg_right (by norm_num) (lam_pos c upper (m-1)).le
  have e' := mul_le_mul_of_nonneg_left e (by positivity : (0:ℚ)≤2^d)
  have bp : 0<beta P J := by unfold beta; positivity
  have ht : beta P J<2*((2:ℚ)^d*lam c upper m) := by
    nlinarith only [pre,e',bp]
  have dh : (2:ℕ)^d≤2^D0 := Nat.pow_le_pow_right (by decide) hD
  have dh' : (2:ℚ)^d≤2^D0 := by exact_mod_cast dh
  have q := mul_le_mul_of_nonneg_right dh' (lam_pos c upper m).le
  apply (div_lt_iff₀ (by positivity)).2
  rw [pow_succ]
  nlinarith only [ht,q]

theorem least_le_universal (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (J P d D0 : ℕ) (hs : (J,P)∈seedParams) (hd : d≤D0) :
    leastLead c upper P J d≤2+6*(D0+50) := by
  let N := 2+6*(D0+50)
  have small := (lt_div_iff₀ (by positivity : (0:ℚ)<2^(D0+1))).1
    (at_universal_index c hc upper J P D0 hs)
  change lam c upper N*2^(D0+1)<beta P J at small
  have hnat : (2:ℕ)^d≤2^(D0+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcast : (2:ℚ)^d≤2^(D0+1) := by exact_mod_cast hnat
  have e := mul_le_mul_of_nonneg_left hcast (lam_pos c upper N).le
  have l : Lead c upper P J d N := by
    unfold Lead
    nlinarith only [e,small]
  exact (least_lead_spec c upper P J d).2.2 N (by omega) l

theorem least_order_le_universal (c : Choice) (hc : c∈allChoices)
    (J P dL D0 : ℕ) (hs : (J,P)∈seedParams) (hd : 101≤dL) (hD : dL≤D0) :
    leastOrder c (leastLead c false P J dL)≤2+6*(D0+50) := by
  let N := 2+6*(D0+50)
  have small := at_universal_index c hc true J P D0 hs
  have lower := least_lower c hc false J P dL D0 hs hd hD
  exact (least_order_spec c (leastLead c false P J dL)).2.2 N (by omega) (small.trans lower)

/-- This checks the uniform v207 depth/clock ceiling for ALL four
actual cash candidates, including a one-repeat predecessor in either
arm. The comparison uses neither a real logarithm nor a grade. -/
theorem candidate_bounds (c : Choice) (hc : c∈allChoices)
    (J P dL dU n p : ℕ) (hs : (J,P)∈seedParams)
    (hdL : 101≤dL) (hn : 2≤n) (hp : 2≤p)
    (h1 : n=leastLead c false P J dL-1 ∨ n=leastLead c false P J dL)
    (h2 : p=leastLead c true P J dU-1 ∨ p=leastLead c true P J dU) :
    let D0 := max dL dU
    let u := max p (leastOrder c n)
    max (rRay c false n) (rRay c true u)<12*D0+620 ∧
      max (J+aRay c false n) (J+aRay c true u)<18*D0+990 := by
  dsimp only
  let D0 := max dL dU
  let N := 2+6*(D0+50)
  let u := max p (leastOrder c n)
  have hL : n≤leastLead c false P J dL := by rcases h1 with h|h <;> omega
  have hU : p≤leastLead c true P J dU := by rcases h2 with h|h <;> omega
  have nN := hL.trans (least_le_universal c hc false J P dL D0 hs (le_max_left _ _))
  have pN := hU.trans (least_le_universal c hc true J P dU D0 hs (le_max_right _ _))
  have oN := (least_order_mono c hL).trans
    (least_order_le_universal c hc J P dL D0 hs hdL (le_max_left _ _))
  have uN : u≤N := max_le pN oN
  have u2 : 2≤u := hp.trans (le_max_left _ _)
  have hlim (upper : Bool) (i : ℕ) (hi : 2 ≤ i) (hN : i≤N) :
      rRay c upper i<12*D0+620 ∧ J+aRay c upper i<18*D0+990 := by
    have amax := (base_metadata c hc upper J P hs).2.2
    obtain ⟨_,_,rL,rU⟩ := source_bounds c hc
    have rmax : trits (routeAt c) (arm c upper) upper≤8 := by
      cases upper
      · exact rL
      · exact rU
    obtain ⟨a,r⟩ := ray_coordinates c hc upper i hi
    have jmax := (seed_bounds J P hs).2.1
    dsimp only [N] at hN
    by_cases b : (arm c upper).b=1 <;>
      simp only [H,K,b,if_true,if_false] at a r <;> omega
  obtain ⟨rL,aL⟩ := hlim false n hn nN
  obtain ⟨rU,aU⟩ := hlim true u u2 uN
  exact ⟨max_lt_iff.mpr ⟨rL,rU⟩,max_lt_iff.mpr ⟨aL,aU⟩⟩

#print axioms base_metadata
#print axioms at_universal_index
#print axioms least_lower
#print axioms candidate_bounds
end CollatzConjecture.WeightedCentreRayBoundNow
