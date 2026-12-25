import Collatz.Community.Ledger.OddRunPriceExtension

/-!
Use the terminal reciprocal in the comparison rather than spending
a full unit for the last departure. Each bound is a scalar geometric
sum depending only on two lengths.
-/
namespace CollatzConjecture.TerminalOddPricing
open Function CommonContinuation ExactArrival OptimalEndpoint ShiftedGapPower
open ReciprocalGainTransfer ShiftedSourceWindow EightStepReplacement ParityGainSum
open OddRunPriceExtension EndpointNeighbor
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
noncomputable section

theorem separation (n h : ℕ) (hu : h ≤ 484) : Separated n h 1053 (1/950) := by
  intro i hi m j hj hg
  apply AsymmetricRivalGap.margin (A:=485) (B:=306) (C:=569) (D:=359)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    _ (by norm_num) _ hg
  · push_cast
    linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]
  · push_cast
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]

theorem replacement {n m h j B : ℕ} (hn : 2^16 ≤ n) (hc : Gap n B) (hh : h ≤ 376)
    (hp : price h n ≤ (n:ℝ)+B+1) (hl : n ≤ m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    Replace n m j 8 := by
  have hb : B ≤ 48 := by unfold Gap at hc; omega
  have hp' : price h n < n*(1+1/950:ℝ) := by
    linarith only [hp,show (B:ℝ) ≤ 48 by exact_mod_cast hb,
      show (2:ℝ)^16 ≤ n by exact_mod_cast hn]
  have hj := delay hl (separation n h (by omega)) (by norm_num) hp' he hg
  have hne := LongVisitorDetour.different (by omega) he hg
  have hu : shifted 0 m < price h n :=
    ArbitraryPriceCutoff.region (by omega) (by omega) (by omega) (by omega) (by omega) he hg
  have hlow : (m:ℝ)+1 < price h n := by simpa [shifted,price,gain,shortcutSlope] using hu
  have ht : m < n+B := by exact_mod_cast (show (m:ℝ) < n+B by linarith only [hp,hlow])
  exact adjust (by omega) hc (by omega) ht (by omega)

/-- An upper bound for the price evaluated just before the final
parity choice. -/
theorem last {n i : ℕ} :
    4*price (i+1) n ≤ 4*(n:ℝ)+1+weight i n+(1/gain i n)/3 := by
  have he : gain (i+1) n = gain i n * gain 1 (shortcutStep^[i] n) := by
    rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
  have hw : weight (i+1) n = weight i n+1/gain i n := Finset.sum_range_succ _ _
  have hu : gain (i+1) n ≤ gain i n * (3/2) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (gain_pos _ _).le
    simpa using clock_bound 1 (shortcutStep^[i] n)
  have hr : 2*(1/gain i n) ≤ 3*(1/gain (i+1) n) := by
    have h1 := gain_pos i n
    have h2 := gain_pos (i+1) n
    field_simp
    linarith only [hu]
  linarith only [hr,hw,price_sum (i+1) n]

def endTerm (r i : ℕ) := 2^i * 3^(256-max (ceilOdd i) (min r i))

theorem cap {n r h L B : ℕ} (hd : 2^r ∣ n+1) (hh : h ≤ L+1)
    (hu : 3*upper r 256 L + endTerm r L ≤ 3*(4*B+3)*3^256) :
    Bound n h B := by
  intro i hi hg
  have hs : 3*(upper r 256 L:ℝ) + (endTerm r L:ℝ) ≤ 3*(4*(B:ℝ)+3)*3^256 :=
    by exact_mod_cast hu
  have hv : 0 < (3:ℝ)^256 := by positivity
  have ha : (4*price i n - (4*(n:ℝ)+1))*3^256 ≤ (4*(B:ℝ)+3)*3^256 := by
    by_cases hle : i ≤ L
    · have hm : Monotone (upper r 256) := by
        apply monotone_nat_of_le_succ
        intro t
        rw [upper]
        exact Nat.le_add_right _ _
      have ht := (envelope 256 hd hg).trans (show (upper r 256 i:ℝ) ≤ upper r 256 L from
        by exact_mod_cast hm hle)
      have hp : 4*price i n - (4*(n:ℝ)+1) ≤ weight i n := by
        linarith only [price_sum i n,one_div_pos.mpr (gain_pos i n)]
      exact (mul_le_mul_of_nonneg_right hp hv.le).trans (ht.trans (by
        linarith only [hs,Nat.cast_nonneg (α:=ℝ) (endTerm r L)]))
    have hi' : i=L+1 := by omega
    subst i
    have hcost := envelope (h:=L) 256 hd (fun a ha => hg a (by omega))
    have hk := count_lb (hg L (by omega))
    have hr := odd_mono (min_le_right r L) n
    rw [OddRunWinner.count_run (dvd_trans (pow_dvd_pow 2 (min_le_left r L)) hd)] at hr
    have hf : (3:ℝ)^256 ≤ 3^(256-max (ceilOdd L) (min r L))*3^shortcutOddCount L n := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have ht : (1/gain L n)*3^256 ≤ (endTerm r L:ℝ) := by
      rw [gain_formula,one_div,inv_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),endTerm]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    linarith only [hs,hcost,ht,mul_le_mul_of_nonneg_right (last (n:=n) (i:=L)) hv.le]
  linarith only [le_of_mul_le_mul_right ha hv]

def Result (n h : ℕ) : Prop :=
  (Wins n h ↔ SmallerTest n h) ∧
  ∀ m j : ℕ, 0 < m → shortcutStep^[h] n = shortcutStep^[j] m →
    gain h n < gain j m → SmallerAt n h j

theorem apply_bound {n h B : ℕ} (hn : 2^16 ≤ n) (hc : Gap n B)
    (hh : h ≤ 376) (hd : h ≤ 330 ∨ 2^17 ≤ n) (hb : Bound n h B) : Result n h := by
  have hp : 0 < n := by omega
  constructor
  · apply OptimalEndpoint.reduce hp
    intro m j he hw
    rcases lt_or_ge m n with hl|hl
    · exact Or.inl hl
    rcases lt_or_eq_of_le (hw j le_rfl n h hp he.symm).1 with hg|heq
    · have hs : (5*(h:ℝ)+1)*(1+1/950) < 6*(4*n+1)*(1/950:ℝ) := by
        rcases hd with ha|ha
        · linarith only [show (2:ℝ)^16 ≤ n by exact_mod_cast hn,
            show (h:ℝ) ≤ 330 by exact_mod_cast ha]
        · linarith only [show (2:ℝ)^17 ≤ n by exact_mod_cast ha,
            show (h:ℝ) ≤ 376 by exact_mod_cast hh]
      have hv := (necessary hp hl he hw (by norm_num) hs (separation n h (by omega))).1
      obtain ⟨y,k,hy,_,_,_,he',hg'⟩ :=
        replacement hn hc hh (hb h le_rfl (fun a ha => hv _ ha.le)) hl he hg
      exact False.elim (not_lt_of_ge (hw j le_rfl y k hy he').1 hg')
    · have hmn := le_antisymm ((hw j le_rfl n h hp he.symm).2 heq.ge) hl
      subst m
      exact Or.inr ⟨rfl,(equal_date he heq).symm⟩
  · intro m j hm he hg
    by_cases hall : ∀ i < h, 1 ≤ gain i n
    · obtain ⟨y,k,hy,hl,hk,hj,hv,ht⟩ := project hm he hg
        (fun hl => replacement hn hc hh (hb h le_rfl hall) hl he hg)
      exact ⟨y,k,hy,hl,Or.inr ⟨hk,hj⟩,hv,ht⟩
    · push Not at hall
      classical
      let i := Nat.find hall
      have hi : i < h := (Nat.find_spec hall).1
      have hg' : gain i n < gain 0 (shortcutStep^[i] n) := by
        simpa [gain,shortcutSlope] using (show gain i n < 1 from (Nat.find_spec hall).2)
      have hc' : ∀ a < i, 1 ≤ gain a n := by
        intro a ha
        exact le_of_not_gt (fun hu => Nat.find_min hall ha ⟨by omega,hu⟩)
      have ht : shortcutStep^[i] n < n := by
        by_contra! hl
        have hb' := hb i hi.le hc'
        have hu : B ≤ 48 := by unfold Gap at hc; omega
        have hs : price i n < n*(1+1/950:ℝ) := by
          linarith only [hb',show (B:ℝ) ≤ 48 by exact_mod_cast hu,
            show (2:ℝ)^16 ≤ n by exact_mod_cast hn]
        have hx := delay hl (separation n i (by omega)) (by norm_num) hs rfl hg'
        omega
      have hz : 0 < i := by
        by_contra! h0
        rw [show i=0 by omega] at ht
        simp at ht
      obtain ⟨hy,hv,hg''⟩ := NearNeighborDescent.shorten hp hi.le ht le_rfl
      exact ⟨_,_,hy,ht,Or.inl (by omega),hv.symm,hg''⟩

theorem through193 {n h : ℕ} (hn : 2^16 ≤ n) (hr : n%128=127) (hh : h ≤ 193) :
    Result n h := by
  have hd : 2^7 ∣ n+1 := by norm_num; omega
  exact apply_bound hn (B:=28) ⟨hr,Or.inl rfl⟩ (by omega) (by omega)
    (cap (L:=192) hd (by omega) (by decide))

theorem through220 {n h : ℕ} (hn : 2^16 ≤ n) (hr : n%128=127)
    (hv : n%9=1 ∨ n%9=3 ∨ n%9=7) (hh : h ≤ 220) : Result n h := by
  have hd : 2^7 ∣ n+1 := by norm_num; omega
  exact apply_bound hn (B:=32) ⟨hr,Or.inr (Or.inl ⟨rfl,hv⟩)⟩ (by omega) (by omega)
    (cap (L:=219) hd (by omega) (by decide))

theorem through328 {n h : ℕ} (hn : 2^16 ≤ n) (hr : n%256=255)
    (hv : n%9=3) (hh : h ≤ 328) : Result n h := by
  have hd : 2^8 ∣ n+1 := by norm_num; omega
  exact apply_bound hn (B:=48) ⟨by omega,Or.inr (Or.inr ⟨rfl,hr,hv⟩)⟩ (by omega) (by omega)
    (cap (L:=327) hd (by omega) (by decide))

set_option maxHeartbeats 400000 in
theorem through368 {n h : ℕ} (hd : 2^34 ∣ n+1) (hv : n%9=3) (hh : h ≤ 368) : Result n h := by
  have hn := Nat.le_of_dvd (Nat.succ_pos n) hd
  have hx : 256 ∣ n+1 := dvd_trans (by decide : 256 ∣ 2^34) hd
  refine apply_bound (B:=48) ?_ ⟨?_,Or.inr (Or.inr ⟨rfl,?_,hv⟩)⟩ ?_ ?_
    (cap (L:=367) hd ?_ (by decide))
  all_goals clear hd; omega

#print axioms through193
#print axioms through220
#print axioms through328
#print axioms through368
#print axioms separation
#print axioms replacement
#print axioms last
#print axioms cap
#print axioms apply_bound
end
end CollatzConjecture.TerminalOddPricing
