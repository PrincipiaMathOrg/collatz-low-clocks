import Collatz.Community.Ledger.VerifiedHeavyMinima
import Collatz.Community.Ledger.HeavyExponentDefect

namespace CollatzConjecture.HeavyCyclic

/-- A coinciding pair of episode endpoints would itself be a cycle word
with exactly one heavy edge, even when the surrounding word is a power. -/
theorem run_endpoints_ne_of_heavy_bound
    (exclude : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den=1 → cycleRoot w ≠ 1 → 2 ≤ w.countP (fun a => decide (2 ≤ a)))
    {r b x y : ℕ} (hx : 1 < x) (hb : 2 ≤ b)
    (e : AffineWord (List.replicate (r-1) 1 ++ [b]) x y) : x ≠ y := by
  rintro rfl
  let v := List.replicate (r-1) 1 ++ [b]
  have hne : v ≠ [] := by simp [v]
  have hv : ∀ a ∈ v, 0 < a := by
    intro a hm
    simp only [v, List.mem_append, List.mem_replicate, List.mem_singleton] at hm
    rcases hm with ⟨_,rfl⟩|rfl <;> omega
  have hclosed : AffineWord v x x := e
  have hh := cycleRoot_of_affineWord hne hclosed
  have hi : (cycleRoot v).den=1 := by simp [hh]
  have hn : cycleRoot v ≠ 1 := by
    rw [hh]
    exact_mod_cast (show x ≠ 1 by omega)
  have h := exclude v hv (cycleDenominator_pos_of_affineWord hne hclosed) hi hn
  simp [v,List.countP_replicate,hb] at h

end CollatzConjecture.HeavyCyclic

namespace CollatzConjecture.HeavyCyclic

theorem run_endpoints_ne {r b x y : ℕ} (hx : 1 < x) (hb : 2 ≤ b)
    (e : AffineWord (List.replicate (r-1) 1 ++ [b]) x y) : x ≠ y :=
  run_endpoints_ne_of_heavy_bound (fun w ha hd hi hn =>
    (by decide : 2 ≤ 13).trans (HeavyExponentDefect.thirteen_le_heavy w ha hd hi hn)) hx hb e

/-- No adjacent heavy destinations coincide, even if different phases of the
given presentation repeat the underlying primitive word. -/
theorem endpoint_ne_successor (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (i : Fin (heavy w).card) : endpoint w i ≠ endpoint w (finRotate _ i) := by
  have hp : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
  have hx : 1 < endpoint w i := by
    by_contra! hh
    have he : endpoint w i = 1 := by omega
    exact endpoint_not_reachesOne w ha hd hi hne i ⟨0, by simpa using he⟩
  exact run_endpoints_ne hx (exponent_heavy w _) (consecutive_episode w ha hd hi i)

end CollatzConjecture.HeavyCyclic

namespace CollatzConjecture.HeavySharp

open TripleCost

noncomputable def heavy_spacing (M : ℝ) : ℝ :=
  let U := (M+1)^(1/p)
  U/((M+1)*(M+U+1))

private theorem rise_rpow (r : ℕ) :
    (3/2:ℝ)^r = ((2:ℝ)^r)^(p-1) := by
  have h : (2:ℝ)^p = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2*p = Real.log 3 := by
      dsimp [p];field_simp
    rw [he,Real.exp_log (by norm_num)]
  rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_sub (by norm_num),Real.rpow_one,h]

private theorem height_gap {d x y : ℕ} (hn : x< y)
    (hx : d ∣ x+1) (hy : d ∣ y+1) : x+d≤ y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have he : d*u < d*v := by omega
  have hst : u< v := Nat.lt_of_mul_lt_mul_left he
  have hi := Nat.mul_le_mul_left d (show u+1≤ v by omega)
  rw [Nat.mul_add,Nat.mul_one] at hi
  omega

theorem far_saving {M U x : ℝ} (hM : 0< M) (hU : 0< U) (hx : M+U≤ x) :
    g x ≤ g M - U/((M+1)*(M+U+1)) := by
  have hpos : 0< M+U := by positivity
  have hg := g_antitone hpos hx
  have hdiff : g M - g (M+U) = Real.log (((M+1)*(M+U))/(M*(M+U+1))) := by
    unfold g
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0< ((M+1)*(M+U))/(M*(M+U+1)) by positivity)
  rw [inv_div,←hdiff,show 1-M*(M+U+1)/((M+1)*(M+U)) = U/((M+1)*(M+U)) by field_simp;ring] at hlog
  have hu : U/((M+1)*(M+U+1)) ≤ U/((M+1)*(M+U)) := by
    apply div_le_div_of_nonneg_left hU.le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private theorem raw_saving {a : ℕ} {y : ℝ} (hy : 0< y) :
    1/((2:ℝ)^(a-1)*y+1) ≤ g y-cost a y := by
  let d := (2:ℝ)^(a-1)
  have hd : 0< d := by dsimp [d];positivity
  have hform : g y-cost a y = Real.log ((y+1/d)/y) := by
    unfold g cost
    change _-(Real.log ((y+1)/(y+1/d)))=_
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) hy.ne']
    ring
  rw [hform]
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0< (y+1/d)/y by positivity)
  apply le_trans (le_of_eq ?_) hlog
  rw [inv_div]
  change 1/(d*y+1) = _
  field_simp
  ring

private theorem short_saving {r a x y : ℕ} {M U : ℝ}
    (hM : 0< M) (hU : 0< U) (hpow : U^p=M+1)
    (hshort : (2:ℝ)^r≤ U) (hx : (x:ℝ)≤ M+U) (hy : M≤ (y:ℝ))
    (hr : 1≤ r) (ha : 2≤ a)
    (e : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    cost a y ≤ g M-U/((M+1)*(M+U+1)) := by
  have h := HeavyEpisode.shifted_identity hr ha e
  have he : (2:ℝ)^r*(2^(a-1)*y+1)=3^r*((x:ℝ)+1) := by exact_mod_cast h
  have he' : (2:ℝ)^(a-1)*y+1=(3/2:ℝ)^r*((x:ℝ)+1) := by rw [div_pow];field_simp; linarith
  have hlim : (3/2:ℝ)^r ≤ U^(p-1) := rise_rpow r ▸ Real.rpow_le_rpow
    (by positivity) hshort (sub_nonneg.mpr p_gt_one.le)
  have hprod := mul_le_mul hlim (show (x:ℝ)+1 ≤ M+U+1 by linarith) (by positivity) (Real.rpow_nonneg hU.le _)
  rw [←he',Real.rpow_sub hU,Real.rpow_one,hpow] at hprod
  have xV : 0 < (2:ℝ)^(a-1)*y+1 := by positivity
  have hf : U/((M+1)*(M+U+1)) ≤ 1/(2^(a-1)*(y:ℝ)+1) := by
    apply (div_le_div_iff₀ (by positivity) xV).mpr
    have mp := mul_le_mul_of_nonneg_right hprod hU.le
    field_simp at mp
    linarith
  have hl := raw_saving (a:=a) (hM.trans_le hy)
  have hg := g_antitone hM hy
  linarith

/-- The 2-adic spacing of two distinct successive episode starts forces a
larger saving than the individual continuous episode estimates. -/
theorem spacing_triple_cost {M : ℝ} {a b c r t x y z : ℕ}
    (hM : 0< M) (hx : M≤ (x:ℝ)) (hy : M≤ (y:ℝ)) (hz : M≤ (z:ℝ))
    (hne : x≠y) (hr : 1≤ r) (ht : 1≤ t) (hb : 2≤ b) (hc : 2≤ c)
    (e : AffineWord (List.replicate (r-1) 1 ++ [b]) x y)
    (f : AffineWord (List.replicate (t-1) 1 ++ [c]) y z) :
    cost a x + cost b y + cost c z ≤ 3*g M-heavy_spacing M := by
  let U := (M+1)^(1/p)
  have hU : 0< U := Real.rpow_pos_of_pos (by positivity) _
  have hpow : U^p=M+1 := by
    dsimp [U];rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (by linarith [p_gt_one] : p ≠ 0),Real.rpow_one]
  change _≤ 3*g M-U/((M+1)*(M+U+1))
  have hcx := (cost_le_g a (hM.trans_le hx)).trans (g_antitone hM hx)
  have hcy := (cost_le_g b (hM.trans_le hy)).trans (g_antitone hM hy)
  have hcz := (cost_le_g c (hM.trans_le hz)).trans (g_antitone hM hz)
  by_cases ex : M+U≤ (x:ℝ)
  · linarith [far_saving hM hU ex,cost_le_g a (hM.trans_le hx)]
  by_cases ey : M+U≤ (y:ℝ)
  · linarith [far_saving hM hU ey,cost_le_g b (hM.trans_le hy)]
  by_cases sr : (2:ℝ)^r ≤ U
  · linarith [short_saving hM hU hpow sr (le_of_not_ge ex) hy hr hb e]
  by_cases st : (2:ℝ)^t ≤ U
  · linarith [short_saving hM hU hpow st (le_of_not_ge ey) hz ht hc f]
  have dg : (2:ℕ)^(min r t) ∣ x+1 := (pow_dvd_pow 2 (min_le_left _ _)).trans (HeavyEpisode.start_dvd hr hb e)
  have dh : (2:ℕ)^(min r t) ∣ y+1 := (pow_dvd_pow 2 (min_le_right _ _)).trans (HeavyEpisode.start_dvd ht hc f)
  have hmin : U < (2:ℝ)^(min r t) := by
    rcases le_total r t with h|h
    · simpa only [min_eq_left h] using lt_of_not_ge sr
    · simpa only [min_eq_right h] using lt_of_not_ge st
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hg : (x:ℝ)+2^(min r t)≤ y := by exact_mod_cast height_gap hn dg dh
    linarith
  · have hg : (y:ℝ)+2^(min r t)≤ x := by exact_mod_cast height_gap hn dh dg
    linarith

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySharp

open TripleCost

def MultiplierGap (R : ℕ) (η : ℝ) : Prop :=
  ∀ r k : ℕ, 1≤ r → r≤ R → k≤ 2*R+2 → η ≤ |(3:ℝ)^r/2^k-1|

def LogGap (R : ℕ) (η : ℝ) : Prop :=
  ∀ r k : ℕ, 1≤ r → r≤ R → k≤ 2*R+2 →
    η ≤ |(r:ℝ)*Real.log 3-(k:ℝ)*Real.log 2|

/-- Certified nonzero log linear forms, with either sign, give an
explicit lower bound for the corresponding relative multiplier gaps. -/
theorem multiplierGap_of_logGap (R : ℕ) {θ : ℝ} (h : LogGap R θ) :
    MultiplierGap R (1-Real.exp (-θ)) := by
  intro r k hr hR hk
  let Λ := (r:ℝ)*Real.log 3-(k:ℝ)*Real.log 2
  have he : Real.exp Λ=(3:ℝ)^r/2^k := by
    dsimp [Λ]; rw [Real.exp_sub,←Real.log_pow,←Real.log_pow,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  have hg : θ≤|Λ| := h _ _ hr hR hk
  rw [←he]
  rcases le_total 0 Λ with hp|hn
  · rw [abs_of_nonneg hp] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hp))]
    have h₁ := Real.add_one_le_exp θ
    have h₂ := Real.add_one_le_exp (-θ)
    linarith [Real.exp_le_exp.mpr hg]
  · rw [abs_of_nonpos hn] at hg
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hn))]
    have hh := Real.exp_le_exp.mpr (show Λ≤-θ by linarith)
    linarith

/-- A direct power-ratio certificate on the finite range controlled by the
height gives a three-destination saving. No distinctness assumption is
needed beyond the nonzero gap certificate. -/
theorem finite_gap_triple_cost {M D η : ℝ} {R a b c r x y z : ℕ}
    (hM : 1≤ M) (hD : 0< D) (hDM : D≤ M) (hη : D+1 ≤ η*(M+1))
    (hR : 2*M+1 ≤ (2:ℝ)^R) (gap : MultiplierGap R η)
    (hx : M≤ (x:ℝ)) (hy : M≤ (y:ℝ)) (hz : M≤ (z:ℝ))
    (hr : 1≤ r) (hb : 2≤ b)
    (e : AffineWord (List.replicate (r-1) 1 ++ [b]) x y) :
    cost a x + cost b y + cost c z ≤ 3*g M-D/((M+1)*(M+D+1)) := by
  have hMp : 0< M := by linarith
  have hcx := (cost_le_g a (hMp.trans_le hx)).trans (g_antitone hMp hx)
  have hcy := (cost_le_g b (hMp.trans_le hy)).trans (g_antitone hMp hy)
  have hcz := (cost_le_g c (hMp.trans_le hz)).trans (g_antitone hMp hz)
  by_cases ex : M+D≤ (x:ℝ)
  · linarith [far_saving hMp hD ex,cost_le_g a (hMp.trans_le hx)]
  by_cases ey : M+D≤ (y:ℝ)
  · linarith [far_saving hMp hD ey,cost_le_g b (hMp.trans_le hy)]
  let k := r+(b-1)
  let E := (2:ℝ)^r
  let B := (2:ℝ)^(b-1)
  let Q := (3:ℝ)^r/2^k
  let d := 1/B
  have hB : 0< B := by dsimp [B];positivity
  have hd : 0< d := by dsimp [d];positivity
  have hd' : d≤ 1 := (div_le_one hB).mpr (one_le_pow₀ (by norm_num))
  have hpow := HeavyEpisode.shifted_identity hr hb e
  have he : E*(B*(y:ℝ)+1)=(3:ℝ)^r*((x:ℝ)+1) := by dsimp [E,B];exact_mod_cast hpow
  have hrpow : (2:ℝ)^r≤ (x:ℝ)+1 := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0< x+1) (HeavyEpisode.start_dvd hr hb e)
  have hrR : r≤ R := by
    by_contra! hn
    have hi : (2:ℝ)^R < 2^r := pow_lt_pow_right₀ (by norm_num) hn
    linarith
  have hκ : (2:ℝ)^k*(y:ℝ)≤ (3:ℝ)^r*((x:ℝ)+1) := by
    dsimp [k];rw [pow_add]
    dsimp [E,B] at he; nlinarith only [he,show (0:ℝ)≤ 2^r by positivity]
  have hk33 : (2:ℝ)^k ≤ 3^(r+1) := by
    have hMpos : 0< M := by linarith
    apply le_of_mul_le_mul_right (a:=M) _ hMpos
    calc
      (2:ℝ)^k*M ≤ 2^k*(y:ℝ) := by gcongr
      _ ≤ (3:ℝ)^r*((x:ℝ)+1) := hκ
      _ ≤ (3:ℝ)^r*(3*M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3:ℝ)^(r+1)*M := by ring
  have hkR : k≤ 2*R+2 := by
    by_contra! hn
    have h₁ : (3:ℝ)^(r+1) ≤ (2^2)^(r+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h₂ : (2:ℝ)^(2*(r+1)) < 2^k := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [←pow_mul] at h₁; linarith
  have hg : η≤|Q-1| := gap r k hr hrR hkR
  have hηp : 0≤ η := by by_contra! ht;have := mul_neg_of_neg_of_pos ht (show 0< M+1 by positivity); linarith
  have hxpos : 0< (x:ℝ)+1 := by positivity
  have hlarge := (mul_le_mul_of_nonneg_right hg hxpos.le)
  have hs : |Q-1| *((x:ℝ)+1) < D+1 := by
    have hed : (y:ℝ)=Q*((x:ℝ)+1)-d := by
      dsimp [Q,k,d,B];rw [pow_add];field_simp
      dsimp [E,B] at he
      linear_combination he
    have hi : (Q-1)*((x:ℝ)+1) = ((y:ℝ)-x) + (d-1) := by rw [hed];ring
    have hxy : |(y:ℝ)-x| < D := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hdAbs : |d-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ = |(Q-1)*((x:ℝ)+1)| := by rw [abs_mul,abs_of_pos hxpos]
      _ ≤ |(y:ℝ)-x|+|d-1| := hi ▸ abs_add_le _ _
      _ < _ := by linarith
  linarith [mul_le_mul_of_nonneg_left (show M+1 ≤ (x:ℝ)+1 by linarith) hηp]

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySharp

/-- For each 3^r it suffices to check the two adjacent powers of two.
The test uses exactly two integer comparisons per r and no logarithms. -/
def gapTable (R L : ℕ) : Bool :=
  (List.range R).all fun n =>
    let A := 3^(n+1)
    let j := Nat.log2 A
    decide ((L+1)*2^j ≤ L*A ∧ L*A+2^(j+1) ≤ L*2^(j+1))

theorem multiplierGap_of_table {R L : ℕ} (hL : 0< L) (table : gapTable R L=true) :
    MultiplierGap R (1/(L:ℝ)) := by
  intro r k hr hR _
  have h := List.all_eq_true.mp table (r-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hr,decide_eq_true_eq] at h
  let j := Nat.log2 (3^r)
  change (L+1)*2^j ≤ L*3^r ∧ L*3^r+2^(j+1) ≤ L*2^(j+1) at h
  have hLp : (0:ℝ)< L := by exact_mod_cast hL
  have hkp : (0:ℝ)< 2^k := by positivity
  rcases le_or_gt k j with hk|hk
  · have hn : (L+1)*2^k ≤ L*3^r :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)).trans h.1
    have hc : ((L:ℝ)+1)*2^k ≤ L*3^r := by exact_mod_cast hn
    apply le_abs.mpr (Or.inl ?_)
    field_simp
    linarith
  · have hj : L*3^r ≤ (L-1)*2^(j+1) := by
      have he : (L-1)*2^(j+1)+2^(j+1)=L*2^(j+1) := by
        rw [←Nat.succ_mul,show (L-1).succ=L by omega]
      omega
    have hn := hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show j+1≤ k by omega)))
    have hc : (L:ℝ)*3^r ≤ (L-1:ℝ)*2^k := by
      have hh : (L:ℝ)*3^r ≤ ((L-1:ℕ):ℝ)*2^k := by exact_mod_cast hn
      simpa only [Nat.cast_sub (show 1≤ L by omega),Nat.cast_one] using hh
    apply le_abs.mpr (Or.inr ?_)
    field_simp
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem gap64 : MultiplierGap 64 (1/500) := by
  have h : gapTable 64 500 = true := by decide +kernel
  simpa using multiplierGap_of_table (by decide : 0< 500) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem gap256 : MultiplierGap 256 (1/479) := by
  have h : gapTable 256 479 = true := by decide +kernel
  simpa using multiplierGap_of_table (by decide : 0< 479) h

/-- Throughout this certified floor range the exact triple saving is
approximately one part in 480 of 1/M. -/
theorem gap256_triple {M : ℝ} {a b c r x y z : ℕ} (hM : 478< M)
    (hR : 2*M+1 ≤ (2:ℝ)^256) (hx : M≤ (x:ℝ)) (hy : M≤ (y:ℝ)) (hz : M≤ (z:ℝ))
    (hr : 1≤ r) (hb : 2≤ b) (e : AffineWord (List.replicate (r-1) 1 ++ [b]) x y) :
    TripleCost.cost a x + TripleCost.cost b y + TripleCost.cost c z ≤
      3*TripleCost.g M-(M-478)/((M+1)*(480*M+1)) := by
  have h := finite_gap_triple_cost (a:=a) (c:=c) (D:=(M-478)/479)
    (by linarith : 1≤ M) (by linarith) (by linarith) (by linarith)
    hR gap256 hx hy hz hr hb e
  have hm : 0< M := by linarith
  have he : 0< M+(M-478)/479+1 := by linarith
  convert h using 2
  field_simp; ring

end CollatzConjecture.HeavySharp

namespace CollatzConjecture.HeavySpacingActual

open HeavyCyclic TripleCost HeavySharp

/-- Actual three consecutive heavy destinations force the 2-adic spacing gain. -/
theorem actual_triple_spacing (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hn : cycleRoot w ≠ 1)
    {M : ℝ} (hM : 0 < M) (hf : ∀ i, M ≤ (endpoint w i:ℝ)) (i : Fin (heavy w).card) :
    let j := finRotate _ i
    let k := finRotate _ j
    cost (exponent w i) (endpoint w i) + cost (exponent w j) (endpoint w j) +
      cost (exponent w k) (endpoint w k) ≤ 3*g M-heavy_spacing M :=
  spacing_triple_cost hM (hf _) (hf _) (hf _)
    (endpoint_ne_successor w ha hd hi hn i) (episodeLength_pos w _) (episodeLength_pos w _)
    (exponent_heavy w _) (exponent_heavy w _) (consecutive_episode w ha hd hi i)
    (consecutive_episode w ha hd hi (finRotate _ i))

/-- Averaged dyadic spacing improves the cycle defect uniformly without
requiring that the supplied real height floor be a verified convergence cutoff. -/
theorem defect_le_spacing_mean (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hn : cycleRoot w ≠ 1)
    {M : ℝ} (hM : 0< M) (hf : ∀ i, M ≤ (endpoint w i:ℝ)) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)):ℝ) * (g M-heavy_spacing M/3) := by
  let σ := finRotate (heavy w).card
  let d (i : Fin (heavy w).card) := cost (exponent w i) (endpoint w i)
  have h (i) : d i + d (σ i) + d (σ (σ i)) ≤ 3*g M-heavy_spacing M :=
    actual_triple_spacing w ha hd hi hn hM hf i
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i => d (σ i)),Equiv.sum_comp σ d] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,card_heavy] at hs
  dsimp only [d] at hs
  rw [←defect_eq_sum_cost w ha hd hi] at hs
  linarith only [hs]

end CollatzConjecture.HeavySpacingActual
