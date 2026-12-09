import Collatz.Community.Ledger.ThreeHeavyMinima
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.CycleHeightGap
import Collatz.Community.Ledger.CycleFrontierMillion

/-! Hercher, *There are no Collatz m-cycles with m ≤ 91*, Journal of Integer
Sequences 26 (2023), Lemma 9. The coalescence is applied to an explicitly
verified starting range for the ordinary Collatz map. -/
namespace CollatzConjecture.HeavyEpisode

open Function

private theorem shortcut_odd_run (r q : ℕ) (hq : 0 < q) :
    shortcutStep^[r] (2^r*q-1) = 3^r*q-1 := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply]
    have hq' : 0 < 2^r*q := by positivity
    have he : ¬ Even (2^(r+1)*q-1) := by
      rw [Nat.even_iff,pow_succ']
      rw [Nat.mul_assoc]
      omega
    have hs : shortcutStep (2^(r+1)*q-1) = 2^r*(3*q)-1 := by
      rw [shortcutStep,ite_eq_right he,pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^r) 3]
      omega
    rw [hs,ih _ (by positivity),pow_succ]
    congr 1
    ring

/-- In the heavy episode convention the number of successive even shortcut
steps is a−1. If it is at least two, Hercher's smaller start arrives at the
same integer as the original source at the stated exact shortcut clocks. -/
theorem hercher_predecessor_merger {r a x y : ℕ} (hr : 1 ≤ r) (ha : 3 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    shortcutStep^[r+2] x = shortcutStep^[r+1] ((x-1)/2) := by
  obtain ⟨q,hq⟩ := start_dvd hr (by omega) p
  have hqpos : 0 < q := by
    by_contra! hn
    have hzero : q=0 := Nat.eq_zero_of_le_zero hn
    rw [hzero,mul_zero] at hq
    omega
  have h0 := shifted_identity hr (by omega) p
  rw [hq,mul_left_comm (3^r) (2^r)] at h0
  have hv : 2^(a-1)*y+1 = 3^r*q := Nat.eq_of_mul_eq_mul_left (by positivity) h0
  obtain ⟨t,rt⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  subst r
  let u := 3^t*q
  have hu : 0 < u := by dsimp [u]; positivity
  have hm : 3^t.succ*q=3*u := by dsimp [u]; ring
  have hm4 : 3*u % 4 = 1 := by
    have hd : 4 ∣ 2^(a-1)*y := dvd_mul_of_dvd_left
      (show 2^2 ∣ 2^(a-1) from pow_dvd_pow 2 (by omega)) y
    obtain ⟨v,hv'⟩ := hd
    rw [hm,hv'] at hv
    omega
  have hu4 : u % 4 = 3 := by omega
  have hx : x=2^(t+1)*q-1 := by omega
  have hxp : (x-1)/2 = 2^t*q-1 := by
    have ht : 0 < 2^t*q := by positivity
    rw [pow_succ',Nat.mul_assoc] at hq
    omega
  have p1 : shortcutStep^[t+1] x = 3*u-1 := by
    rw [hx,shortcut_odd_run _ _ hqpos,hm]
  have p2 : shortcutStep^[t] ((x-1)/2) = u-1 := by
    rw [hxp,shortcut_odd_run _ _ hqpos]
  rw [show t+1+2 = 2+(t+1) by omega, iterate_add_apply, p1,
    show t+1+1 = 2+t by omega, iterate_add_apply, p2]
  change shortcutStep (shortcutStep (3*u-1)) = shortcutStep (shortcutStep (u-1))
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

/-- A verified lower starting range supplies a factor two bound on the
*previous* minimum of a heavy episode with at least two even shortcut steps. -/
theorem verified_predecessor_floor {r a x y B : ℕ} (hr : 1 ≤ r) (ha : 3 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) (hx : 2 < x)
    (verified : ∀ n, 0 < n → n ≤ B → ∃ k, collatzStep^[k] n = 1)
    (hne : ¬ ∃ k, collatzStep^[k] x = 1) : 2*B < x := by
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (r+2) x
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (r+1) ((x-1)/2)
  have hm := hi.trans ((hercher_predecessor_merger hr ha p).trans hj.symm)
  by_contra! h
  exact hne (reaches_one_of_meeting hm (verified _ (by omega) (by omega)))

end CollatzConjecture.HeavyEpisode

namespace CollatzConjecture.HeavyCyclic

open BinaryAlphabet PrimitiveCycleReduction

/-- On a nontrivial integral cycle every heavy destination is outside the
basin of one. This uses the actual root of the rotate. -/
theorem endpoint_not_reachesOne (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w ≠ 1) (i : Fin (heavy w).card) :
    ¬ ReachesOne (endpoint w i) := by
  let j := finRotate w.length (edge w i)
  change ¬ ReachesOne (phaseHeight w j)
  rw [phaseHeight_eq_cycleValue_rotate w hd hi]
  exact not_reachesOne_rotate w j.val j.isLt ha hd hi hne

/-- Hercher's verified predecessor improves the floor at the initial valley
whenever its next heavy exponent is at least three. -/
theorem endpoint_double_floor_of_successor (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (verified : CycleHeightGap.LowConverges B)
    (i : Fin (heavy w).card) (ha' : 3 ≤ exponent w (finRotate _ i)) :
    2*B < endpoint w i := by
  have p := consecutive_episode w ha hd hi i
  have hr := episodeLength_pos w i
  have hn := endpoint_not_reachesOne w ha hd hi hne i
  have hxpos : 0 < endpoint w i := phaseHeight_pos w hd _
  have hx2 : 2 < endpoint w i := by
    by_contra! h
    have hh : endpoint w i = 1 ∨ endpoint w i = 2 := by omega
    apply hn
    rcases hh with hh|hh
    · exact ⟨0,by simpa using hh⟩
    · exact ⟨1,by rw [hh]; decide⟩
  exact HeavyEpisode.verified_predecessor_floor hr ha' p hx2 verified hn

end CollatzConjecture.HeavyCyclic

/-! Verified-floor version of the successive heavy-edge bound. A heavy
exponent at least three forces the preceding destination above twice the
convergence verification floor. This implication is provided separately by
the actual merger argument. -/
namespace CollatzConjecture.TripleCost

theorem cost_two_eq {y : ℝ} (hy : 0 < y) : cost 2 y = g (2*y+1) := by
  rw [g_eq_log (by positivity : 0 < 2*y+1)]
  unfold cost
  norm_num
  congr 1
  field_simp
  ring

/-- The upper envelope for the overlapping case also covers the two
different discounted positions, uniformly for every positive integer floor. -/
theorem two_discounts_le {B : ℝ} (hB : (1:ℝ)/2 ≤ B) :
    2*g (2*B) ≤ g B + g (4*B+1) := by
  have hBp : 0 < B := by linarith
  have hp : (1+1/(2*B))^2 ≤ (1+1/B)*(1+1/(4*B+1)) := by
    field_simp
    nlinarith [sq_nonneg B, mul_nonneg (show 0 ≤ 2*B-1 by linarith) (show 0 ≤ 2*B+1 by linarith)]
  have hl := Real.log_le_log (by positivity : 0 < (1+1/(2*B))^2) hp
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hl
  simpa only [g_eq_log (by positivity : 0<2*B), g_eq_log hBp,
    g_eq_log (by positivity : 0<4*B+1),Nat.cast_ofNat] using hl

/-- Three consecutive heavy-edge costs under a convergence-verification
floor. The preceding-height implications are used only at exponents ≥ 3. -/
theorem verified_triple_log {a b c : ℕ} {B x y z : ℝ} (hB : 1 ≤ B)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hx : B≤x) (hy : B≤y) (hz : B≤z)
    (hbx : 3 ≤ b → 2*B≤x) (hcy : 3 ≤ c → 2*B≤y) :
    cost a x + cost b y + cost c z ≤ 2*g B + g (4*B+1) := by
  have hBp : 0 < B := by linarith
  have h2Bp : 0 < 2*B := by positivity
  have hgen (e : ℕ) (t : ℝ) (ht : B ≤ t) : cost e t ≤ g B :=
    (cost_le_g e (hBp.trans_le ht)).trans (g_antitone hBp ht)
  have hhi (e : ℕ) (t : ℝ) (ht : 2*B ≤ t) : cost e t ≤ g (2*B) :=
    (cost_le_g e (h2Bp.trans_le ht)).trans (g_antitone h2Bp ht)
  have hlo (t : ℝ) (ht : B ≤ t) : cost 2 t ≤ g (2*B) := by
    rw [cost_two_eq (hBp.trans_le ht)]
    exact g_antitone h2Bp (by linarith)
  have hadd := two_discounts_le (by linarith : (1:ℝ)/2 ≤ B)
  rcases eq_or_lt_of_le hb with hbe | hbe
  · subst b
    rcases eq_or_lt_of_le hc with hce | hce
    · subst c
      linarith [hgen a x hx,hlo y hy,hlo z hz]
    · have hmid : cost 2 y ≤ g (4*B+1) := by
        rw [cost_two_eq (hBp.trans_le hy)]
        exact g_antitone (by positivity) (by linarith [hcy (by omega)])
      linarith [hgen a x hx,hgen c z hz]
  · have hax := hhi a x (hbx (by omega))
    rcases eq_or_lt_of_le hc with hce | hce
    · subst c
      linarith [hgen b y hy,hlo z hz]
    · linarith [hhi b y (hcy (by omega)),hgen c z hz]

end CollatzConjecture.TripleCost

namespace CollatzConjecture.TripleCost

private noncomputable def charge (B y : ℝ) : ℝ :=
  if 2*B ≤ y then (g B - g (4*B+1))/2 else 0

/-- The exact two-height mean with a correction that telescopes around a
closed cycle. The heavy exponent is the exponent leading into y. -/
private theorem verified_edge_charge {a : ℕ} {B x y : ℝ} (hB : 1 ≤ B)
    (hy : B ≤ y) (ha : 2 ≤ a) (hh : 3 ≤ a → 2*B ≤ x) :
    cost a y ≤ (g B + g (4*B+1))/2 + charge B x - charge B y := by
  have hBp : 0<B := by linarith
  have h₂ : 0<2*B := by positivity
  have hbase := (cost_le_g a (hBp.trans_le hy)).trans (g_antitone hBp hy)
  have hav := two_discounts_le (by linarith : (1:ℝ)/2 ≤ B)
  by_cases highX : 2*B ≤ x
  · by_cases highY : 2*B ≤ y
    · rw [charge, ite_eq_left highX,charge, ite_eq_left highY]
      linarith [(cost_le_g a (hBp.trans_le hy)).trans (g_antitone h₂ highY)]
    · rw [charge,ite_eq_left highX,charge,ite_eq_right highY]
      linarith
  · have ha2 : a=2 := by
      by_contra h
      exact highX (hh (by omega))
    subst a
    rw [cost_two_eq (hBp.trans_le hy)]
    by_cases highY : 2*B ≤ y
    · rw [charge,ite_eq_right highX,charge,ite_eq_left highY]
      linarith [g_antitone (by positivity : 0<4*B+1) (show 4*B+1 ≤ 2*y+1 by linarith)]
    · rw [charge,ite_eq_right highX,charge,ite_eq_right highY]
      linarith [g_antitone h₂ (show 2*B ≤ 2*y+1 by linarith)]

/-- Every verified-convergence floor supports the exact cyclic logarithmic
mean. The permutation sends each destination to its preceding destination. -/
theorem verified_cyclic_log {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a : ι → ℕ) (y : ι → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i, B ≤ y i) (ha : ∀ i, 2 ≤ a i)
    (hh : ∀ i, 3 ≤ a i → 2*B ≤ y (σ i)) :
    ∑ i, cost (a i) (y i) ≤ (Fintype.card ι : ℝ) * ((g B+g (4*B+1))/2) := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => verified_edge_charge (x:=y (σ i)) hB (hy i) (ha i) (hh i))
  have hp : (∑ i, charge B (y (σ i))) = ∑ i, charge B (y i) :=
    Equiv.sum_comp σ (fun i => charge B (y i))
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hp,add_sub_cancel_right] using hsum

private theorem g_lt_inv {x : ℝ} (hx : 0 < x) : g x < 1/x := by
  rw [g_eq_log hx]
  have hp : 0 < 1/x := by positivity
  have hl := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1+1/x) (by linarith : 1+1/x≠1)
  linarith

theorem verified_mean_lt_five_eighths {B : ℝ} (hB : 0 < B) :
    (g B+g (4*B+1))/2 < 5/(8*B) := by
  have h₀ := g_lt_inv hB
  have h₁ := g_lt_inv (by positivity : 0<4*B+1)
  have h₂ := one_div_le_one_div_of_le (by positivity : 0<4*B) (by linarith : 4*B ≤ 4*B+1)
  have h₃ : (1/B + 1/(4*B))/2 = 5/(8*B) := by field_simp; ring
  linarith

theorem verified_cyclic_five_eighths {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a : ι → ℕ) (y : ι → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i, B ≤ y i) (ha : ∀ i, 2 ≤ a i)
    (hh : ∀ i, 3 ≤ a i → 2*B ≤ y (σ i)) :
    ∑ i, cost (a i) (y i) ≤ (Fintype.card ι : ℝ) * (5/(8*B)) :=
  (verified_cyclic_log σ a y hB hy ha hh).trans <|
    mul_le_mul_of_nonneg_left (verified_mean_lt_five_eighths (by linarith : 0<B)).le (by positivity)

theorem verified_cyclic_five_eighths_strict {ι : Type*} [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι)
    (a : ι → ℕ) (y : ι → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i, B ≤ y i) (ha : ∀ i, 2 ≤ a i)
    (hh : ∀ i, 3 ≤ a i → 2*B ≤ y (σ i)) :
    ∑ i, cost (a i) (y i) < (Fintype.card ι : ℝ) * (5/(8*B)) :=
  (verified_cyclic_log σ a y hB hy ha hh).trans_lt <|
    mul_lt_mul_of_pos_left (verified_mean_lt_five_eighths (by linarith : 0<B))
      (by exact_mod_cast Fintype.card_pos)

end CollatzConjecture.TripleCost

namespace CollatzConjecture.HeavyVerifiedActual

open BinaryAlphabet HeavyCyclic TripleCost

/-- A finite verification below B gives a common floor at all actual
heavy destinations of a nontrivial integral cycle. -/
theorem verified_heavy_floor (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (verified : CycleHeightGap.LowConverges B) (i : Fin (heavy w).card) :
    (B:ℝ) ≤ endpoint w i := by
  have hp : 0 < endpoint w i := phaseHeight_pos w hd _
  exact_mod_cast (CycleHeightGap.bad_start_gt verified hp
    (endpoint_not_reachesOne w ha hd hi hne i)).le

theorem verified_preceding_floor (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (verified : CycleHeightGap.LowConverges B) (i : Fin (heavy w).card)
    (he : 3 ≤ exponent w i) :
    (2:ℝ)*B ≤ endpoint w ((finRotate _).symm i) := by
  have hh := endpoint_double_floor_of_successor w ha hd hi hne verified ((finRotate _).symm i)
    (by simpa only [Equiv.apply_symm_apply] using he)
  exact_mod_cast hh.le

/-- Verified bound for each ordered triple of successive heavy destinations. -/
theorem actual_triple_log (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (hB : 0 < B) (verified : CycleHeightGap.LowConverges B) (i : Fin (heavy w).card) :
    let j := finRotate _ i
    let k := finRotate _ j
    cost (exponent w i) (endpoint w i) + cost (exponent w j) (endpoint w j) +
      cost (exponent w k) (endpoint w k) ≤ 2*g B + g (4*(B:ℝ)+1) := by
  dsimp only
  apply verified_triple_log (by exact_mod_cast hB)
    (exponent_heavy w _) (exponent_heavy w _)
    (verified_heavy_floor w ha hd hi hne verified _)
    (verified_heavy_floor w ha hd hi hne verified _)
    (verified_heavy_floor w ha hd hi hne verified _)
  · intro he
    exact_mod_cast (endpoint_double_floor_of_successor w ha hd hi hne verified i he).le
  · intro he
    exact_mod_cast (endpoint_double_floor_of_successor w ha hd hi hne verified (finRotate _ i) he).le

/-- Exact log-mean bound for the defect of a positive integral cycle. -/
theorem defect_le_verified_log (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (hB : 0 < B) (verified : CycleHeightGap.LowConverges B) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) * ((g B + g (4*(B:ℝ)+1))/2) := by
  have h := verified_cyclic_log (finRotate (heavy w).card).symm (exponent w)
    (fun i => (endpoint w i:ℝ)) (B:=(B:ℝ)) (by exact_mod_cast hB)
    (verified_heavy_floor w ha hd hi hne verified) (exponent_heavy w)
    (verified_preceding_floor w ha hd hi hne verified)
  simpa only [←defect_eq_sum_cost w ha hd hi,Fintype.card_fin,card_heavy] using h

/-- A verified floor B costs at most 5/(8B) per heavy exponent. -/
theorem defect_le_five_eighths (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (hB : 0 < B) (verified : CycleHeightGap.LowConverges B) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) * (5/(8*(B:ℝ))) := by
  have h := verified_cyclic_five_eighths (finRotate (heavy w).card).symm (exponent w)
    (fun i => (endpoint w i:ℝ)) (B:=(B:ℝ)) (by exact_mod_cast hB)
    (verified_heavy_floor w ha hd hi hne verified) (exponent_heavy w)
    (verified_preceding_floor w ha hd hi hne verified)
  simpa only [←defect_eq_sum_cost w ha hd hi,Fintype.card_fin,card_heavy] using h

/-- The unconditional one-million kernel certificate supplies the floor. -/
theorem defect_le_five_eighths_million (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (5:ℝ) * w.countP (fun a => decide (2 ≤ a)) / 8000000 := by
  have h := defect_le_five_eighths w ha hd hi hne (B:=1000000) (by decide)
    CycleFrontierMillion.lowConverges
  convert h using 1
  norm_num
  ring

end CollatzConjecture.HeavyVerifiedActual
