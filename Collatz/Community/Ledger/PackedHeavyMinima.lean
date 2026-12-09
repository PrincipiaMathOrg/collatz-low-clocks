import Collatz.Community.Ledger.HeavyMinimaSpacing
import Mathlib

namespace CollatzConjecture.HeavyPrimitiveSpacing
open TripleCost HeavyCyclic HeavySharp BinaryAlphabet

private theorem rise_rpow (r : ℕ) :
    (3/2:ℝ)^r = ((2:ℝ)^r)^(p-1) := by
  have h : (2:ℝ)^p = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2*p = Real.log 3 := by
      dsimp [p];field_simp
    rw [he,Real.exp_log (by norm_num)]
  rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_sub (by norm_num),Real.rpow_one,h]

theorem height_gap {d x y : ℕ} (hn : x< y)
    (hx : d ∣ x+1) (hy : d ∣ y+1) : x+d≤ y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have he : d*u < d*v := by omega
  have hst : u< v := Nat.lt_of_mul_lt_mul_left he
  have hi := Nat.mul_le_mul_left d (show u+1≤ v by omega)
  rw [Nat.mul_add,Nat.mul_one] at hi
  omega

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

theorem short_saving_gap {r a x y : ℕ} {M U V : ℝ}
    (hM : 0< M) (hU : 0< U) (hV : 0< V) (hpow : V^(p-1)*U=M+1)
    (hshort : (2:ℝ)^r≤ V) (hx : (x:ℝ)≤ M+U) (hy : M≤ (y:ℝ))
    (hr : 1≤ r) (ha : 2≤ a)
    (e : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    U/((M+1)*(M+U+1)) ≤ g y-cost a y := by
  have h := HeavyEpisode.shifted_identity hr ha e
  have he : (2:ℝ)^r*(2^(a-1)*y+1)=3^r*((x:ℝ)+1) := by exact_mod_cast h
  have he' : (2:ℝ)^(a-1)*y+1=(3/2:ℝ)^r*((x:ℝ)+1) := by rw [div_pow];field_simp; linarith
  have hlim : (3/2:ℝ)^r ≤ V^(p-1) := rise_rpow r ▸ Real.rpow_le_rpow
    (by positivity) hshort (sub_nonneg.mpr p_gt_one.le)
  have hprod := mul_le_mul hlim (show (x:ℝ)+1 ≤ M+U+1 by linarith) (by positivity) (Real.rpow_nonneg hV.le _)
  rw [←he'] at hprod
  have xV : 0 < (2:ℝ)^(a-1)*y+1 := by positivity
  have hf : U/((M+1)*(M+U+1)) ≤ 1/(2^(a-1)*(y:ℝ)+1) := by
    apply (div_le_div_iff₀ (by positivity) xV).mpr
    have mp := mul_le_mul_of_nonneg_right hprod hU.le
    calc
      U * (2^(a-1)*(y:ℝ)+1) = (2^(a-1)*(y:ℝ)+1)*U := mul_comm _ _
      _ ≤ V^(p-1)*(M+U+1)*U := mp
      _ = 1*((M+1)*(M+U+1)) := by rw [←hpow]; ring
  exact hf.trans (raw_saving (a:=a) (hM.trans_le hy))

/-- Separate the saving at an episode start from its successor's charge. Each
component occurs exactly once after cyclic summation. -/
theorem sum_cost_of_bad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (a : ι → ℕ) (x : ι → ℝ) (bad : Finset ι)
    {M S : ℝ} {J : ℕ} (hM : 0< M) (hS : 0≤ S) (hf : ∀ i,M≤ x i)
    (hc : bad.card≤ J) (hs : ∀ i,i∉bad →
      S ≤ (g M-g (x i))+(g (x (σ i))-cost (a (σ i)) (x (σ i)))) :
    ∑ i,cost (a i) (x i) ≤ (Fintype.card ι:ℝ)*g M-((Fintype.card ι:ℝ)-J)*S := by
  classical
  let d i := (g M-g (x i))+(g (x (σ i))-cost (a (σ i)) (x (σ i)))
  have hn i : 0≤ d i := add_nonneg (sub_nonneg.mpr (g_antitone hM (hf i)))
    (sub_nonneg.mpr (cost_le_g _ (hM.trans_le (hf (σ i)))))
  let good := Finset.univ \ bad
  have h1 : ∑ i∈good,S ≤ ∑ i∈good,d i :=
    Finset.sum_le_sum (fun i hi => hs i (Finset.mem_sdiff.mp hi).2)
  have h2 : ∑ i∈good,d i ≤ ∑ i,d i := Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun i _ _ => hn i)
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  rw [Finset.card_univ] at h3
  change good.card+bad.card=Fintype.card ι at h3
  have h4 : Fintype.card ι ≤ good.card+J := by omega
  have h5 : (Fintype.card ι:ℝ) ≤ (good.card:ℝ)+(J:ℝ) := by exact_mod_cast h4
  have h6 := mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ)-J≤ good.card by linarith) hS
  have hm := h1.trans h2
  simp only [Finset.sum_const,nsmul_eq_mul] at hm
  dsimp only [d] at hm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hm
  rw [Equiv.sum_comp σ (fun i => g (x i)),Equiv.sum_comp σ (fun i => cost (a i) (x i))] at hm
  linarith only [h6,hm]

noncomputable def exceptional (w : List ℕ) (M U V : ℝ) : Finset (Fin (heavy w).card) := by
  classical
  exact Finset.univ.filter (fun i => (endpoint w i:ℝ)< M+U ∧ V < (2:ℝ)^episodeLength w i)

theorem mem_exceptional {w : List ℕ} {M U V : ℝ} {i : Fin (heavy w).card} :
    i∈exceptional w M U V ↔ (endpoint w i:ℝ)< M+U ∧ V< (2:ℝ)^episodeLength w i := by
  classical
  simp [exceptional]

theorem defect_le_from_exceptions (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    {M U V : ℝ} {J : ℕ} (hM : 0< M) (hU : 0< U) (hV : 0< V)
    (hpow : V^(p-1)*U=M+1) (hf : ∀ i,M≤ (endpoint w i:ℝ))
    (hc : (exceptional w M U V).card≤ J) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2≤ a)):ℝ)*g M -
        ((w.countP (fun a => decide (2≤ a)):ℝ)-J)*(U/((M+1)*(M+U+1))) := by
  classical
  let σ := finRotate (heavy w).card
  have hs (i) (hh : i∉exceptional w M U V) :
      U/((M+1)*(M+U+1)) ≤ (g M-g (endpoint w i))+
        (g (endpoint w (σ i))-cost (exponent w (σ i)) (endpoint w (σ i))) := by
    by_cases hhx : M+U≤ (endpoint w i:ℝ)
    · have hfar := far_saving hM hU hhx
      have hcharge := cost_le_g (exponent w (σ i)) (hM.trans_le (hf (σ i)))
      linarith
    · have hs : (2:ℝ)^episodeLength w i ≤ V := by
        by_contra! h
        exact hh (mem_exceptional.mpr ⟨lt_of_not_ge hhx,h⟩)
      have hshort := short_saving_gap hM hU hV hpow hs (le_of_not_ge hhx) (hf (σ i))
        (episodeLength_pos w i) (exponent_heavy w (σ i)) (consecutive_episode w ha hd hi i)
      linarith [g_antitone hM (hf i)]
  have h := sum_cost_of_bad σ (exponent w) (fun i => (endpoint w i:ℝ))
    (exceptional w M U V) hM (show 0≤ U/((M+1)*(M+U+1)) by positivity) hf hc hs
  simpa only [←defect_eq_sum_cost w ha hd hi,Fintype.card_fin,card_heavy] using h

/-- Distinct exceptional episode starts are spaced by at least V as their
shifted integer heights have a common dyadic divisor larger than V. -/
theorem exceptional_gap {w : List ℕ} (ha : ∀ a∈w,0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    {M U V : ℝ} {i j : Fin (heavy w).card}
    (hi' : i∈exceptional w M U V) (hj' : j∈exceptional w M U V)
    (hij : endpoint w i< endpoint w j) : (endpoint w i:ℝ)+V < endpoint w j := by
  let r := episodeLength w i
  let s := episodeLength w j
  have hdi : (2:ℕ)^(min r s) ∣ endpoint w i+1 :=
    (pow_dvd_pow 2 (min_le_left _ _)).trans (HeavyEpisode.start_dvd
      (episodeLength_pos w i) (exponent_heavy w _) (consecutive_episode w ha hd hi i))
  have hdj : (2:ℕ)^(min r s) ∣ endpoint w j+1 :=
    (pow_dvd_pow 2 (min_le_right _ _)).trans (HeavyEpisode.start_dvd
      (episodeLength_pos w j) (exponent_heavy w _) (consecutive_episode w ha hd hi j))
  have hgap : (endpoint w i:ℝ)+2^(min r s)≤ endpoint w j := by exact_mod_cast height_gap hij hdi hdj
  have hmin : V< (2:ℝ)^(min r s) := by
    rcases le_total r s with h|h
    · rw [min_eq_left h];exact (mem_exceptional.mp hi').2
    · rw [min_eq_right h];exact (mem_exceptional.mp hj').2
  linarith

/-- All but at most one primitive-cycle episode earns a dyadic-spacing saving,
combining its own height saving with its successor's incoming saving. -/
theorem primitive_defect_le_spacing (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hp : PrimitiveRotations w) {M : ℝ} (hM : 0< M)
    (hf : ∀ i,M≤ (endpoint w i:ℝ)) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2≤ a)):ℝ)*g M -
        ((w.countP (fun a => decide (2≤ a)):ℝ)-1)*heavy_spacing M := by
  let U := (M+1)^(1/p)
  have hU : 0< U := Real.rpow_pos_of_pos (by positivity) _
  have hpU : U^p=M+1 := by
    dsimp [U];rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (by linarith [p_gt_one] : p≠0),Real.rpow_one]
  have hpow : U^(p-1)*U=M+1 := by rw [Real.rpow_sub hU,Real.rpow_one,hpU];field_simp
  have hinj : Function.Injective (endpoint w) := by
    intro i j he
    have h := phaseHeight_injective w hd ha hp he
    have hx := (finRotate w.length).injective h
    unfold edge at hx
    exact (Finset.orderIsoOfFin (heavy w) rfl).injective (Subtype.ext hx)
  have hc : (exceptional w M U U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi' j hj'
    apply hinj
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij|hji
    · have hgap := exceptional_gap ha hd hi hi' hj' hij
      linarith [(mem_exceptional.mp hj').1,hf i]
    · have hgap := exceptional_gap ha hd hi hj' hi' hji
      linarith [(mem_exceptional.mp hi').1,hf j]
  simpa only [Nat.cast_one,heavy_spacing,U] using
    defect_le_from_exceptions w ha hd hi hM hU hU hpow hf hc

end CollatzConjecture.HeavyPrimitiveSpacing

namespace CollatzConjecture.HeavyIntervalPacking

/-- A half-open interval of length J·V contains at most J pairwise
V-separated heights. Integer buckets work for arbitrary positive real V. -/
theorem card_le {ι : Type*} [DecidableEq ι] (t : Finset ι) (x : ι → ℝ)
    (M V : ℝ) (J : ℕ) (hV : 0 < V)
    (hlo : ∀ i ∈ t, M ≤ x i) (hhi : ∀ i ∈ t, x i < M+J*V)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → x i + V ≤ x j ∨ x j + V ≤ x i) :
    t.card ≤ J := by
  let scale (i : ι) := (x i-M)/V
  let bucket (i : ι) := ⌊scale i⌋₊
  have pos (i) (hi : i ∈ t) : 0 ≤ scale i := div_nonneg (sub_nonneg.mpr (hlo _ hi)) hV.le
  have lim (i) (hi : i ∈ t) : bucket i < J := by
    apply (Nat.floor_lt (pos i hi)).mpr
    exact (div_lt_iff₀ hV).mpr (by linarith [hhi i hi])
  have sep (i j) (h : x i + V ≤ x j) : scale i + 1 ≤ scale j := by
    dsimp [scale]
    rw [div_add_one (ne_of_gt hV)]
    apply (div_le_div_iff_of_pos_right hV).mpr
    linarith
  have out := Finset.card_le_card_of_injOn (s:=t) (t:=Finset.range J) bucket
    (fun i hi => Finset.mem_range.mpr (lim i hi)) (by
      intro i hi j hj he
      by_contra hn
      change bucket i = bucket j at he
      have h1 : (bucket i:ℝ) ≤ scale i := Nat.floor_le (pos i hi)
      have h2 : scale i < (bucket i:ℝ)+1 := Nat.lt_floor_add_one _
      have h3 : (bucket j:ℝ) ≤ scale j := Nat.floor_le (pos j hj)
      have h4 : scale j < (bucket j:ℝ)+1 := Nat.lt_floor_add_one _
      rw [←he] at h3 h4
      rcases hsep i hi j hj hn with h|h
      · linarith only [h1,h4,sep i j h]
      · linarith only [h2,h3,sep j i h])
  simpa using out

end CollatzConjecture.HeavyIntervalPacking

namespace CollatzConjecture.HeavyPrimitiveSpacing
open TripleCost HeavyCyclic HeavySharp BinaryAlphabet

/-- With J slots the exceptional low, long runs pack into a height window
of width J·V. This gives a family of bounds for each primitive cycle. -/
theorem primitive_defect_le_packed (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) {M : ℝ} (hM : 0 < M)
    (hf : ∀ i, M ≤ (endpoint w i:ℝ)) (J : ℕ) (hJ : 1 ≤ J) :
    let V := ((M+1)/(J:ℝ))^(1/p)
    let U := (J:ℝ)*V
    let m := (w.countP (fun a => decide (2 ≤ a)) : ℝ)
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      m*g M-(m-J)*(U/((M+1)*(M+U+1))) := by
  let V := ((M+1)/(J:ℝ))^(1/p)
  let U := (J:ℝ)*V
  have hJ' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hv : 0 < V := Real.rpow_pos_of_pos (by positivity) _
  have hu : 0 < U := mul_pos hJ' hv
  have hvp : V^p=(M+1)/J := by
    dsimp [V]
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (by linarith [p_gt_one] : p ≠ 0),Real.rpow_one]
  have hpow : V^(p-1)*U=M+1 := by
    dsimp only [U]
    rw [Real.rpow_sub hv,Real.rpow_one,hvp]
    field_simp
  have inj : Function.Injective (endpoint w) := by
    intro i j e
    have eq := phaseHeight_injective w hd ha hp e
    have he := (finRotate w.length).injective eq
    exact (Finset.orderIsoOfFin (heavy w) rfl).injective (Subtype.ext he)
  have hc : (exceptional w M U V).card ≤ J := by
    apply HeavyIntervalPacking.card_le _ (fun i => (endpoint w i:ℝ)) M V J hv (fun i _ => hf i)
      (fun i h => (mem_exceptional.mp h).1)
    intro i hi' j hj' hn
    rcases lt_or_gt_of_ne (fun eq => hn (inj eq)) with he|he
    · exact Or.inl (exceptional_gap ha hd hi hi' hj' he).le
    · exact Or.inr (exceptional_gap ha hd hi hj' hi' he).le
  exact defect_le_from_exceptions w ha hd hi hM hu hv hpow hf hc

end CollatzConjecture.HeavyPrimitiveSpacing
