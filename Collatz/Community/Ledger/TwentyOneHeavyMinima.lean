import Collatz.Community.Ledger.HeavyCandidatePeriods
import Collatz.Community.Ledger.CycleFrontierMillion

namespace CollatzConjecture.HeavyPrefix
open HeavyCyclic Finset Fin.NatCast

/-- The successive heavy phase indices starting from t. -/
def phase {m : ℕ} (t : Fin m) : ℕ → Fin m
  | 0 => t
  | j+1 => finRotate m (phase t j)

def prefixRun (w : List ℕ) (t : Fin (heavy w).card) (J : ℕ) : ℕ :=
  ∑ j ∈ range J, episodeLength w (phase t j)

private theorem phase_cast {m : ℕ} [NeZero m] (t : Fin m) (j : ℕ) :
    phase t j=t+(j:Fin m) := by
  induction j with
  | zero => simp [phase]
  | succ j ih => simp [phase,ih,finRotate_apply,add_assoc]

private theorem full_prefix (w : List ℕ) (t : Fin (heavy w).card) :
    prefixRun w t (heavy w).card = w.length := by
  have hpos := t.pos
  let : NeZero (heavy w).card := ⟨hpos.ne'⟩
  unfold prefixRun
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Equiv.Perm (Fin (heavy w).card) := Equiv.addLeft t
  calc
    _ = ∑ i : Fin (heavy w).card,episodeLength w (e i) := by
      apply sum_congr rfl;intro i _; simp only [phase_cast, Fin.cast_val_eq_self]; rfl
    _ = ∑ i : Fin (heavy w).card,episodeLength w i := Equiv.sum_comp e _
    _ = _ := sum_episodeLength w (card_pos.mp hpos)

/-- Height after a prefix, using its actual cumulative rise clock. -/
theorem prefix_height (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    (t : Fin (heavy w).card) (J : ℕ) :
    (endpoint w (phase t J):ℝ)+1 ≤ (3/2:ℝ)^(prefixRun w t J)*((endpoint w t:ℝ)+1) := by
  induction J with
  | zero => simp [phase,prefixRun]
  | succ j ih =>
    have ep := HeavyTwoEpisodeHeight.episode_height (episodeLength_pos w (phase t j))
      (exponent_heavy w _) (consecutive_episode w ha hd hi (phase t j))
    have vy : (0:ℝ) ≤ endpoint w (phase t (j+1)) := by positivity
    have step : (endpoint w (phase t (j+1)):ℝ)+1 ≤
        (3/2:ℝ)^(episodeLength w (phase t j))*((endpoint w (phase t j):ℝ)+1) := by
      change 2*((endpoint w (phase t (j+1)):ℝ)+1) ≤ _+1 at ep
      linarith
    apply step.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    simp only [prefixRun,sum_range_succ,pow_add];ring

/-- A finite prefix certificate, followed by the general logarithmic
clock growth, gives an absolute upper bound on a full period. -/
private theorem tail_bound_of_height (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card) (J D U L q : ℕ)
    (hcard : J+D=(heavy w).card) (hU : prefixRun w t J≤ U)
    (hq : 0< q) (hs : ((endpoint w (phase t J):ℝ)+1)^q ≤ (2:ℝ)^L) :
    (w.length:ℝ) ≤ U + ∑ j ∈ range D,(1.585:ℝ)^j*((L:ℝ)/q) := by
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow,Real.log_pow] at hl
  have h₂ : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hq' : (0:ℝ)< q := by exact_mod_cast hq
  have hclock : HeavyClipActual.clock w (phase t J) ≤ (L:ℝ)/q := by
    unfold HeavyClipActual.clock
    rw [div_le_div_iff₀ h₂ hq'];linarith
  have htail (i : ℕ) : HeavyClipActual.clock w (phase t (J+i)) ≤ (1.585:ℝ)^i*((L:ℝ)/q) := by
    induction i with
    | zero => simpa using hclock
    | succ i ih =>
      have h := HeavyClipActual.clock_step w ha hd hi (phase t (J+i))
      apply h.trans
      rw [pow_succ',mul_assoc];exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hterm (i : ℕ) : (episodeLength w (phase t (J+i)):ℝ) ≤ (1.585:ℝ)^i*((L:ℝ)/q) :=
    (HeavyClipActual.episode_le_clock w ha hd hi _).trans (htail i)
  have hsum := sum_le_sum (s:=range D) (fun i _ => hterm i)
  have hfull := full_prefix w t
  rw [← hcard, prefixRun,sum_range_add] at hfull
  have hshort : (∑ j ∈ range J,episodeLength w (phase t j))≤ U := hU
  have htotal : (w.length:ℝ) =
      (∑ j ∈ range J, (episodeLength w (phase t j):ℝ))+
      (∑ j ∈ range D,(episodeLength w (phase t (J+j)):ℝ)) := by exact_mod_cast hfull.symm
  have hshort' : (∑ j ∈ range J,(episodeLength w (phase t j):ℝ)) ≤ U := by exact_mod_cast hshort
  linarith

/-- A finite prefix certificate, followed by the general logarithmic
clock growth, gives an absolute upper bound on a full period. -/
theorem tail_bound (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card) (J D U X L q : ℕ)
    (hcard : J+D=(heavy w).card) (hX : endpoint w t< X) (hU : prefixRun w t J≤ U)
    (hq : 0< q) (hbit : (((3/2:ℝ)^U)*X)^q ≤ (2:ℝ)^L) :
    (w.length:ℝ) ≤ U + ∑ j ∈ range D,(1.585:ℝ)^j*((L:ℝ)/q) := by
  have hY := prefix_height w ha hd hi t J
  have hx' : (endpoint w t:ℝ)+1 ≤ X := by exact_mod_cast (show endpoint w t+1≤ X by omega)
  have hu' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤ 3/2) hU
  have hY' := hY.trans (mul_le_mul hu' hx' (by positivity) (by positivity))
  have hs := (pow_le_pow_left₀ (by positivity : (0:ℝ)≤ (endpoint w (phase t J):ℝ)+1) hY' q).trans hbit
  exact tail_bound_of_height w ha hd hi t J D U L q hcard hU hq hs

theorem tail_five (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=20) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1106000) (hU : prefixRun w t 5≤ 44) : w.length < 79335 := by
  have h := tail_bound w ha hd hi t 5 15 44 1106000 46 1 (by omega) hX hU (by decide) (by norm_num)
  have hc : (44:ℝ)+∑j∈range 15,(1.585:ℝ)^j*((46:ℝ)/1) < 79335 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_three (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=20) (t : Fin (heavy w).card)
    (hX : endpoint w t < 46810000) (hU : prefixRun w t 3≤ 32) : w.length < 190537 := by
  have h := tail_bound w ha hd hi t 3 17 32 46810000 221 5 (by omega) hX hU (by decide) (by norm_num)
  have hc : (32:ℝ)+∑j∈range 17,(1.585:ℝ)^j*((221:ℝ)/5) < 190537 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_two (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=20) (t : Fin (heavy w).card)
    (hX : endpoint w t < 7835000) (hU : prefixRun w t 2≤ 32) : w.length < 381074 := by
  have h := tail_bound w ha hd hi t 2 18 32 7835000 42 1 (by omega) hX hU (by decide) (by norm_num)
  have hc : (32:ℝ)+∑j∈range 18,(1.585:ℝ)^j*((42:ℝ)/1) < 381074 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

/-- Recover the factor two at each terminal heavy edge. The additive
rounding cost is uniformly absorbed into the original starting height. -/
theorem prefix_height_halving (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    (t : Fin (heavy w).card) (J : ℕ) :
    (2:ℝ)^J*((endpoint w (phase t J):ℝ)+1) ≤
      (3/2:ℝ)^(prefixRun w t J)*((endpoint w t:ℝ)+2^J) := by
  induction J with
  | zero => simp [phase,prefixRun]
  | succ j ih =>
    let a := (3/2:ℝ)^(episodeLength w (phase t j))
    let b := (3/2:ℝ)^(prefixRun w t j)
    have h1 : (1:ℝ)≤ a*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have he := HeavyTwoEpisodeHeight.episode_height (episodeLength_pos w (phase t j))
      (exponent_heavy w _) (consecutive_episode w ha hd hi (phase t j))
    change 2*((endpoint w (phase t (j+1)):ℝ)+1) ≤ a*((endpoint w (phase t j):ℝ)+1)+1 at he
    change (2:ℝ)^j*((endpoint w (phase t j):ℝ)+1) ≤ b*((endpoint w t:ℝ)+2^j) at ih
    have hu := mul_le_mul_of_nonneg_left ih (by dsimp [a];positivity : 0≤ a)
    have hv := mul_le_mul_of_nonneg_left he (by positivity : 0≤ (2:ℝ)^j)
    have hq := mul_le_mul_of_nonneg_right h1 (by positivity : 0≤ (2:ℝ)^j)
    rw [show prefixRun w t (j+1)=prefixRun w t j+episodeLength w (phase t j) by simp [prefixRun,sum_range_succ], pow_add (3/2:ℝ)]
    change (2:ℝ)^(j+1)*((endpoint w (phase t (j+1)):ℝ)+1) ≤ b*a*((endpoint w t:ℝ)+2^(j+1))
    rw [pow_succ]
    linarith only [hu,hv,hq]

theorem tail_three_37 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=20) (t : Fin (heavy w).card)
    (hX : endpoint w t < 46810000) (hU : prefixRun w t 3≤ 37) : w.length < 190537 := by
  have h := prefix_height_halving w ha hd hi t 3
  have hx' : (endpoint w t:ℝ)+2^3 ≤ 46810000+2^3 := by exact_mod_cast (by omega : endpoint w t+2^3≤ 46810000+2^3)
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤ 3/2) hU
  have hh := h.trans (mul_le_mul hu hx' (by positivity) (by positivity))
  have hy : (endpoint w (phase t 3):ℝ)+1 ≤ (3/2:ℝ)^37*(46810000+2^3)/2^3 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)< 2^3)];linarith
  have hb : ((3/2:ℝ)^37*(46810000+2^3)/2^3)^5 ≤ 2^221 := by norm_num
  have hr := tail_bound_of_height w ha hd hi t 3 17 37 221 5 (by omega) hU (by decide)
    ((pow_le_pow_left₀ (by positivity) hy 5).trans hb)
  have hc : (37:ℝ)+∑j∈range 17,(1.585:ℝ)^j*((221:ℝ)/5) < 190537 := by norm_num [sum_range_succ]
  exact_mod_cast hr.trans_lt hc

end CollatzConjecture.HeavyPrefix

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyPrefix Heavy20Shapes

/-- The last of the three allowed rational shapes for a twenty-heavy word
is excluded by the same two-run arithmetic used at nineteen heavy edges. -/
theorem not_twenty_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card=20) (hk : w.length=381074) (hs : w.sum=603988) : False := by
  obtain ⟨t,hx⟩ := endpoint_small_381074 w ha hd hi hm hk hs
  let u := finRotate (heavy w).card t
  let v := finRotate (heavy w).card u
  have p := consecutive_episode w ha hd hi t
  have q := consecutive_episode w ha hd hi u
  have rpos := episodeLength_pos w t
  have spos := episodeLength_pos w u
  have apos := exponent_heavy w u
  have bpos := exponent_heavy w v
  have hpair : episodeLength w t+episodeLength w u≤ 32 := by
    by_cases h : episodeLength w t≤ 5
    · exact HeavyTwoEpisodeHeight.short_first_clock rpos spos apos bpos p q (by omega) h
    · exact HeavyRunScreen.first_two_runs_le (by omega) (by omega) spos apos bpos p q
  have hU : prefixRun w t 2≤ 32 := by
    simpa only [prefixRun,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,phase,u] using hpair
  have hh := tail_two w ha hd hi hm t hx hU
  omega

/-- Only the two small-endpoint prefix bounds remain after all signed-gap and
rank estimates have been applied on the actual positive word. -/
theorem twenty_one_le_heavy_of_prefix_bounds (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1)
    (five : ∀ t, endpoint w t< 1106000 → prefixRun w t 5≤ 44)
    (three : ∀ t, endpoint w t< 46810000 → prefixRun w t 3≤ 32) :
    21≤ w.countP (fun a => decide (2≤ a)) := by
  by_contra! hh
  have hlo := twenty_le_heavy w ha hd hi hne
  have hc := card_heavy w
  have hm : (heavy w).card=20 := by omega
  rcases shape_of_twenty w ha hd hi hne hm with ⟨hk,_⟩ | ⟨hk,_⟩ | ⟨hk,hs⟩
  · obtain ⟨t,ht⟩ := endpoint_small_79335 w ha hd hi hm hk
    have h := tail_five w ha hd hi hm t ht (five t ht)
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_190537 w ha hd hi hm hk
    have h := tail_three w ha hd hi hm t ht (three t ht)
    omega
  · exact not_twenty_381074 w ha hd hi hm hk hs

end CollatzConjecture.HeavyAlternative

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.HeavyAlternativeFloor
open FiniteDescentCertificates
attribute [local irreducible] FiniteDescentCertificates.oddCheck

private theorem b0 : oddCheck 298 499999 2500 = true := by decide +kernel
private theorem b1 : oddCheck 298 502499 2500 = true := by decide +kernel
private theorem b2 : oddCheck 298 504999 2500 = true := by decide +kernel
private theorem b3 : oddCheck 298 507499 2500 = true := by decide +kernel
private theorem b4 : oddCheck 298 509999 2500 = true := by decide +kernel
private theorem b5 : oddCheck 298 512499 2500 = true := by decide +kernel
private theorem b6 : oddCheck 298 514999 2500 = true := by decide +kernel
private theorem b7 : oddCheck 298 517499 2500 = true := by decide +kernel
private theorem b8 : oddCheck 298 519999 2500 = true := by decide +kernel
private theorem b9 : oddCheck 298 522499 2500 = true := by decide +kernel
private theorem b10 : oddCheck 298 524999 2500 = true := by decide +kernel
private theorem b11 : oddCheck 298 527499 2500 = true := by decide +kernel
private theorem b12 : oddCheck 298 529999 2500 = true := by decide +kernel
private theorem b13 : oddCheck 298 532499 2500 = true := by decide +kernel
private theorem b14 : oddCheck 298 534999 2500 = true := by decide +kernel
private theorem b15 : oddCheck 298 537499 2500 = true := by decide +kernel
private theorem b16 : oddCheck 298 539999 2500 = true := by decide +kernel
private theorem b17 : oddCheck 298 542499 2500 = true := by decide +kernel
private theorem b18 : oddCheck 298 544999 2500 = true := by decide +kernel
private theorem b19 : oddCheck 298 547499 2500 = true := by decide +kernel
private theorem b20 : oddCheck 298 549999 2500 = true := by decide +kernel
private theorem b21 : oddCheck 298 552499 500 = true := by decide +kernel

theorem check : oddCheck 298 499999 53000 = true := by
  have h1 : oddCheck 298 499999 5000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=2500) (b:=2500) b0 b1
  have h2 : oddCheck 298 499999 7500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=5000) (b:=2500) h1 b2
  have h3 : oddCheck 298 499999 10000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=7500) (b:=2500) h2 b3
  have h4 : oddCheck 298 499999 12500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=10000) (b:=2500) h3 b4
  have h5 : oddCheck 298 499999 15000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=12500) (b:=2500) h4 b5
  have h6 : oddCheck 298 499999 17500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=15000) (b:=2500) h5 b6
  have h7 : oddCheck 298 499999 20000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=17500) (b:=2500) h6 b7
  have h8 : oddCheck 298 499999 22500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=20000) (b:=2500) h7 b8
  have h9 : oddCheck 298 499999 25000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=22500) (b:=2500) h8 b9
  have h10 : oddCheck 298 499999 27500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=25000) (b:=2500) h9 b10
  have h11 : oddCheck 298 499999 30000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=27500) (b:=2500) h10 b11
  have h12 : oddCheck 298 499999 32500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=30000) (b:=2500) h11 b12
  have h13 : oddCheck 298 499999 35000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=32500) (b:=2500) h12 b13
  have h14 : oddCheck 298 499999 37500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=35000) (b:=2500) h13 b14
  have h15 : oddCheck 298 499999 40000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=37500) (b:=2500) h14 b15
  have h16 : oddCheck 298 499999 42500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=40000) (b:=2500) h15 b16
  have h17 : oddCheck 298 499999 45000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=42500) (b:=2500) h16 b17
  have h18 : oddCheck 298 499999 47500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=45000) (b:=2500) h17 b18
  have h19 : oddCheck 298 499999 50000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=47500) (b:=2500) h18 b19
  have h20 : oddCheck 298 499999 52500 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=50000) (b:=2500) h19 b20
  have h21 : oddCheck 298 499999 53000 = true := oddCheck_concat (H:=298) (lo:=499999) (a:=52500) (b:=500) h20 b21
  exact h21


/-- The first additional finite block suffices for every positive height
below 1,106,000, including the narrow endpoint forced at period 79,335. -/
theorem reaches_one {n : ℕ} (hn : 0< n) (hc : n< 1106000) : ReachesOne n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases old : n ≤ 1000000
    · exact FiniteConvergenceMillion.reachesOne_le_million n hn old
    by_cases heven : Even n
    · obtain ⟨a,i,j,ha,han,hmeet⟩ := meetsSmaller_of_even (by omega) heven
      exact reaches_one_of_meeting hmeet (ih a han ha (by omega))
    have hodd : n%2=1 := by rw [Nat.even_iff] at heven; omega
    let j := (n-1000001)/2
    have hj : j< 53000 := by dsimp [j]; omega
    have heq : 2*(499999+j)+3=n := by dsimp [j]; omega
    obtain ⟨k,_,hp,hl⟩ := (oddCheck_spec 298 499999 53000).mp check j hj
    rw [heq] at hp hl
    exact reaches_one_of_meeting (j:=0) (by rfl) (ih _ hl hp (by omega))

end CollatzConjecture.HeavyAlternativeFloor

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyPrefix Heavy20Shapes

/-- The verified interval includes the whole 79,335 shape. Only the first
three rise clocks from a small endpoint at 190,537 require a finite screen. -/
theorem twenty_one_le_heavy_of_three (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1)
    (three : ∀ t, endpoint w t< 46810000 → prefixRun w t 3≤ 37) :
    21≤ w.countP (fun a => decide (2≤ a)) := by
  by_contra! hh
  have hlo := twenty_le_heavy w ha hd hi hne
  have hc := card_heavy w
  have hm : (heavy w).card=20 := by omega
  rcases shape_of_twenty w ha hd hi hne hm with ⟨hk,_⟩ | ⟨hk,_⟩ | ⟨hk,hs⟩
  · obtain ⟨t,ht⟩ := endpoint_small_79335 w ha hd hi hm hk
    exact endpoint_not_reachesOne w ha hd hi hne t
      (HeavyAlternativeFloor.reaches_one (BinaryAlphabet.phaseHeight_pos w hd _) ht)
  · obtain ⟨t,ht⟩ := endpoint_small_190537 w ha hd hi hm hk
    have h := tail_three_37 w ha hd hi hm t ht (three t ht)
    omega
  · exact not_twenty_381074 w ha hd hi hm hk hs

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyPrefixCheck

/-- A symbolic shortcut clock. Current integers are b+c*i for 0 ≤ i ≤ q.
Each branch fixes the next parity bit of i. -/
def screen (fuel : ℕ) (runs budget : ℕ) (oddPrev : Bool) (b c q : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if runs = 0 then true else
    if runs = 1 ∧ b+c*q+1 < 2^(budget+1) then true else
    let next := fun (z maxq : ℕ) =>
      if z%2 = 0 then
        screen fuel (if oddPrev then runs-1 else runs) budget false (z/2) c maxq
      else
        budget != 0 && screen fuel runs (budget-1) true ((3*z+1)/2) (3*c) maxq
    next b (q/2) && (q == 0 || next (b+c) ((q-1)/2))

end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck

/-- A finite prefix of a shortcut orbit, with its number of odd steps and
number of odd runs. The initial flag records whether the preceding step was odd. -/
inductive Trace : Bool → ℕ → ℕ → ℕ → Prop where
  | nil (prev : Bool) (n : ℕ) : Trace prev n 0 (if prev then 1 else 0)
  | odd {prev : Bool} {n u e : ℕ} (h : n%2=1) (t : Trace true ((3*n+1)/2) u e) :
      Trace prev n (u+1) e
  | even {prev : Bool} {n u e : ℕ} (h : n%2=0) (t : Trace false (n/2) u e) :
      Trace prev n u (e+(if prev then 1 else 0))

theorem Trace.zero_runs {p n u e} (t : Trace p n u e) : e=0 → u=0 ∧ p=false := by
  induction t with
  | nil p n => cases p <;> simp
  | odd h t ih =>
    intro he
    simp at ih
    exact False.elim (ih he)
  | @even p n u e h t ih =>
    cases p <;> simp_all


theorem Trace.single_run {p n u e} (t : Trace p n u e) (he : e≤ 1) :
    (if p then (2^u ∣ n+1) else 2^u≤ n+1) := by
  induction t with
  | nil p n => cases p <;> simp
  | @odd p n v e hn t ih =>
    have hchild : 2^v ∣ (3*n+1)/2+1 := by simpa using ih he
    have hid : 3*(n+1)=2*((3*n+1)/2+1) := by omega
    have hd : 2^(v+1) ∣ 3*(n+1) := by
      rw [hid,pow_succ']
      exact Nat.mul_dvd_mul_left 2 hchild
    have hd' := ((by decide : Nat.Coprime 2 3).pow_left (v+1)).dvd_of_dvd_mul_left hd
    cases p
    · exact Nat.le_of_dvd (by omega) hd'
    · exact hd'
  | @even p n v e hn t ih =>
    cases p
    · have hle : 2^v≤ n/2+1 := by simpa using ih (by simpa using he)
      exact hle.trans (by omega)
    · have he0 : e=0 := by simp at he; omega
      have hu := (t.zero_runs he0).1
      simp [hu]

theorem Trace.single_run_le {p n u e} (t : Trace p n u e) (he : e≤ 1) : 2^u≤ n+1 := by
  have h := t.single_run he
  cases p
  · exact h
  · exact Nat.le_of_dvd (by omega) h

end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck

private theorem select_branch {f : ℕ → ℕ → Bool} {b c q i : ℕ} (hi : i≤ q)
    (hf : (f b (q/2) && (q == 0 || f (b+c) ((q-1)/2)))=true) :
    ∃ z q', f z q'=true ∧ i/2≤ q' ∧ b+c*i=z+2*(c*(i/2)) := by
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hf
  obtain ⟨left,right⟩ := hf
  have common := Nat.mod_add_div i 2
  by_cases h : i%2=0
  · refine ⟨b,q/2,left,by omega,?_⟩
    calc
      b+c*i = b+c*(2*(i/2)) := by congr 2; omega
      _ = _ := by ring
  · have h' : f (b+c) ((q-1)/2)=true := right.resolve_left (by omega)
    refine ⟨b+c,(q-1)/2,h',by omega,?_⟩
    calc
      b+c*i = b+c*(1+2*(i/2)) := by congr 2; omega
      _ = _ := by ring

theorem screen_sound {d j k p b c q u e i : _} (hs : screen d j k p b c q=true)
    (hi : i≤ q) (hj : e≤ j) (t : Trace p (b+c*i) u e) : u≤ k := by
  induction d generalizing j k p b c q u e i with
  | zero => simp [screen] at hs
  | succ d ih =>
    by_cases h0 : j=0
    · have hh := t.zero_runs (by omega)
      omega
    rw [screen,ite_eq_right h0] at hs
    by_cases small : j=1 ∧ b+c*q+1< 2^(k+1)
    · have hh := t.single_run_le (by omega)
      have hbound := Nat.mul_le_mul_left c hi
      have : 2^u < 2^(k+1) := by omega
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this)
    rw [ite_eq_right small] at hs
    obtain ⟨z,q',hz,hiq,hi'⟩ := select_branch (b:=b) (c:=c) (f:=fun z q' => if z%2=0 then screen d (if p then j-1 else j) k false (z/2) c q' else k != 0 && screen d j (k-1) true ((3*z+1)/2) (3*c) q') hi hs
    generalize hn : b+c*i=n at t
    have ihn : n=z+2*(c*(i/2)) := hn.symm.trans hi'
    cases t with
    | nil => omega
    | @odd _ _ v f hp t =>
      have hodd : z%2≠0 := by omega
      simp only [ite_eq_right hodd,Bool.and_eq_true,bne_iff_ne] at hz
      obtain ⟨hk,hs'⟩ := hz
      have arg : (3*n+1)/2 = (3*z+1)/2 + (3*c)*(i/2) := by
        rw [ihn,show 3*(z+2*(c*(i/2)))+1=(3*z+1)+2*((3*c)*(i/2)) by ring]
        omega
      rw [arg] at t
      have hu := ih hs' hiq hj t
      omega
    | @even p _ v f hp t =>
      have heven : z%2=0 := by omega
      simp only [ite_eq_left heven] at hz
      have arg : n/2=z/2+c*(i/2) := by omega
      rw [arg] at t
      apply ih hz hiq _ t
      cases p <;> simp_all <;> omega

theorem direct_sound {d j k b x u e : ℕ} (hs : screen d j k false 1 1 b=true)
    (hx : 0< x) (hx' : x≤ b+1) (hj : e≤ j) (t : Trace false x u e) : u≤ k := by
  have eq : 1+1*(x-1)=x := by omega
  apply screen_sound hs (i:=x-1) (by omega) hj
  rwa [eq]


def child (d j k : ℕ) (p : Bool) (c z q : ℕ) : Bool :=
  if z%2=0 then screen d (if p then j-1 else j) k false (z/2) c q
  else k != 0 && screen d j (k-1) true ((3*z+1)/2) (3*c) q

theorem of_children {d j k p b c q : _}
    (hl : child d j k p c b (q/2)=true)
    (hr : q=0 ∨ child d j k p c (b+c) ((q-1)/2)=true) :
    screen (d+1) j k p b c q=true := by
  rw [screen]
  split
  · rfl
  split
  · rfl
  change (child d j k p c b (q/2) && (q == 0 || child d j k p c (b+c) ((q-1)/2)))=true
  simpa only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using And.intro hl hr

end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixActual
open HeavyPrefixCheck HeavyCyclic

private theorem even_steps {y u e : ℕ} (t : Trace false y u e) (d : ℕ) :
    Trace false (2^d*y) u e := by
  induction d with
  | zero => simpa using t
  | succ d ih =>
    rw [pow_succ, show 2^d*2*y = 2*(2^d*y) by ring]
    simpa using (Trace.even (prev:=false) (n:=2*(2^d*y)) (by omega)
      (by simpa using ih) : Trace false _ u (e+0))

private theorem ends_even {y u e : ℕ} (t : Trace false y u e) (d : ℕ) :
    Trace true (2^(d+1)*y) u (e+1) := by
  rw [pow_succ, show 2^d*2*y = 2*(2^d*y) by ring]
  exact Trace.even (by omega) (by simpa using even_steps t d)

private theorem lift_ones {a x y u e : ℕ} (ha : 2 ≤ a)
    (m : ℕ) (p : AffineWord (List.replicate m 1 ++ [a]) x y)
    (t : Trace false y u e) (prev : Bool) : Trace prev x (m+1+u) (e+1) := by
  induction m generalizing x prev with
  | zero =>
    simp at p
    cases p with
    | cons h tail =>
      cases tail with
      | nil =>
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
        have h' : 2*(2^(d+1)*y) = 3*x+1 := by
          rw [← h,hd,show 2+d = d+1+1 by omega,pow_succ]; ring
        have he : 2^(d+1)*y = (3*x+1)/2 := by omega
        have hx : x%2=1 := by omega
        have tail := ends_even t d
        rw [he] at tail
        simpa [Nat.add_comm] using (Trace.odd (prev:=prev) hx tail)
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append] at p
    cases p with
    | @cons _ _ _ z _ h s =>
      norm_num at h
      have hx : x%2=1 := by omega
      have hz : (3*x+1)/2 = z := by omega
      have rest := ih s true
      have hstep := Trace.odd (prev:=prev) hx (hz.symm ▸ rest)
      convert hstep using 1; omega

theorem trace_prepend_episode {r a x y u e : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) (t : Trace false y u e) :
    Trace false x (r+u) (e+1) := by
  simpa only [Nat.sub_add_cancel hr] using lift_ones ha (r-1) p t false

/-- Compose a prescribed number of complete heavy episodes on the actual
cyclic phase sequence, with an arbitrary trace after the specified prefix. -/
theorem trace_prefix_cont (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card) (J : ℕ)
    {u e : ℕ} (rest : Trace false (endpoint w (HeavyPrefix.phase t J)) u e) :
    Trace false (endpoint w t) (HeavyPrefix.prefixRun w t J+u) (J+e) := by
  induction J generalizing u e with
  | zero => simpa [HeavyPrefix.phase,HeavyPrefix.prefixRun] using rest
  | succ j ih =>
    let v := HeavyPrefix.phase t j
    have ht := trace_prepend_episode (episodeLength_pos w v) (exponent_heavy w _)
      (consecutive_episode w ha hd hi v) rest
    have full := ih ht
    simpa [HeavyPrefix.prefixRun,Finset.sum_range_succ,v,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using full

theorem trace_actual_prefix (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card) (J : ℕ) :
    Trace false (endpoint w t) (HeavyPrefix.prefixRun w t J) J := by
  simpa using trace_prefix_cont w ha hd hi t J (Trace.nil false _)

end CollatzConjecture.HeavyPrefixActual

namespace CollatzConjecture.HeavyAlternative
open HeavyPrefixCheck HeavyCyclic HeavyPrefix

/-- Consume a checked parity tree with a nonzero lower endpoint directly on
the nontrivial cycle, preserving every actual shortcut parity. -/
theorem actual_prefix_of_screen (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) {fuel J K Q : ℕ}
    (hc : screen fuel J K false 1000001 1 Q=true)
    (t : Fin (heavy w).card) (ht : endpoint w t≤ 1000001+Q) :
    prefixRun w t J≤ K := by
  have low := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
    (finRotate w.length (edge w t))
  change 1000000< endpoint w t at low
  let i := endpoint w t-1000001
  have e : 1000001+1*i=endpoint w t := by dsimp [i]; omega
  apply screen_sound hc (i:=i) (by dsimp [i]; omega) (show J≤ J by omega)
  rw [e]
  exact HeavyPrefixActual.trace_actual_prefix w ha hd hi t J

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyPrefixCheck

abbrev ScreenFn := ℕ → ℕ → Bool → ℕ → ℕ → ℕ → Bool

def layer (rec : ScreenFn) (j k : ℕ) (p : Bool) (b c q : ℕ) : Bool :=
  if j=0 then true else
  if j=1 ∧ b+c*q+1< 2^(k+1) then true else
  let f := fun z q' =>
    if z%2=0 then rec (if p then j-1 else j) k false (z/2) c q'
    else k != 0 && rec j (k-1) true ((3*z+1)/2) (3*c) q'
  f b (q/2) && (q==0 || f (b+c) ((q-1)/2))

def fast (d : ℕ) : ScreenFn :=
  Nat.rec (motive:=fun _=> ScreenFn) (fun _ _ _ _ _ _ => false) (fun _ rec=> layer rec) d

theorem fast_eq (d : ℕ) : fast d = screen d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change layer (fast d) = screen (d+1)
    rw [ih]; rfl
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000000
set_option Elab.async false
attribute [local irreducible] fast
theorem trial1 : fast 160 3 37 false 1000001 1 45809999=true := by decide +kernel
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyAlternative
open HeavyPrefixCheck

/-- Every positive integral nontrivial Collatz cycle word contains at least
twenty-one heavy exponents. -/
theorem twenty_one_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) : 21≤ w.countP (fun a => decide (2≤ a)) := by
  apply twenty_one_le_heavy_of_three w ha hd hi hne
  intro t ht
  have h := trial1
  rw [fast_eq] at h
  exact actual_prefix_of_screen w ha hd hi hne h t (by omega)

end CollatzConjecture.HeavyAlternative
